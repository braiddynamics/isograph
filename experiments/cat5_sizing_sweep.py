"""Size and audit projected Static-256 parameters without generating keys."""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from functools import cache, lru_cache
from importlib.metadata import PackageNotFoundError, version
from itertools import product
import math
import os
from pathlib import Path
import signal
import sys
import time

# Import the checkout's package even when it has not been installed in the audit venv.
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
from src.codecs.rm_rs import RMRSCodec
from src.sizing.dual_lpn import _minimum_n
from src.sizing.dumer import _log2_sum, _log_comb, dumer_isd_bitops
from src.sizing.packing import projected_ber
from src.sizing.peeling import _core_fractions, kikuchi_nc_work, peeling_isd_bitops
from src.wire import _ef_graph_len, binom3


PAYLOAD = 256
EXPANDER_ROW_WEIGHT = 6
DEGREES = (12, 14, 16)
OUTER_LENGTHS = (48, 50, 52, 56, 60, 62)
Q_GRID = tuple(q / 100 for q in range(40, 63, 2))
MEMORY_CAPS = (math.inf, 80, 60)
MAX_COLUMNS = 65_535
MIB = 1 << 20


@dataclass(frozen=True)
class Candidate:
    tier: int
    n_out: int
    c: int
    k: int
    eta: float
    dfr: float
    n: int
    ct256_n: int

    @property
    def length(self) -> int:
        return 64 * self.n_out

    @property
    def m(self) -> int:
        return self.c * self.n // 3

    @property
    def dimension(self) -> int:
        return self.n + PAYLOAD

    @property
    def weight(self) -> int:
        return round(self.m * self.eta)


def dual_dfr(codec: RMRSCodec, k: int, eta: float) -> float:
    single = codec.failure_probability(projected_ber(k, eta))
    return single * (2 - single)


def last_passing_noise(n_out: int, k: int, tier: int) -> tuple[float, float]:
    codec = RMRSCodec(n_out, erasure_radius=7)
    lo, hi = 0.0, 0.5
    while math.nextafter(lo, hi) < hi:
        mid = (lo + hi) / 2
        if dual_dfr(codec, k, mid) < 2.0**-tier:
            lo = mid
        else:
            hi = mid
    return lo, dual_dfr(codec, k, lo)


def column_step(c: int) -> int:
    return math.lcm(2, 3 // math.gcd(c, 3))


def packing_floor(c: int, length: int, k: int) -> int:
    step = column_step(c)
    return step * ((60 * length * k + 17 * c * step - 1) // (17 * c * step))


def first_passing(floor: int, step: int, passes) -> int:
    """Bracket and bisect an increasing sizing threshold on the column lattice."""
    if passes(floor):
        return floor
    lo, hi = floor // step, 2 * floor // step
    while not passes(hi * step):
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if passes(mid * step):
            hi = mid
        else:
            lo = mid
    return hi * step


def nc_states(n: int, c: int, k: int) -> tuple[int, float, float]:
    nc = kikuchi_nc_work(n, c, k)
    ell = nc["ell_star"]
    prefactor = math.log2(2 * math.comb(c, 2) * n)
    # Stable at the much larger n reached by the 512-bit extrapolation.
    tightened = prefactor + math.fsum(
        math.log2((n - 4 - j) / (j + 1)) for j in range(ell - 3)
    )
    return ell, nc["log2_states"], tightened


@cache
def key_sizing(n: int, c: int, k: int, length: int) -> tuple[float, float, float]:
    m = c * n // 3
    dual = dumer_isd_bitops(m, m - n - PAYLOAD, k, num_targets=length)
    peel = peeling_isd_bitops(n, m, 3, k, length, extra_eqs=PAYLOAD)
    return dual["log2_bitops"], peel["log2_bitops"], min(nc_states(n, c, k)[1:])


def size_candidate(tier: int, n_out: int, c: int, k: int, eta: float, dfr: float) -> Candidate:
    length = 64 * n_out
    step = column_step(c)
    floor = packing_floor(c, length, k)
    floor = first_passing(floor, step, lambda n: min(nc_states(n, c, k)[1:]) >= 256)

    def ct_passes(n: int, target: int) -> bool:
        m = c * n // 3
        return dumer_isd_bitops(m, n + PAYLOAD, round(eta * m))["log2_bitops"] >= target

    def keys_pass(n: int) -> bool:
        dual, peel, _ = key_sizing(n, c, k, length)
        return min(dual, peel) >= 272

    def minimum_n(lower: int, target: int) -> int:
        ct_floor = first_passing(lower, step, lambda n: ct_passes(n, target))
        return first_passing(ct_floor, step, lambda n: keys_pass(n) and ct_passes(n, target))

    n256 = minimum_n(floor, 256)
    n272 = minimum_n(n256, 272)
    return Candidate(tier, n_out, c, k, eta, dfr, n272, n256)


def graph_bytes(n: int, m: int) -> int:
    if n <= MAX_COLUMNS:
        return _ef_graph_len(n, m)
    # Project the same Elias-Fano layout with wider column indices. The existing
    # helper and serializers reject these dimensions before computing the layout.
    universe = binom3(n)
    low_bits = max(0, (universe // m).bit_length() - 1)
    upper_bits = ((universe - 1) >> low_bits) + m + 1
    return (m * low_bits + 7) // 8 + (upper_bits + 7) // 8


@cache
def wire_sizes(p: Candidate) -> tuple[int, int, int, int, int]:
    pk = 16 + 32 + 2 * p.length * (PAYLOAD // 8) + graph_bytes(p.n, p.m)
    ct = (p.m + 7) // 8
    isgs = 16 + 4 * p.length * p.k
    return pk, ct, isgs, 76 + pk + isgs, p.m * (PAYLOAD // 8)


def select(rows: list[Candidate]) -> dict[str, Candidate]:
    by_size = sorted(rows, key=lambda p: (*wire_sizes(p)[:2], p.k, p.n_out))
    frontier = []
    best_ct = math.inf
    for p in by_size:
        ct = wire_sizes(p)[1]
        if ct < best_ct:
            frontier.append(p)
            best_ct = ct
    return {
        "PK": frontier[0],
        "CT": frontier[-1],
        "PK+CT": min(frontier, key=lambda p: sum(wire_sizes(p)[:2])),
    }


def size_family(inputs: tuple[int, int, int]) -> tuple[Candidate, ...]:
    tier, n_out, k = inputs
    eta, dfr = last_passing_noise(n_out, k, tier)
    return tuple(size_candidate(tier, n_out, c, k, eta, dfr) for c in DEGREES)


def sweep(pool: ProcessPoolExecutor) -> dict[tuple[int, int], dict[str, Candidate]]:
    groups = {(tier, c): [] for tier in (64, 128) for c in DEGREES}
    # Sweep step 4 first, then fill every step-2 gap, including the endpoint 254.
    for start in (192, 194):
        inputs = product((64, 128), OUTER_LENGTHS, range(start, 255, 4))
        for family in pool.map(size_family, inputs, chunksize=4):
            for p in family:
                groups[p.tier, p.c].append(p)
    return {group: select(rows) for group, rows in groups.items()}


def quartic_projection() -> tuple[int, int, float, float]:
    c = 12
    step = column_step(c)
    k = 254  # Maximizes ell* and therefore minimizes n within the allowed k range.
    n = first_passing(packing_floor(c, 64 * min(OUTER_LENGTHS), k), step,
                      lambda n: nc_states(n, c, k)[2] >= 512)
    return n, c * n // 3, nc_states(n, c, k)[2], nc_states(MAX_COLUMNS - 1, c, k)[2]


def entropy(probability: float) -> float:
    return -probability * math.log2(probability) - (1 - probability) * math.log2(1 - probability)


def sparse_lpn(p: Candidate) -> dict[str, float]:
    fixed = _log_comb(p.m, p.weight) - _log_comb(p.m - p.dimension, p.weight)
    fresh = -p.dimension * math.log1p(-p.eta) / math.log(2)
    sparse = math.log2(3 * p.dimension**2)
    dense = math.log2(p.dimension**3 / math.log2(p.dimension))
    depth = max(1, math.floor(-math.log2(2 * p.eta)))
    lo, hi = 0.0, 0.5
    for _ in range(53):
        mid = (lo + hi) / 2
        if entropy(mid) < p.dimension / p.m:
            lo = mid
        else:
            hi = mid
    return {
        "Fixed-CT Prange hit exponent": fixed,
        "Fixed-CT sparse GE": fixed + sparse,
        "Fixed-CT dense GE": fixed + dense,
        "Fresh-CT sparse GE (Bernoulli model)": fresh + sparse,
        "BKW depth": depth,
        "BKW block exponent": p.n / depth,
        "SoS m/n^1.5": p.m / p.n**1.5,
        "Bias-useful check weight (bias >= 2^-10)": math.floor(-10 / math.log2(1 - 2 * p.eta)),
        "Random dual GV weight": round(p.m * ((lo + hi) / 2)),
    }


def core(p: Candidate, q: float) -> tuple[int, int, int, float]:
    rf, cf = _core_fractions(p.c, q)
    touched = 3 * p.k // 2
    rows = max(p.k, round(p.m * rf))
    cols = max(touched, round(p.n * cf))
    hit = min(0.0, math.log2(p.length) + _log_comb(math.floor(q * p.n), touched)
              - _log_comb(p.n, touched))
    return rows, cols, rows - cols - PAYLOAD, hit


@cache
def bounded_m4ri(n: int, k: int, mem: float) -> int:
    from cryptographic_estimators.SDEstimator.sd_helper import _gaussian_elimination_complexity

    best_r, best_cost = 0, math.inf
    for r in range(n - k):
        # For r > 0 the iteration costs at least 2**r, so the remaining
        # r values cannot beat best_cost in the estimator's strict comparison.
        if r >= best_cost:
            break
        cost = math.log2(_gaussian_elimination_complexity(n, k, r))
        if cost < best_cost and best_r < mem:
            best_r, best_cost = r, cost
    return best_r


@cache
def accelerate_sd_worker() -> None:
    from cryptographic_estimators.SDEstimator import sd_algorithm, sd_helper

    # Keep 2.1.1's formulas and memory checks. Avoid constructing huge powers
    # for M4RI choices that cannot win, and reuse exact integer binomials.
    sd_algorithm._optimize_m4ri = bounded_m4ri
    sd_helper.comb = lru_cache(maxsize=16_384)(math.comb)


class _AlgoTimeout(Exception):
    pass


def _alarm_handler(_signum, _frame) -> None:
    raise _AlgoTimeout("algorithm optimizer exceeded timeout")


def _run_sd_algorithms(
    n: int,
    k: int,
    w: int,
    *,
    algorithms,
    memory_bound: float = math.inf,
    bit_complexities: int = 1,
    nsolutions: float | None = None,
    timeout_s: int = 60,
) -> dict[str, dict]:
    from cryptographic_estimators.SDEstimator import SDProblem

    prob_kwargs = {"memory_bound": memory_bound}
    if nsolutions is not None:
        prob_kwargs["nsolutions"] = nsolutions
    prob = SDProblem(n=n, k=k, w=w, **prob_kwargs)
    results = {}
    has_sigalrm = hasattr(signal, "SIGALRM")
    if has_sigalrm:
        signal.signal(signal.SIGALRM, _alarm_handler)
    for cls in algorithms:
        name = cls.__name__
        t0 = time.perf_counter()
        if has_sigalrm and timeout_s > 0:
            signal.alarm(timeout_s)
        try:
            alg = cls(prob, bit_complexities=bit_complexities)
            tc = float(alg.time_complexity())
            mc = float(alg.memory_complexity())
            params = dict(alg.optimal_parameters()) if math.isfinite(tc) else {}
            if has_sigalrm:
                signal.alarm(0)
            results[name] = {
                "status": "ok" if math.isfinite(tc) else "infeasible",
                "time": tc,
                "memory": mc,
                "params": params,
                "elapsed_s": round(time.perf_counter() - t0, 2),
            }
        except _AlgoTimeout:
            if has_sigalrm:
                signal.alarm(0)
            results[name] = {
                "status": f"timeout>{timeout_s}s",
                "time": math.inf,
                "memory": math.inf,
                "params": {},
                "elapsed_s": round(time.perf_counter() - t0, 2),
            }
        except Exception as exc:
            if has_sigalrm:
                signal.alarm(0)
            results[name] = {
                "status": f"error: {exc}",
                "time": math.inf,
                "memory": math.inf,
                "params": {},
                "elapsed_s": round(time.perf_counter() - t0, 2),
            }
    return results


def _best_sd_result(results: dict[str, dict]) -> tuple[str, float, float]:
    best_name, best_t, best_m = "NONE", math.inf, math.inf
    for name, info in results.items():
        if info["status"] == "ok" and info["time"] < best_t:
            best_name, best_t, best_m = name, info["time"], info["memory"]
    return best_name, best_t, best_m


def sd_job(job: tuple) -> dict:
    from cryptographic_estimators.SDEstimator.SDAlgorithms import (
        BJMM, BJMMd2, BJMMdw, BJMMpdw, BJMMplus, BallCollision,
        BothMay, Dumer, MayOzerov, MayOzerovD2, Prange, Stern,
    )

    accelerate_sd_worker()
    surface, n, dim, weight, solutions, bit_mode, cap, timeout = job
    fast_algos = (Prange, Dumer, Stern, BallCollision, BJMMd2, BJMMpdw, MayOzerovD2)
    full_algos = (*fast_algos, BJMM, BJMMplus, BJMMdw, BothMay, MayOzerov)
    algorithms = fast_algos if surface == "Peeling" else full_algos
    return _run_sd_algorithms(n, dim, weight, algorithms=algorithms, nsolutions=solutions,
                              bit_complexities=bit_mode, memory_bound=cap, timeout_s=timeout)


def sd_configs(p: Candidate, timeout: int) -> dict[tuple, tuple]:
    jobs = {}
    for bit in (1, 0):
        for cap in MEMORY_CAPS:
            jobs["CT", None, bit, cap] = ("CT", p.m, p.dimension, p.weight, None, bit, cap, timeout)
            jobs["Dual", None, bit, cap] = ("Dual", p.m, p.m - p.dimension, p.k,
                                             math.log2(p.length), bit, cap, timeout)
            for q in Q_GRID:
                rows, _, dim, _ = core(p, q)
                if dim > 0 and rows > p.k:
                    jobs["Peeling", q, bit, cap] = ("Peeling", rows, dim, p.k, 0, bit, cap, timeout)
    return jobs


@dataclass(frozen=True)
class Estimate:
    algorithm: str
    time: float
    memory: float
    incomplete: int = 0

    def cell(self) -> str:
        if not math.isfinite(self.time):
            return f"no finite result ({self.incomplete} incomplete)"
        suffix = f", {self.incomplete} incomplete" if self.incomplete else ""
        return f"{self.time:.2f} ({self.algorithm}, mem {self.memory:.2f}{suffix})"


def best(results: dict) -> Estimate:
    name, time_val, memory = _best_sd_result(results)
    incomplete = sum(row["status"] not in ("ok", "infeasible") for row in results.values())
    return Estimate(name, time_val, memory, incomplete)


def peeling_estimate(p: Candidate, q: float, results: dict) -> Estimate:
    rows, cols, dim, hit = core(p, q)
    if dim <= 0 or rows <= p.k:
        inner = Estimate("Algebra", math.log2(rows * min(rows, cols + PAYLOAD)), math.log2(rows * cols))
    else:
        inner = best(results)
    return Estimate(inner.algorithm, _log2_sum(math.log2(3 * p.m), inner.time) - hit
                    if math.isfinite(inner.time) else math.inf, inner.memory, inner.incomplete)


def audit(p: Candidate, configs: dict, results: dict) -> None:
    print(f"\n### Tier {p.tier}, c={p.c}, RS({p.n_out},22), k={p.k}, n={p.n:,}")
    print(f"\nSD inputs are CT ({p.m}, {p.dimension}, {p.weight}) and dual "
          f"({p.m}, {p.m - p.dimension}, {p.k}), nsolutions={math.log2(p.length):.4f}.")
    print(f"The raw noise rate is {p.eta!r}, with dual DFR {p.dfr:.17g} < {2.0**-p.tier:.17g}.")
    print("\n| bit mode | memory cap | CT | Dual | Best peeling (q) |")
    print("|---:|---:|---|---|---|")
    uncapped = {}
    peel_grid = {}
    for bit in (1, 0):
        for cap in MEMORY_CAPS:
            ct, dual = (best(results[configs[surface, None, bit, cap]]) for surface in ("CT", "Dual"))
            peel = {}
            for q in Q_GRID:
                job = configs.get(("Peeling", q, bit, cap))
                peel[q] = peeling_estimate(p, q, results[job] if job else {})
            q_best = min(peel, key=lambda q: peel[q].time)
            min_peel = peel[q_best]
            incomplete = sum(row.incomplete for row in peel.values())
            overall_peel = Estimate(min_peel.algorithm, min_peel.time, min_peel.memory, incomplete)
            print(f"| {bit} | {cap} | {ct.cell()} | {dual.cell()} | {overall_peel.cell()} at {q_best:.2f} |")
            uncapped.setdefault(bit, (ct, dual, overall_peel))
            peel_grid[bit, cap] = peel

    print("\n| q | Core rows | Core cols | dim ker | bit 1, inf / 80 / 60 | bit 0, inf / 80 / 60 |")
    print("|---:|---:|---:|---:|---|---|")
    for q in Q_GRID:
        rows, cols, dim, _ = core(p, q)
        cells = []
        for bit in (1, 0):
            cells.append(" / ".join(f"{peel_grid[bit, cap][q].time:.2f}" for cap in MEMORY_CAPS))
        print(f"| {q:.2f} | {rows:,} | {cols:,} | {dim:,} | {' | '.join(cells)} |")

    ct, dual, peel = uncapped[1]
    checks = sparse_lpn(p)
    prange = results[configs["CT", None, 1, math.inf]]["Prange"]
    q_prange = prange["time"] - 0.5 * checks["Fixed-CT Prange hit exponent"]
    ell, planted, tightened = nc_states(p.n, p.c, p.k)
    ambient_ell = round(p.n / ((1 - 2 * p.eta)**2 * p.m / p.n)**2)
    ambient = _log_comb(p.n, ambient_ell)
    doubles = 21 * p.k / p.m
    checks.update({
        "Parallel-edge Poisson mean": doubles,
        "Hosts with parallel edge (expected fraction)": -math.expm1(-doubles),
        "Global C16 excess z (24 C8 per host)": 24 * p.length / (((3 - 1) * (p.c - 1))**4 / 4),
    })
    print("\n| Sparse-LPN and structural check | Value |\n|---|---:|")
    for label, value in checks.items():
        print(f"| {label} | {value:,.6g} |")
    print("\n| ISD proxy | Quantum log2 work |\n|---|---:|")
    for label, exponent in (
        ("CT 0.5x", ct.time / 2), ("CT Kachigar-Tillich 0.58x", 0.58 * ct.time),
        ("CT Bernstein Quantum Prange", q_prange), ("Dual 0.5x", dual.time / 2),
        ("Peeling 0.5x", peel.time / 2),
    ):
        print(f"| {label} | {exponent:.2f} |")
    print("\n| Kikuchi state-count proxy | ell | Classical | Quadratic | Quartic |\n|---|---:|---:|---:|---:|")
    for label, level, bits in (("Ambient CT", ambient_ell, ambient), ("Planted", ell, planted),
                               ("Planted tightened", ell - 1, tightened)):
        print(f"| {label} | {level:,} | {bits:.2f} | {bits / 2:.2f} | {bits / 4:.2f} |")

    def threshold(estimate: Estimate, target: float) -> str:
        if estimate.time < target:
            return "FAIL"
        return "unresolved" if estimate.incomplete or not math.isfinite(estimate.time) else "PASS"

    quantum_min = min(ct.time / 2, q_prange, dual.time / 2, peel.time / 2, ambient / 2, tightened / 2)
    quantum = Estimate("", quantum_min, 0, ct.incomplete + dual.incomplete + peel.incomplete)
    print(f"\n**Thresholds** | CT bit=1 >= 272 {threshold(ct, 272)} | CT bit=0 >= 256 "
          f"{threshold(uncapped[0][0], 256)} | minimum quadratic >= 128 {threshold(quantum, 128)} | "
          f"tightened quartic >= 64 {'PASS' if tightened >= 256 else 'FAIL'}.")


def print_comparison(groups: dict) -> list[Candidate]:
    print("# Static-256 sizing sweep\n")
    floor = min(packing_floor(c, 64 * min(OUTER_LENGTHS), 192) for c in DEGREES)
    print(f"The current u16 graph format caps n at {MAX_COLUMNS:,}. Packing requires n >= {floor:,}. "
          "All Static-256 rows are wider-index projections.")
    print(f"The projected expander has width 2L, row weight {EXPANDER_ROW_WEIGHT}, "
          f"and {PAYLOAD // 8}-byte factor rows.")
    print("\n| Design | Objective | c | RS length | k | n | m | eta | DFR target | PK B | CT B | PK+CT B |")
    print("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    candidates = []
    for (tier, c), choices in groups.items():
        rows = tuple(dict.fromkeys(choices.values())) if c == 12 else (choices["PK+CT"],)
        for p in rows:
            candidates.append(p)
            labels = ", ".join(label for label, row in choices.items() if row == p)
            pk, ct, *_ = wire_sizes(p)
            print(f"| Tier {'A' if tier == 64 else 'B'} | {labels} | {c} | {p.n_out} | {p.k} | "
                  f"{p.n:,} | {p.m:,} | {p.eta:.9g} | <2^-{tier} | {pk:,} | {ct:,} | {pk + ct:,} |")
    static_pk = 48 + 32 * 1536 + _ef_graph_len(45494, 181976)
    print(f"| Static-128 | frozen | 12 | 48 | 100 | 45,494 | 181,976 | 0.0015633 | <2^-64 | "
          f"{static_pk:,} | 22,747 | {static_pk + 22747:,} |")
    print("| Classic McEliece 8192128 (240-byte variant) | reference | - | - | - | - | - | - | - | "
          "1,357,824 | 240 | 1,358,064 |")
    baseline_notes = []
    for tier in (64, 128):
        p = groups[tier, 12]["PK+CT"]
        weight = math.ceil(256 / 0.85)
        side = math.isqrt(p.length - 1) + 1
        n = _minimum_n(projected_ber(p.k, p.eta), weight, two_overlaps=True)
        pk = 32 + (2 * n * side + 7) // 8
        ct = (n * side + side**2 + 7) // 8
        print(f"| Square 2-overlap Dual-LPN | matched Tier {tier} BER | - | - | {weight} | {n:,} | "
              f"{2*n:,} | - | - | {pk:,} | {ct:,} | {pk + ct:,} |")
        baseline_notes.append(f"Tier {tier}: {pk / MIB:.3f} MiB PK / {ct / MIB:.3f} MiB CT (side {side})")
    print("\nDual-LPN uses the repository's fixed weight proxy ceil(256/0.85) and exact marginal "
          "two-overlap BER matching. " + ". ".join(baseline_notes) + ".")
    print("\n| Tier | c | k | n | Minimum n at CT 256 | CT Dumer | Dual Dumer | Peeling Dumer | "
          "NC tightened | Planted share | L | t | ISGS B | ISGK B | SenderCache B |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for p in candidates:
        _, _, sk, kem, sender = wire_sizes(p)
        ct = dumer_isd_bitops(p.m, p.dimension, p.weight)["log2_bitops"]
        dual, peel, nc = key_sizing(p.n, p.c, p.k, p.length)
        print(f"| {p.tier} | {p.c} | {p.k} | {p.n:,} | {p.ct256_n:,} | {ct:.2f} | {dual:.2f} | "
              f"{peel:.2f} | {nc:.2f} | {p.length * p.k / p.m:.2%} | {p.length:,} | {2 * p.length:,} | "
              f"{sk:,} | {kem:,} | {sender:,} |")
    n, m, bits, capped = quartic_projection()
    print(f"\n**Quartic-128 projection.** c=12, k=254 needs n={n:,}, m={m:,} for "
          f"{bits:.4f} tightened classical bits. At the existing maximum even n, the same check "
          f"has {capped:.2f} classical bits. The projected graph alone takes {graph_bytes(n, m) / (1 << 30):.2f} GiB.",
          flush=True)
    return candidates


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--internal-only", action="store_true", help="Run sizing without the independent estimator")
    parser.add_argument("--jobs", type=int, default=min(12, os.cpu_count() or 1))
    parser.add_argument("--timeout", type=int, default=10, help="Wall seconds per algorithm on POSIX (0 disables)")
    args = parser.parse_args()
    if args.jobs < 1 or args.timeout < 0:
        parser.error("--jobs must be positive and --timeout must be nonnegative")
    if not args.internal_only:
        try:
            installed = version("cryptographic-estimators")
        except PackageNotFoundError:
            installed = None
        if installed != "2.1.1":
            parser.error("install cryptographic-estimators==2.1.1 or use --internal-only")

    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        candidates = print_comparison(sweep(pool))
        if args.internal_only:
            return
        configs = {p: sd_configs(p, args.timeout) for p in candidates}
        jobs = tuple(dict.fromkeys(job for config in configs.values() for job in config.values()))
        print(f"\n## CryptographicEstimators 2.1.1\n\n{len(jobs)} distinct SD configurations. "
              "CT and dual use the audit's full suite. Peeling uses its fast suite and algebra floor. "
              "M4RI uses an equivalent bounded search and binomial coefficients are cached. "
              "Incomplete optimizations leave passing thresholds unresolved.", flush=True)
        futures = {job: pool.submit(sd_job, job) for job in jobs}
        results = {}
        for p, config in configs.items():
            for job in dict.fromkeys(config.values()):
                if job not in results:
                    results[job] = futures[job].result()
            audit(p, config, results)
            sys.stdout.flush()


if __name__ == "__main__":
    main()
