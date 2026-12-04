"""Compare binary planted-cover sizing under three BSC reliability models."""

from functools import cache, lru_cache
import math

from isograph.sizing.frontier import _smallest_feasible
from isograph.sizing.dumer import bsc_sphere_packing_failure, dumer_isd_bitops, gallager_exponent
from isograph.sizing.packing import elias_fano_packed_sizes, projected_ber
from isograph.codecs.rm_rs import RM_BITS, rep_rm_rs_failure
from isograph.graphs import minimum_background_rows
from isograph.diagnostics.telemetry import create_run_id, default_log_path, log_experiment

TARGETS = ((128, 128), (256, 256), (512, 256), (512, 512))
P_GRID = (0.02, 0.04, 0.08, 0.12, 0.15, 0.18, 0.22, 0.26, 0.30, 0.35, 0.40, 0.42)
COLUMNS = (6, 8, 9, 10, 12, 18, 24)
MODELS = ("sphere", "Gallager", "RM-RS")
REPETITIONS = (1, 3, 5, 7, 9)
OUTER_LENGTHS = (32, 40, 48, 56, 62)
DFR_BITS = 40
DFR = 2.0**-DFR_BITS
PINNED_ETA = 0.00246
MAX_ROWS = 2**26


def _first_true(lo, hi, test):
    """Find the first passing integer between a failing lo and a passing hi."""
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if test(mid):
            hi = mid
        else:
            lo = mid
    return hi


@cache
def _block_length(model, payload, p):
    def feasible(length):
        if model == "sphere":
            return bsc_sphere_packing_failure(length, payload, p) <= DFR
        return length * gallager_exponent(payload / length, p) >= DFR_BITS

    hi = payload
    while not feasible(hi):
        hi *= 2
    return _first_true(payload - 1, hi, feasible)


@cache
def _real_options(payload):
    """Catalog (coded length, BER ceiling, repetition, outer length)."""
    options = []
    for rep in REPETITIONS:
        for n_out in OUTER_LENGTHS:
            limit = _first_true(
                0, 2**32, lambda i: rep_rm_rs_failure(i / 2**33, rep, n_out, payload_bits=payload) > DFR
            )
            length = RM_BITS * (payload // 128) * rep * n_out
            options.append((length, (limit - 1) / 2**33, rep, n_out))
    return sorted(options)


@lru_cache(maxsize=65536)
def _work(m, dimension, weight, targets=1):
    return dumer_isd_bitops(
        m, dimension, weight, num_targets=targets, gauss_model="amortized"
    )["log2_bitops"]


def _host_horizon(m, c, k):
    """Estimate excess from simple host cycles at a neighboring row pair."""
    excess = {}
    for length in (5, 6):
        ambient = 2 * (2 * (c - 1))**(length - 1) / (3 * m)
        excess[2 * length] = (2**length / (3 * k)) / ambient
    girth = max([3, *(length // 2 + 1 for length, lift in excess.items() if lift >= 0.05)])
    return {"unfiltered_cycle_excess": excess, "modeled_simple_host_girth": girth}


def _size(target, payload, c, length, p=None, *, fixed_k=None, max_k=None, max_rows=MAX_ROWS):
    """Find the smallest graph in the increasing-work regime of the sizing proxy."""
    divisor = math.gcd(c, 3)
    n_step, m_step = 3 // divisor, c // divisor
    ratio = c / 3

    def evaluate(units):
        n, m = units * n_step, units * m_step
        if max(n + payload, n + length) >= m:
            return None
        even_cover = math.e * n / (27 * ratio**2)
        background = minimum_background_rows(n, m, 3)
        k_limit = min((m - background) // length, math.ceil(even_cover) - 1)
        if max_k is not None:
            k_limit = min(k_limit, max_k)
        upper = k_limit // 2
        if upper < 2 or (fixed_k is not None and fixed_k > k_limit):
            return None
        if p is None:
            eta = PINNED_ETA
            ct_work = _work(m, n + payload, round(m * eta))
            if ct_work < target:
                return None

        def key_work(half_k):
            return _work(m, m - n - length, 2 * half_k, length)

        if fixed_k is None:
            if key_work(upper) < target:
                return None
            k = 2 * _first_true(1, upper, lambda half_k: key_work(half_k) >= target)
        else:
            k = fixed_k
        key = key_work(k // 2)
        if key < target:
            return None
        if p is not None:
            eta = -0.5 * math.expm1(math.log1p(-2 * p) / k)
            ct_work = _work(m, n + payload, round(m * eta))
            if ct_work < target:
                return None
        return {
            "n": n, "m": m, "k": k, "L": length, "c": c, "ratio": ratio, "eta": eta,
            "projected_ber": p if p is not None else projected_ber(k, eta), "k_eta": k * eta,
            "planted_fraction": length * k / m, "background_rows": m - length * k,
            "minimum_background_rows": background, "even_cover_scale": even_cover,
            "key_work_bits": key, "ct_work_bits": ct_work,
            **elias_fano_packed_sizes(n, m, 3, length), **_host_horizon(m, c, k),
        }

    return _smallest_feasible(evaluate, max_rows // m_step)


def _score(row):
    return row["pk_ef_bytes"] * row["ct_bytes"], row["pk_ef_bytes"], row["m"]


def _best(rows):
    return min((row for row in rows if row.get("m") is not None), key=_score, default=None)


def _free(target, payload, c, p, model):
    codec = {}
    if model == "RM-RS":
        option = next((option for option in _real_options(payload) if p <= option[1]), None)
        if option is None:
            return {"status": "no codec on grid"}
        length, _, rep, n_out = option
        codec = {"rep": rep, "n_out": n_out, "dfr": rep_rm_rs_failure(p, rep, n_out, payload_bits=payload)}
    else:
        length = _block_length(model, payload, p)
    row = _size(target, payload, c, length, p)
    return {**codec, **(row or {"L": length, "status": "no point within row cap"})}


def _pinned(target, payload, model):
    # Compare at fixed r=4. The same projected BER domain applies to both policies.
    even_k = [k for k in range(4, 1000, 2) if P_GRID[0] <= projected_ber(k, PINNED_ETA) <= P_GRID[-1]]
    if model == "RM-RS":
        candidates = []
        for length, ceiling, rep, n_out in _real_options(payload):
            allowed = [k for k in even_k if projected_ber(k, PINNED_ETA) <= ceiling]
            if not allowed:
                continue
            row = _size(target, payload, 12, length, max_k=allowed[-1])
            if row is not None and row["k"] >= allowed[0]:
                p = row["projected_ber"]
                candidates.append({**row, "rep": rep, "n_out": n_out,
                                   "dfr": rep_rm_rs_failure(p, rep, n_out, payload_bits=payload)})
        return _best(candidates)

    candidates = []
    for k in even_k:
        p = projected_ber(k, PINNED_ETA)
        length = _block_length("sphere", payload, p)
        row = _size(target, payload, 12, length, fixed_k=k)
        if row is not None:
            candidates.append(row)
    return _best(candidates)


def _print_rows(rows, prefixes):
    print(" ".join(f"{title:>9}" for title in prefixes)
          + "       p       eta    k      L         m  plant%    PK-flat      PK-EF       CT     SHAKE  g",
          flush=True)
    for row in rows:
        prefix = " ".join(f"{row.get(key, '-'):>9}" for key in prefixes)
        if "m" not in row:
            print(f"{prefix} {row.get('projected_ber', 0):7.3f} {row['status']}")
            continue
        print(f"{prefix} {row['projected_ber']:7.3f} {row['eta']:9.6f} {row['k']:4} {row['L']:6}"
              f" {row['m']:9} {100 * row['planted_fraction']:7.2f} {row['pk_flat_bytes']/1024:10.2f}"
              f" {row['pk_ef_bytes']/1024:10.2f} {row['ct_bytes']/1024:8.2f}"
              f" {row['shake_encrypt_mib']:9.2f} {row['modeled_simple_host_girth']:2}")


def main():
    run_id = create_run_id()
    print(f"Run {run_id} | DFR <= 2^-{DFR_BITS} | m <= {MAX_ROWS:,} | modeled bit operations")
    print("PK and CT in KiB; SHAKE stream in MiB; g is the direct simple-host cycle estimate.")
    print("Selection minimizes packed EF PK x CT. Sphere gives a necessary condition only.", flush=True)
    all_rows, curves = [], []
    for target, payload in TARGETS:
        for p in P_GRID:
            for c in COLUMNS:
                for model in MODELS:
                    row = {"bits": target, "payload": payload, "model": model, "c": c, "projected_ber": p,
                           **_free(target, payload, c, p, model)}
                    all_rows.append(row)
                    if c == 12:
                        curves.append(row)
    print("\nPart 1 | Free noise at r=4")
    _print_rows(curves, ("bits", "payload", "model"))
    log_experiment({"run_id": run_id, "regime": "Noise scaling free grid", "rows": all_rows})

    print("\nPart 2 | Pinned eta vs. free grid at r=4")
    comparison = []
    for target, payload in TARGETS[:3]:
        for model in ("sphere", "RM-RS"):
            free = _best(row for row in curves
                         if (row["bits"], row["payload"], row["model"]) == (target, payload, model))
            for policy, row in (("free", free), ("pinned", _pinned(target, payload, model))):
                comparison.append({"bits": target, "payload": payload, "model": model, "policy": policy,
                                   **(row or {"status": "no point in domain"})})
    _print_rows(comparison, ("bits", "payload", "model", "policy"))
    log_experiment({"run_id": run_id, "regime": "Noise scaling pinned comparison", "rows": comparison})

    print("\nPart 3 | Free-noise winners across all aspect ratios")
    frontier = []
    for target, payload in TARGETS:
        for model in ("sphere", "RM-RS"):
            row = _best(row for row in all_rows
                        if (row["bits"], row["payload"], row["model"]) == (target, payload, model))
            ratio = f"{row['c'] // 3}" if row["c"] % 3 == 0 else f"{row['c']}/3"
            frontier.append({**row, "r": ratio})
    _print_rows(frontier, ("bits", "payload", "model", "r", "c"))
    log_experiment({"run_id": run_id, "regime": "Noise scaling aspect-ratio frontier", "rows": frontier})
    print(f"Telemetry logged to {default_log_path()}")


if __name__ == "__main__":
    main()
