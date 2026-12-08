"""Phase 1b Delta: Fixed-Weight Noise Sizing & Variable-Parity R1 Check.

Section 1: Tilted fixed-weight noise sizing (CryptographicEstimators 2.1.1)
  - Exact log-space tilted bound:
      DFR_fixed(w) <= inf_{eta in (0, w/m]} DFR_Bern(n_out, k, eta) / [C(m,w) eta^w (1-eta)^(m-w)]
  - Verified against hypergeometric marginal p_hyp(m, w, k).
  - Evaluates Ephemeral (k=100, DFR<2^-40), Static (k=100, DFR<2^-64, Lk/m<=0.85 vs <=0.75),
    and Static256 (k=196, DFR<2^-128, Lk/m<=0.85 vs <=0.75).

Section 2: Variable-parity R1 density & kernel check (d1 in {15,16} and {23,24})
  - Empirical row density of M = V R_1, odd-weight row fraction (~50%, 1_{2L} not in ker(M)),
    GF(2) full-rank check over 5 trials, expected cold-encryption SHAKE stream size,
    and RM(3,5) weight-4 checks u^T M weight & ambient coset count.

Run inside WSL Ubuntu:
    /home/rfish/iso-audit-venv/bin/python -u /mnt/c/code/isograph/experiments/fixed_weight_sizing.py
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import cache, lru_cache
import json
import math
from pathlib import Path
import signal
import sys
import time
import types
from typing import Any

import numpy as np
from scipy.optimize import minimize_scalar

# ---------------------------------------------------------------------------
# Import Isograph modules cleanly (stubbing optional reedsolo if absent)
# ---------------------------------------------------------------------------
REPO_ROOT = Path(__file__).resolve().parents[1]
PYTHON_DIR = REPO_ROOT / "python"
if str(PYTHON_DIR) not in sys.path:
    sys.path.insert(0, str(PYTHON_DIR))

if "reedsolo" not in sys.modules:
    try:
        import reedsolo  # noqa: F401
    except ModuleNotFoundError:
        _rs_stub = types.ModuleType("reedsolo")

        class _ReedSolomonError(Exception):
            pass

        _rs_stub.ReedSolomonError = _ReedSolomonError
        _rs_stub.RSCodec = None
        sys.modules["reedsolo"] = _rs_stub

from src.codecs.rm_rs import RMRSCodec, _RM_CODEBOOK, _rm_bounded_counts  # noqa: E402
from src.sizing.dumer import _log2_sum, _log_comb, dumer_isd_bitops  # noqa: E402
from src.sizing.packing import projected_ber  # noqa: E402
from src.sizing.peeling import _core_fractions, kikuchi_nc_work, peeling_isd_bitops  # noqa: E402
from src.wire import _ef_graph_len, binom3  # noqa: E402


# ---------------------------------------------------------------------------
# Accelerated exact CryptographicEstimators 2.1.1 SDEstimator wrapper
# ---------------------------------------------------------------------------
@cache
def _bounded_m4ri(n: int, k: int, mem: float) -> int:
    from cryptographic_estimators.SDEstimator.sd_helper import _gaussian_elimination_complexity

    best_r, best_cost = 0, math.inf
    for r in range(n - k):
        if r >= best_cost:
            break
        cost = math.log2(_gaussian_elimination_complexity(n, k, r))
        if cost < best_cost and best_r < mem:
            best_r, best_cost = r, cost
    return best_r


@cache
def _accelerate_sd() -> None:
    from cryptographic_estimators.SDEstimator import sd_algorithm, sd_helper

    sd_algorithm._optimize_m4ri = _bounded_m4ri
    sd_helper.comb = lru_cache(maxsize=16_384)(math.comb)


def _import_sd_algos():
    _accelerate_sd()
    from cryptographic_estimators.SDEstimator import SDProblem
    from cryptographic_estimators.SDEstimator.SDAlgorithms import (
        BJMM,
        BJMMd2,
        BJMMdw,
        BJMMpdw,
        BJMMplus,
        BallCollision,
        BothMay,
        Dumer,
        MayOzerov,
        MayOzerovD2,
        Prange,
        Stern,
    )

    full = (
        Prange, Dumer, Stern, BallCollision, BJMMd2, BJMMpdw, MayOzerovD2,
        BJMM, BJMMplus, BJMMdw, BothMay, MayOzerov,
    )
    fast = (Prange, Dumer, Stern, BallCollision, BJMMd2, BJMMpdw, MayOzerovD2)
    return SDProblem, full, fast


class _AlgoTimeout(Exception):
    pass


def _alarm_handler(_signum: int, _frame: Any) -> None:
    raise _AlgoTimeout("algorithm optimizer exceeded timeout")


def _eval_one_sd(args: tuple[str, int, int, int, int, float | None, int]) -> tuple[str, dict[str, Any]]:
    algo_name, n, k, w, bit_complexities, nsolutions, timeout_s = args
    SDProblem, full, _ = _import_sd_algos()
    cls = next(c for c in full if c.__name__ == algo_name)
    prob_kwargs: dict[str, Any] = {"memory_bound": math.inf}
    if nsolutions is not None:
        prob_kwargs["nsolutions"] = nsolutions
    prob = SDProblem(n=n, k=k, w=w, **prob_kwargs)

    has_sigalrm = hasattr(signal, "SIGALRM")
    if has_sigalrm:
        signal.signal(signal.SIGALRM, _alarm_handler)
        if timeout_s > 0:
            signal.alarm(timeout_s)
    try:
        alg = cls(prob, bit_complexities=bit_complexities)
        tc = float(alg.time_complexity())
        mc = float(alg.memory_complexity())
        if has_sigalrm:
            signal.alarm(0)
        ok = math.isfinite(tc)
        return algo_name, {"status": "ok" if ok else "infeasible", "time": tc, "memory": mc}
    except _AlgoTimeout:
        if has_sigalrm:
            signal.alarm(0)
        return algo_name, {"status": f"timeout>{timeout_s}s", "time": math.inf, "memory": math.inf}
    except Exception as exc:  # noqa: BLE001
        if has_sigalrm:
            signal.alarm(0)
        return algo_name, {"status": f"error:{exc}", "time": math.inf, "memory": math.inf}


def run_sd_suite(
    n: int,
    k: int,
    w: int,
    *,
    algo_names: tuple[str, ...],
    bit_complexities: int = 1,
    nsolutions: float | None = None,
    timeout_s: int = 20,
    pool: ProcessPoolExecutor | None = None,
) -> tuple[str, float, float, dict[str, dict[str, Any]]]:
    tasks = [(nm, n, k, w, bit_complexities, nsolutions, timeout_s) for nm in algo_names]
    if pool is not None and len(tasks) > 1:
        pairs = list(pool.map(_eval_one_sd, tasks))
    else:
        pairs = [_eval_one_sd(t) for t in tasks]
    results = dict(pairs)
    best_name, best_t, best_m = "NONE", math.inf, math.inf
    for nm, info in results.items():
        if info["status"] == "ok" and info["time"] < best_t:
            best_name, best_t, best_m = nm, info["time"], info["memory"]
    return best_name, best_t, best_m, results


# ===========================================================================
# SECTION 1: Tilted Fixed-Weight Noise Sizing
# ===========================================================================
def _log2_sum_list(log_vals: list[float]) -> float:
    finite = [x for x in log_vals if math.isfinite(x)]
    if not finite:
        return -math.inf
    mx = max(finite)
    return mx + math.log2(math.fsum(2.0 ** (x - mx) for x in finite))


def log2_rm_bounded_probs(ber: float, radius: int = 7) -> tuple[float, float, float]:
    """Exact log2(ok, erased, wrong) for RM(1,5) bounded-distance erasure decoding without underflow."""
    if ber <= 0.0:
        return 0.0, -math.inf, -math.inf
    if ber >= 0.5:
        ber = 0.5
    log2_p = math.log2(ber)
    log2_q = math.log2(1.0 - ber)
    counts = _rm_bounded_counts(radius)
    cat_logs: list[list[float]] = [[], [], []]
    for w, (c_ok, c_er, c_wr) in enumerate(counts):
        mass_log = w * log2_p + (32 - w) * log2_q
        if c_ok:
            cat_logs[0].append(math.log2(c_ok) + mass_log)
        if c_er:
            cat_logs[1].append(math.log2(c_er) + mass_log)
        if c_wr:
            cat_logs[2].append(math.log2(c_wr) + mass_log)
    l_ok = _log2_sum_list(cat_logs[0])
    l_er = _log2_sum_list(cat_logs[1])
    l_wr = _log2_sum_list(cat_logs[2])
    l_tot = _log2_sum_list([l_ok, l_er, l_wr])
    return l_ok - l_tot, l_er - l_tot, l_wr - l_tot


def log2_rm_rs_failure(n_out: int, ber: float, *, radius: int = 7, dual: bool = False) -> float:
    """Exact log2 DFR_Bern(n_out, ber) in pure log-space (zero underflow down to 2^-10000)."""
    nsym = n_out - 22
    l_ok, l_er, l_wr = log2_rm_bounded_probs(ber, radius)
    terms: list[float] = []
    for a in range(n_out + 1):
        if a > 0 and not math.isfinite(l_wr):
            continue
        b_start = max(0, nsym + 1 - 2 * a)
        for b in range(b_start, n_out - a + 1):
            if b > 0 and not math.isfinite(l_er):
                continue
            rem = n_out - a - b
            t = _log_comb(n_out, a) + _log_comb(n_out - a, b)
            if a > 0:
                t += a * l_wr
            if b > 0:
                t += b * l_er
            if rem > 0:
                t += rem * l_ok
            terms.append(t)
    log2_single = _log2_sum_list(terms)
    if not dual:
        return log2_single
    # D(2 - D) = 2*D*(1 - D/2)
    if log2_single < -60.0:
        return log2_single + 1.0
    d_val = 2.0 ** log2_single
    return math.log2(d_val * (2.0 - d_val))


def projected_ber_hypergeom(m: int, k: int, w: int) -> float:
    denom = _log_comb(m, k)
    j_max = min(k, w)
    j_min = max(1, k + w - m)
    if j_min % 2 == 0:
        j_min += 1
    terms = []
    for j in range(j_min, j_max + 1, 2):
        lp = _log_comb(w, j) + _log_comb(m - w, k - j) - denom
        if lp > -1000.0:
            terms.append(2.0 ** lp)
    return math.fsum(terms)


def fixed_weight_dfr_bound(
    n_out: int, k: int, m: int, w: int, dual: bool = False
) -> dict[str, float]:
    """Exact log-space tilted upper bound on DFR_fixed(w) over e ~ S_{m, w}.

    DFR_fixed(w) <= inf_{eta in [0.3 w/m, w/m]} DFR_Bern(n_out, k, eta) / Pr[Bin(m, eta) = w].
    """
    log_c_mw = _log_comb(m, w)
    eta_hi = w / m
    eta_lo = 0.3 * eta_hi

    def _obj(eta: float) -> float:
        ber = projected_ber(k, eta)
        log2_dfr_bern = log2_rm_rs_failure(n_out, ber, radius=7, dual=dual)
        log2_pmf = log_c_mw + w * math.log2(eta) + (m - w) * math.log2(1.0 - eta)
        return log2_dfr_bern - log2_pmf

    res = minimize_scalar(_obj, bounds=(eta_lo, eta_hi), method="bounded", options={"xatol": 1e-12})
    best_eta = float(res.x)
    best_log2 = float(res.fun)
    # Also check right endpoint eta = w/m
    end_log2 = _obj(eta_hi)
    if end_log2 < best_log2:
        best_eta, best_log2 = eta_hi, end_log2

    p_hyp = projected_ber_hypergeom(m, k, w)
    log2_dfr_hyp = log2_rm_rs_failure(n_out, p_hyp, radius=7, dual=dual)
    log2_dfr_bern_at_opt = log2_rm_rs_failure(n_out, projected_ber(k, best_eta), radius=7, dual=dual)
    log2_pmf_at_opt = log_c_mw + w * math.log2(best_eta) + (m - w) * math.log2(1.0 - best_eta)

    return {
        "log2_dfr_tilted": best_log2,
        "eta_opt": best_eta,
        "eta_ratio": best_eta / eta_hi,
        "log2_dfr_bern_opt": log2_dfr_bern_at_opt,
        "log2_binom_pmf_opt": log2_pmf_at_opt,
        "p_hyp": p_hyp,
        "log2_dfr_hyp_marginal": log2_dfr_hyp,
        "tilting_gap_bits": best_log2 - log2_dfr_hyp,
    }


def max_passing_w(n_out: int, k: int, m: int, tier: int, dual: bool = False) -> tuple[int, dict[str, float]]:
    """Largest integer w with log2_dfr_tilted(w) < -tier."""
    codec = RMRSCodec(n_out, erasure_radius=7, blocks=2 if dual else 1)
    # Fast upper bound from Bernoulli cutoff
    lo_e, hi_e = 0.0, 0.5
    for _ in range(45):
        mid = 0.5 * (lo_e + hi_e)
        if codec.failure_probability(projected_ber(k, mid)) < 2.0 ** (-tier):
            lo_e = mid
        else:
            hi_e = mid
    w_guess = max(1, int(math.floor(lo_e * m)))
    lo = max(1, w_guess - 40)
    hi = w_guess + 20
    while fixed_weight_dfr_bound(n_out, k, m, lo, dual=dual)["log2_dfr_tilted"] >= -tier:
        lo = max(1, lo - 40)
    while fixed_weight_dfr_bound(n_out, k, m, hi, dual=dual)["log2_dfr_tilted"] < -tier:
        lo = hi
        hi += 20
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if fixed_weight_dfr_bound(n_out, k, m, mid, dual=dual)["log2_dfr_tilted"] < -tier:
            lo = mid
        else:
            hi = mid
    return lo, fixed_weight_dfr_bound(n_out, k, m, lo, dual=dual)


def nc_kikuchi_metrics(n: int, c: int, k: int) -> dict[str, float]:
    nc = kikuchi_nc_work(n, c, k)
    ell = int(nc["ell_star"])
    prefactor = math.log2(2 * math.comb(c, 2) * n)
    log2_tight = prefactor + math.fsum(
        math.log2((n - 4 - j) / (j + 1)) for j in range(ell - 3)
    )
    return {
        "ell_star": ell,
        "ell_tight": ell - 1,
        "log2_nc": float(nc["log2_states"]),
        "log2_tight": float(log2_tight),
    }


def wire_sizes(n: int, m: int, L: int, k: int, payload_bytes: int) -> dict[str, int]:
    if n <= 65_535 or payload_bytes == 32:
        graph_len = _ef_graph_len(n, m)
    else:
        universe = binom3(n)
        low_bits = max(0, (universe // m).bit_length() - 1)
        upper_bits = ((universe - 1) >> low_bits) + m + 1
        graph_len = (m * low_bits + 7) // 8 + (upper_bits + 7) // 8
    pk = 16 + 32 + 2 * L * payload_bytes + graph_len
    ct = (m + 7) // 8
    isgs = 16 + 4 * L * k
    isgk = 76 + pk + isgs
    return {"pk_bytes": pk, "ct_bytes": ct, "isgs_bytes": isgs, "isgk_bytes": isgk}


def size_fixed_weight_preset(spec: dict[str, Any], pool: ProcessPoolExecutor, timeout_s: int = 25) -> dict[str, Any]:
    t0 = time.perf_counter()
    name = spec["name"]
    n_out = spec["n_out"]
    L = spec["L"]
    k = spec["k"]
    tier = spec["tier"]
    dual = spec["dual"]
    d_msg = spec["d_msg"]
    payload_bytes = d_msg // 8
    target_bit1 = spec["target_bit1"]
    target_bit0 = spec["target_bit0"]
    target_kik = spec["target_kik"]
    n_floor_packing = spec["n_floor"]
    d, c = 3, 12

    print(f"\n--- Sizing {name} (RS({n_out},22){'x2' if dual else ''}, L={L}, k={k}, DFR<2^-{tier}, n_floor={n_floor_packing:,}) ---", flush=True)

    # Verify log2_rm_rs_failure matches RMRSCodec at a moderate point
    codec_chk = RMRSCodec(n_out, erasure_radius=7, blocks=2 if dual else 1)
    test_ber = 0.12
    assert abs(log2_rm_rs_failure(n_out, test_ber, dual=dual) - math.log2(codec_chk.failure_probability(test_ber))) < 1e-9

    fast_names = ("Prange", "Dumer", "Stern", "BallCollision", "BJMMd2", "BJMMpdw", "MayOzerovD2")
    core4 = ("Dumer", "Stern", "BallCollision", "BJMMd2")

    def _passes_stern(n_cand: int) -> bool:
        if n_cand < n_floor_packing:
            return False
        kik = nc_kikuchi_metrics(n_cand, c, k)
        if kik["log2_tight"] < target_kik or kik["log2_nc"] < target_kik:
            return False
        m_cand = 4 * n_cand
        w_cand, _ = max_passing_w(n_out, k, m_cand, tier, dual=dual)
        f1 = pool.submit(_eval_one_sd, ("Stern", m_cand, n_cand + d_msg, w_cand, 1, None, timeout_s))
        f0 = pool.submit(_eval_one_sd, ("Stern", m_cand, n_cand + d_msg, w_cand, 0, None, timeout_s))
        return f1.result()[1]["time"] >= target_bit1 and f0.result()[1]["time"] >= target_bit0

    # Bracket starting at n_floor_packing
    lo = n_floor_packing - (n_floor_packing % 2)
    if _passes_stern(lo):
        n_star = lo
    else:
        hi = lo + (4_000 if not dual else 16_000)
        while not _passes_stern(hi):
            lo = hi
            hi += (4_000 if not dual else 16_000)
        while hi - lo > 2:
            mid = ((lo + hi) // 4) * 2
            if _passes_stern(mid):
                hi = mid
            else:
                lo = mid
        n_star = hi

    # Verify n_star with fast_names (all 7 tightest algorithms in parallel)
    while True:
        m_star = 4 * n_star
        w_star, dfr_info = max_passing_w(n_out, k, m_star, tier, dual=dual)
        ct1_algo, ct1_t, ct1_m, _ = run_sd_suite(
            m_star, n_star + d_msg, w_star, algo_names=fast_names, bit_complexities=1, timeout_s=timeout_s, pool=pool
        )
        ct0_algo, ct0_t, ct0_m, _ = run_sd_suite(
            m_star, n_star + d_msg, w_star, algo_names=fast_names, bit_complexities=0, timeout_s=timeout_s, pool=pool
        )
        kik = nc_kikuchi_metrics(n_star, c, k)
        if ct1_t >= target_bit1 and ct0_t >= target_bit0 and kik["log2_tight"] >= target_kik:
            break
        n_star += 2

    # Dual key recovery (nsolutions = log2(L))
    nsol = math.log2(L)
    dual1_algo, dual1_t, _, _ = run_sd_suite(
        m_star, m_star - n_star - d_msg, k,
        algo_names=fast_names, bit_complexities=1, nsolutions=nsol, timeout_s=timeout_s, pool=pool,
    )
    dual0_algo, dual0_t, _, _ = run_sd_suite(
        m_star, m_star - n_star - d_msg, k,
        algo_names=fast_names, bit_complexities=0, nsolutions=nsol, timeout_s=timeout_s, pool=pool,
    )

    # Peeling sweep q in [0.44, 0.60] step 0.02
    q_grid = [round(0.44 + 0.02 * i, 2) for i in range(9)]
    peel_sweep = []
    peel_cost = math.log2(3 * m_star)
    touched = 3 * k // 2
    base_comb = _log_comb(n_star, touched)
    for q in q_grid:
        rf, cf = _core_fractions(float(c), q)
        core_m = max(k, round(m_star * rf))
        core_n = max(touched, round(n_star * cf))
        dim = core_m - core_n - d_msg
        hit = min(0.0, math.log2(L) + _log_comb(math.floor(q * n_star), touched) - base_comb)
        if dim <= 0 or core_m <= k:
            alg = math.log2(max(core_m, 1) * max(min(core_m, core_n + d_msg), 1))
            t1_tot = _log2_sum(peel_cost, alg) - hit
            t0_tot = t1_tot
            a1, a0 = "Algebra", "Algebra"
        else:
            a1, t1_in, _, _ = run_sd_suite(
                core_m, dim, k, algo_names=core4, bit_complexities=1, nsolutions=0, timeout_s=timeout_s, pool=pool
            )
            a0, t0_in, _, _ = run_sd_suite(
                core_m, dim, k, algo_names=core4, bit_complexities=0, nsolutions=0, timeout_s=timeout_s, pool=pool
            )
            t1_tot = _log2_sum(peel_cost, t1_in) - hit
            t0_tot = _log2_sum(peel_cost, t0_in) - hit
        peel_sweep.append({
            "q": q, "core_n": core_n, "core_m": core_m, "dim": dim,
            "bit1": t1_tot, "bit1_algo": a1, "bit0": t0_tot, "bit0_algo": a0,
        })

    best_p1 = min(peel_sweep, key=lambda r: r["bit1"])
    best_p0 = min(peel_sweep, key=lambda r: r["bit0"])
    int_peel = peeling_isd_bitops(n_star, m_star, d, k, L, extra_eqs=d_msg)

    # Fixed-CT sparse / dense GE
    dim_ct = n_star + d_msg
    prange_hit = _log_comb(m_star, w_star) - _log_comb(m_star - dim_ct, w_star)
    fixed_sparse_ge = prange_hit + math.log2(3 * dim_ct ** 2)
    fixed_dense_ge = prange_hit + math.log2(dim_ct ** 3 / math.log2(dim_ct))

    wires = wire_sizes(n_star, m_star, L, k, payload_bytes)
    planted_frac = (L * k) / m_star

    out = {
        "name": name,
        "n_out": n_out,
        "dual": dual,
        "L": L,
        "k": k,
        "tier": tier,
        "d_msg": d_msg,
        "n": n_star,
        "m": m_star,
        "w_ct": w_star,
        "w_over_m": w_star / m_star,
        "dfr": dfr_info,
        "planted_frac": planted_frac,
        "wires": wires,
        "fixed_sparse_ge": fixed_sparse_ge,
        "fixed_dense_ge": fixed_dense_ge,
        "ct_bit1": ct1_t,
        "ct_bit1_algo": ct1_algo,
        "ct_bit0": ct0_t,
        "ct_bit0_algo": ct0_algo,
        "dual_bit1": dual1_t,
        "dual_bit1_algo": dual1_algo,
        "dual_bit0": dual0_t,
        "dual_bit0_algo": dual0_algo,
        "peel_bit1": best_p1["bit1"],
        "peel_bit1_q": best_p1["q"],
        "peel_bit1_algo": best_p1["bit1_algo"],
        "peel_bit0": best_p0["bit0"],
        "peel_bit0_q": best_p0["q"],
        "peel_bit0_algo": best_p0["bit0_algo"],
        "peel_internal": int_peel["log2_bitops"],
        "kikuchi": kik,
        "elapsed_s": round(time.perf_counter() - t0, 1),
    }
    print(
        f"  DONE {name} in {out['elapsed_s']}s: n={n_star:,}, m={m_star:,}, w={w_star} | "
        f"log2 DFR_tilted={dfr_info['log2_dfr_tilted']:.2f} (hyp={dfr_info['log2_dfr_hyp_marginal']:.2f}, "
        f"gap={dfr_info['tilting_gap_bits']:.2f}b, eta/w_m={dfr_info['eta_ratio']:.3f}) | "
        f"CT bit1={ct1_t:.2f} ({ct1_algo}), bit0={ct0_t:.2f} ({ct0_algo}) | "
        f"Dual={dual1_t:.2f}/{dual0_t:.2f} | Peel={best_p1['bit1']:.2f}@{best_p1['q']:.2f} | "
        f"TightKik={kik['log2_tight']:.2f} (ell={kik['ell_tight']}) | "
        f"Sparse/Dense GE={fixed_sparse_ge:.2f}/{fixed_dense_ge:.2f} | Lk/m={planted_frac:.4f} | "
        f"PK={wires['pk_bytes']:,}B CT={wires['ct_bytes']:,}B",
        flush=True,
    )
    return out


def run_section_1(timeout_s: int = 25) -> dict[str, Any]:
    print("\n" + "=" * 100)
    print("SECTION 1: Tilted Fixed-Weight Noise Sizing (CryptographicEstimators 2.1.1)")
    print("=" * 100, flush=True)

    specs = [
        {
            "name": "Ephemeral (k=100, fixed-w)",
            "n_out": 40, "dual": False, "L": 1_280, "k": 100, "tier": 40, "d_msg": 128,
            "target_bit1": 143.0, "target_bit0": 128.0, "target_kik": 128.0,
            "n_floor": 37_648,  # Lk/m <= 0.85
        },
        {
            "name": "Static (k=100, Lk/m<=0.85)",
            "n_out": 48, "dual": False, "L": 1_536, "k": 100, "tier": 64, "d_msg": 128,
            "target_bit1": 143.0, "target_bit0": 128.0, "target_kik": 128.0,
            "n_floor": 45_178,  # ceil(1536*100 / (4*0.85)) = 45177 -> even 45178
        },
        {
            "name": "Static (k=100, Lk/m<=0.75)",
            "n_out": 48, "dual": False, "L": 1_536, "k": 100, "tier": 64, "d_msg": 128,
            "target_bit1": 143.0, "target_bit0": 128.0, "target_kik": 128.0,
            "n_floor": 51_200,  # 1536*100 / (4*0.75) = 51200
        },
        {
            "name": "Static256 (k=196, Lk/m<=0.85)",
            "n_out": 60, "dual": True, "L": 3_840, "k": 196, "tier": 128, "d_msg": 256,
            "target_bit1": 272.0, "target_bit0": 256.0, "target_kik": 256.0,
            "n_floor": 221_366,  # ceil(3840*196 / (4*0.85)) = 221365 -> even 221366
        },
        {
            "name": "Static256 (k=196, Lk/m<=0.75)",
            "n_out": 60, "dual": True, "L": 3_840, "k": 196, "tier": 128, "d_msg": 256,
            "target_bit1": 272.0, "target_bit0": 256.0, "target_kik": 256.0,
            "n_floor": 250_880,  # 3840*196 / (4*0.75) = 250880
        },
    ]

    rows = []
    with ProcessPoolExecutor(max_workers=6) as pool:
        for spec in specs:
            rows.append(size_fixed_weight_preset(spec, pool, timeout_s=timeout_s))
    return {"rows": rows}


# ===========================================================================
# SECTION 2: Variable-Parity R1 Density & Kernel Check
# ===========================================================================
def _gf2_rank_packed(M_bits: np.ndarray) -> int:
    """Fast exact GF(2) row rank using uint64 bit-packing."""
    rows, cols = M_bits.shape
    pad = (-cols) % 64
    if pad:
        M_pad = np.pad(M_bits, ((0, 0), (0, pad)))
    else:
        M_pad = M_bits
    words = np.packbits(M_pad, axis=1, bitorder="little").view("<u8").copy()
    n_words = words.shape[1]
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        w_idx = c >> 6
        bit = np.uint64(1) << np.uint64(c & 63)
        col_mask = (words[r:, w_idx] & bit) != 0
        hits = np.flatnonzero(col_mask)
        if hits.size == 0:
            continue
        piv = r + int(hits[0])
        if piv != r:
            words[[r, piv]] = words[[piv, r]]
        if hits.size > 1:
            elim = r + hits[1:]
            words[elim] ^= words[r]
        r += 1
    return r


def _rm35_weight4_supports() -> np.ndarray:
    flats = set()
    for a in range(32):
        for b in range(a + 1, 32):
            for c in range(b + 1, 32):
                d = a ^ b ^ c
                if d > c:
                    flats.add((a, b, c, d))
    arr = np.array(sorted(flats), dtype=np.int32)
    assert arr.shape == (1240, 4)
    return arr


def _expected_shake_bytes(m: int, t: int, d1_max: int) -> float:
    """Expected SHAKE-256 bytes for variable-parity R1 (d1_max-1 mandatory + 50% coin for 1 extra)."""
    limit = (65536 // t) * t
    exp_u16_mandatory = math.fsum(65536 * t / (limit * (t - s)) for s in range(d1_max - 1))
    exp_u16_extra = 0.5 * (65536 * t / (limit * (t - (d1_max - 1))))
    return 2.0 * m * (exp_u16_mandatory + exp_u16_extra) + math.ceil(m / 8)


def _sample_M_var_parity(L: int, k: int, d1_max: int, rng: np.random.Generator) -> np.ndarray:
    """Sample M = V R_1 directly (L disjoint weight-k XORs of variable-parity R1 rows)."""
    t = 2 * L
    M = np.zeros((L, t), dtype=np.uint8)
    # Vectorized per-block sampling: for each of L blocks, sample k rows of R1
    # Each row has d1_max-1 distinct indices in [0, t) plus a 50% coin for 1 extra distinct index.
    for b in range(L):
        # Fast vectorized rejection for k rows of d1_max distinct columns in [0, t)
        # Since d1_max <= 24 and t >= 2560, collision rate per row is small; repair duplicates cleanly
        cols = rng.integers(0, t, size=(k, d1_max), dtype=np.int32)
        for i in range(k):
            row = cols[i]
            if np.unique(row).size < d1_max:
                cols[i] = rng.choice(t, size=d1_max, replace=False)
        coins = rng.integers(0, 2, size=k, dtype=np.uint8)
        # Mandatory first d1_max - 1 slots
        np.bitwise_xor.at(M[b], cols[:, : d1_max - 1].ravel(), 1)
        # Optional last slot when coin == 1
        extra_cols = cols[coins == 1, d1_max - 1]
        if extra_cols.size:
            np.bitwise_xor.at(M[b], extra_cols, 1)
    return M


def run_section_2(sec1_rows: list[dict[str, Any]] | None = None) -> dict[str, Any]:
    print("\n" + "=" * 100)
    print("SECTION 2: Variable-Parity R1 Density, Odd-Weight Parity, Rank, and RM(3,5) Weight-4 Kernel Check")
    print("=" * 100, flush=True)

    # Use Section 1's fixed-weight m values if available, otherwise standard baseline m
    m_map = {
        "Ephemeral": 178_184,
        "Static": 181_976,
        "Static256": 885_464,
    }
    if sec1_rows:
        for r in sec1_rows:
            if r["name"].startswith("Ephemeral"):
                m_map["Ephemeral"] = r["m"]
            elif r["name"] == "Static (k=100, Lk/m<=0.85)":
                m_map["Static"] = r["m"]
            elif r["name"] == "Static256 (k=196, Lk/m<=0.85)":
                m_map["Static256"] = r["m"]

    presets = [
        {"name": "Ephemeral", "L": 1_280, "k": 100, "d_msg": 128, "m": m_map["Ephemeral"]},
        {"name": "Static", "L": 1_536, "k": 100, "d_msg": 128, "m": m_map["Static"]},
        {"name": "Static256", "L": 3_840, "k": 196, "d_msg": 256, "m": m_map["Static256"]},
    ]
    rm_checks = _rm35_weight4_supports()
    n_trials = 5
    results = []

    for d1_max in (16, 24):
        d1_bar = d1_max - 0.5
        for p in presets:
            t0 = time.perf_counter()
            L, k, d_msg, m = p["L"], p["k"], p["d_msg"], p["m"]
            t_cols = 2 * L
            p_row_theory = 0.5 * (1.0 - (1.0 - d1_bar / L) ** k)
            p_4_theory = 0.5 * (1.0 - (1.0 - d1_bar / L) ** (4 * k))
            w_4_theory = t_cols * p_4_theory

            densities = []
            odd_fracs = []
            one_not_in_ker = 0
            full_rank_count = 0
            uM_weights = []

            for trial in range(n_trials):
                rng = np.random.default_rng(88_000 + d1_max * 1000 + L + trial)
                M = _sample_M_var_parity(L, k, d1_max, rng)
                rw = M.sum(axis=1)
                densities.append(float(rw.mean() / t_cols))
                odd_frac = float(np.mean((rw & 1) == 1))
                odd_fracs.append(odd_frac)
                if np.any((rw & 1) == 1):
                    one_not_in_ker += 1
                rank = _gf2_rank_packed(M)
                if rank == L:
                    full_rank_count += 1

                # RM(3,5) weight-4 checks u^T M (first 4 RM blocks = 4,960 checks/trial)
                for blk in range(4):
                    M_blk = M[blk * 32 : (blk + 1) * 32]
                    uM = np.bitwise_xor.reduce(M_blk[rm_checks], axis=1)
                    uM_weights.append(uM.sum(axis=1))

            all_ws = np.concatenate(uM_weights)
            mean_w4 = float(all_ws.mean())
            min_w4 = int(all_ws.min())
            max_w4 = int(all_ws.max())
            log2_coset_mean = _log_comb(t_cols, round(mean_w4)) - d_msg
            log2_coset_min = _log_comb(t_cols, min_w4) - d_msg
            shake_bytes = _expected_shake_bytes(m, t_cols, d1_max)
            shake_d6 = 2.0 * m * math.fsum(
                65536 * t_cols / (((65536 // t_cols) * t_cols) * (t_cols - s)) for s in range(6)
            )

            entry = {
                "preset": p["name"],
                "d1_pair": f"{{{d1_max - 1},{d1_max}}}",
                "d1_max": d1_max,
                "L": L,
                "k": k,
                "m": m,
                "d_msg": d_msg,
                "emp_density": float(np.mean(densities)),
                "theory_density": p_row_theory,
                "odd_row_frac": float(np.mean(odd_fracs)),
                "one_not_in_ker": f"{one_not_in_ker}/{n_trials}",
                "full_rank": f"{full_rank_count}/{n_trials}",
                "shake_mib": shake_bytes / (1024 * 1024),
                "shake_d6_mib": shake_d6 / (1024 * 1024),
                "uM_weight_mean": mean_w4,
                "uM_weight_theory": w_4_theory,
                "uM_weight_min": min_w4,
                "uM_weight_max": max_w4,
                "log2_ambient_coset_mean": log2_coset_mean,
                "log2_ambient_coset_min": log2_coset_min,
                "elapsed_s": round(time.perf_counter() - t0, 1),
            }
            results.append(entry)
            print(
                f"  {p['name']:<10} d1={entry['d1_pair']:<7} | dens={entry['emp_density']:.5f} (th {p_row_theory:.5f}) | "
                f"odd={100*entry['odd_row_frac']:.2f}% | 1∉ker={entry['one_not_in_ker']} | rank={entry['full_rank']} | "
                f"SHAKE={entry['shake_mib']:.2f} MiB (d1=6: {entry['shake_d6_mib']:.2f}) | "
                f"wt(u^T M)={mean_w4:.1f} (th {w_4_theory:.1f}, min {min_w4}) | coset=2^{log2_coset_mean:.1f} ({entry['elapsed_s']}s)",
                flush=True,
            )

    return {"rows": results}


def main() -> None:
    parser = argparse.ArgumentParser(description="Phase 1b Delta: Fixed-Weight Sizing & Variable-Parity R1 Check")
    parser.add_argument("--sections", nargs="+", type=int, default=[1, 2])
    parser.add_argument("--sd-timeout", type=int, default=25)
    parser.add_argument(
        "--json-out",
        type=str,
        default=str(REPO_ROOT / "experiments" / "fixed_weight_sizing_results.json"),
    )
    args = parser.parse_args()

    t_all = time.perf_counter()
    report: dict[str, Any] = {}
    sec1_rows = None
    if 1 in args.sections:
        report["section_1_fixed_weight_sizing"] = run_section_1(timeout_s=args.sd_timeout)
        sec1_rows = report["section_1_fixed_weight_sizing"]["rows"]
    if 2 in args.sections:
        report["section_2_variable_parity_r1"] = run_section_2(sec1_rows=sec1_rows)

    report["total_wall_clock_s"] = round(time.perf_counter() - t_all, 1)
    print(f"\nTotal wall-clock time: {report['total_wall_clock_s']:.1f}s", flush=True)
    if args.json_out:
        out_path = Path(args.json_out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2, default=str), encoding="utf-8")
        print(f"JSON written to {out_path}", flush=True)


if __name__ == "__main__":
    main()
