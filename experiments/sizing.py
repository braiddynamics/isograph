"""Pass 1 (v0.8 Hardening): Parameter Sizing Sweep, Peeling Fix, Sparse-H ISD, & Dual-LPN Derivation.

Standalone audit script that sweeps and evaluates hardened v0.8 presets:
  1. Ephemeral (128-bit, single RM(1,5)-RS(n_out, 22), DFR <= 2^-40, also checking -48 and -64)
  2. Static (128-bit, single RM(1,5)-RS(n_out, 22), n_out in {56, 58, 60, 62}, k in {108, 112, 116, 120}, DFR <= 2^-128)
  3. Static256 (256-bit, dual RM(1,5)-RS(60, 22), auditing current n=221,366, m=885,464, k=196, w_ct=682)

Populates every classical (Table 3) and quantum (Table 8) metric with zero empty cells:
  - Internal amortized Dumer + CryptographicEstimators 2.1.1 (bit=1, bit=0, best algo, memory)
  - Fixed-CT sparse Wiedemann/Lanczos and dense M4RI Gaussian elimination
  - Sparse-H-aware ISD linear-algebra reduction analysis vs bit=1 and bit=0
  - Corrected 2-core peeling model: Mode A (multi-target union, dim = m_core - n_core)
    vs Mode B (single-target block b, dim = m_core - n_core - d_msg)
  - Full quantum metrics: Grover 0.5x, Kachigar-Tillich 0.58x, Bernstein Quantum Prange,
    exact ambient 3-sparse CT Kikuchi, and planted NC Kikuchi at ell*, ell*-1, ell*-2
  - Variable-parity d1 in {15, 16} M = V R_1 density, odd-row fraction, GF(2) rank, RM(3,5) wt-4 checks
  - Explicit Category-1 and Category-5 Dual-LPN baseline derivation and SDEstimator verification

Run inside WSL Ubuntu:
    /home/rfish/iso-audit-venv/bin/python -u /mnt/c/code/isograph/experiments/v08_sizing_audit.py
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import cache, lru_cache
import json
import math
import os
from pathlib import Path
import signal
import sys
import time
import types
from typing import Any

import numpy as np
from scipy.optimize import minimize_scalar

from experiments.common import (
    REPO_ROOT,
    RESULTS_DIR,
    ensure_isograph_importable,
    write_result,
)

ensure_isograph_importable(stub_reedsolo=True)

from isograph.codecs.rm_rs import RMRSCodec, _rm_bounded_counts  # noqa: E402
from isograph.sizing.dual_lpn import _minimum_n, _projected_ber as dual_lpn_projected_ber, compare_dual_lpn  # noqa: E402
from isograph.sizing.dumer import _log2_sum, _log_comb, dumer_isd_bitops  # noqa: E402
from isograph.sizing.packing import projected_ber  # noqa: E402
from isograph.sizing.peeling import _core_fractions, kikuchi_nc_work  # noqa: E402
from isograph.wire import _ef_graph_len, binom3  # noqa: E402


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
    sd_helper.comb = lru_cache(maxsize=32_768)(math.comb)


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
    return SDProblem, full


class _AlgoTimeout(Exception):
    pass


def _alarm_handler(_signum: int, _frame: Any) -> None:
    raise _AlgoTimeout("algorithm optimizer exceeded timeout")


def _eval_one_sd(args: tuple[str, int, int, int, int, float | None, int]) -> tuple[str, dict[str, Any]]:
    algo_name, n, k, w, bit_complexities, nsolutions, timeout_s = args
    SDProblem, full = _import_sd_algos()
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


FAST_ALGOS = ("Prange", "Dumer", "Stern", "BallCollision", "BJMMd2", "BJMMpdw", "MayOzerovD2")
CORE4_ALGOS = ("Dumer", "Stern", "BallCollision", "BJMMd2")


def run_sd_suite(
    n: int,
    k: int,
    w: int,
    *,
    algo_names: tuple[str, ...] = FAST_ALGOS,
    bit_complexities: int = 1,
    nsolutions: float | None = None,
    timeout_s: int = 25,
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


# ---------------------------------------------------------------------------
# Exact log-space tilted fixed-weight DFR bound
# ---------------------------------------------------------------------------
def _log2_sum_list(log_vals: list[float]) -> float:
    finite = [x for x in log_vals if math.isfinite(x)]
    if not finite:
        return -math.inf
    mx = max(finite)
    return mx + math.log2(math.fsum(2.0 ** (x - mx) for x in finite))


def log2_rm_bounded_probs(ber: float, radius: int = 7) -> tuple[float, float, float]:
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


def fixed_weight_dfr_bound(n_out: int, k: int, m: int, w: int, dual: bool = False) -> dict[str, float]:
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


@cache
def _bern_cutoff_ber(n_out: int, tier: int, dual: bool) -> float:
    """Largest marginal BER with log2_rm_rs_failure(n_out, ber, dual=dual) < -tier."""
    lo, hi = 0.0, 0.5
    for _ in range(52):
        mid = 0.5 * (lo + hi)
        if log2_rm_rs_failure(n_out, mid, radius=7, dual=dual) < -tier:
            lo = mid
        else:
            hi = mid
    return lo


def max_passing_w(n_out: int, k: int, m: int, tier: int, dual: bool = False) -> tuple[int, dict[str, float]]:
    """Largest integer w with log2_dfr_tilted(w) <= -tier."""
    p_cut = _bern_cutoff_ber(n_out, tier, dual)
    eta_cut = -0.5 * math.expm1(math.log1p(-2.0 * p_cut) / k)
    w_guess = max(1, int(math.floor(eta_cut * m)))
    lo = max(1, w_guess - 40)
    hi = w_guess + 20
    while fixed_weight_dfr_bound(n_out, k, m, lo, dual=dual)["log2_dfr_tilted"] > -tier:
        lo = max(1, lo - 40)
    while fixed_weight_dfr_bound(n_out, k, m, hi, dual=dual)["log2_dfr_tilted"] <= -tier:
        lo = hi
        hi += 20
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if fixed_weight_dfr_bound(n_out, k, m, mid, dual=dual)["log2_dfr_tilted"] <= -tier:
            lo = mid
        else:
            hi = mid
    return lo, fixed_weight_dfr_bound(n_out, k, m, lo, dual=dual)


# ---------------------------------------------------------------------------
# Kikuchi (planted NC at ell*, ell*-1, ell*-2 + ambient 3-sparse CT)
# ---------------------------------------------------------------------------
def kikuchi_all_metrics(n: int, m: int, c: int, k: int, w_ct: int) -> dict[str, Any]:
    nc = kikuchi_nc_work(n, c, k)
    ell_star = int(nc["ell_star"])
    prefactor = math.log2(2 * math.comb(c, 2) * n)

    def _nc_level(ell: int) -> dict[str, float]:
        cl = prefactor + _log_comb(n - 4, ell - 2)
        return {
            "ell": ell,
            "classical": cl,
            "quadratic_05x": 0.5 * cl,
            "quartic_025x": 0.25 * cl,
        }

    # Exact ambient 3-sparse ciphertext Kikuchi
    eta_eff = w_ct / m
    rho = 1.0 - 2.0 * eta_eff
    delta = m / n
    ell_amb_exact = n / ((rho ** 2 * delta) ** 2)
    ell_amb = max(1, min(n - 1, round(ell_amb_exact)))
    amb_cl = _log_comb(n, ell_amb)

    return {
        "planted_ell_star": _nc_level(ell_star),
        "planted_tight_1": _nc_level(ell_star - 1),
        "planted_tight_2": _nc_level(ell_star - 2),
        "branching_planted": float(nc["branching_planted"]),
        "branching_bulk": float(nc["branching_bulk"]) if nc["branching_bulk"] is not None else None,
        "ambient_ct": {
            "ell_amb_exact": ell_amb_exact,
            "ell_amb": ell_amb,
            "rho": rho,
            "delta": delta,
            "classical": amb_cl,
            "quadratic_05x": 0.5 * amb_cl,
            "quartic_025x": 0.25 * amb_cl,
        },
    }


# ---------------------------------------------------------------------------
# Wire sizes (ISOG, CT, ISGS, ISGK, SenderCache) & ISOG version check
# ---------------------------------------------------------------------------
def wire_sizes(n: int, m: int, L: int, k: int, payload_bytes: int) -> dict[str, Any]:
    graph_len = _ef_graph_len(n, m)
    pk = 16 + 32 + 2 * L * payload_bytes + graph_len
    ct = (m + 7) // 8
    isgs = 16 + 4 * L * k
    isgk = 76 + pk + isgs
    sender_cache = m * payload_bytes
    isog_v1_ok = (payload_bytes == 16 and n <= 65_535)
    isog_version = "ISOG v1" if isog_v1_ok else ("ISOG v2 (256-bit)" if payload_bytes == 32 else "ISOG v2 (128-bit, u32 n)")
    return {
        "pk_bytes": pk,
        "pk_kib": pk / 1024.0,
        "ct_bytes": ct,
        "ct_kib": ct / 1024.0,
        "pk_plus_ct_bytes": pk + ct,
        "pk_plus_ct_kib": (pk + ct) / 1024.0,
        "graph_bytes": graph_len,
        "isgs_bytes": isgs,
        "isgs_kib": isgs / 1024.0,
        "isgk_bytes": isgk,
        "isgk_kib": isgk / 1024.0,
        "sender_cache_bytes": sender_cache,
        "sender_cache_mib": sender_cache / (1024.0 ** 2),
        "isog_v1_compatible": isog_v1_ok,
        "isog_version": isog_version,
    }


# ---------------------------------------------------------------------------
# Sparse-H-aware ISD linear-algebra reduction analysis
# ---------------------------------------------------------------------------
def sparse_h_isd_analysis(
    n: int,
    m: int,
    d_msg: int,
    w_ct: int,
    ct_bit1: float,
    ct_bit0: float,
    ct_prange_bit1: float,
    ct_prange_bit0: float,
) -> dict[str, Any]:
    """Quantify exact per-iteration linear-algebra reduction from row-3 sparsity of H + dense T."""
    from cryptographic_estimators.SDEstimator.sd_helper import _gaussian_elimination_complexity

    dim_ct = n + d_msg
    prange_hit = _log_comb(m, w_ct) - _log_comb(m - dim_ct, w_ct)

    # Dense M4RI per-iteration GE cost (exact formula used by SDEstimator):
    # _gaussian_elimination_complexity returns row/vector ops (used in bit=0);
    # bit=1 multiplies by m (row bit-width) to get bit operations.
    r_opt = _bounded_m4ri(m, dim_ct, math.inf)
    m4ri_vec_ops = _gaussian_elimination_complexity(m, dim_ct, r_opt)
    log2_m4ri_vecops = math.log2(m4ri_vec_ops)
    log2_m4ri_bitops = log2_m4ri_vecops + math.log2(m)
    # Also textbook dense GE: K^3 / log2(K)
    log2_dense_textbook = math.log2((dim_ct ** 3) / math.log2(dim_ct))

    # Fixed-CT sparse Wiedemann/Lanczos models (all in bit operations):
    # (1) Baseline sparse Wiedemann on dim_ct x dim_ct with 3 nonzeros/row (repo standard)
    log2_sparse_wied_std = math.log2(3.0 * (dim_ct ** 2))
    # (2) Optimistic sparse-H (row-3 on n cols) + dense T elimination (n * d_msg^2 + d_msg^3)
    sparse_h_opt_ops = 3.0 * (n ** 2) + n * (d_msg ** 2) + (d_msg ** 3)
    log2_sparse_h_opt = math.log2(sparse_h_opt_ops)
    # (3) Full Schur-complement / (d_msg + 1)-RHS Wiedemann on H_I + dense d_msg x d_msg solve
    sparse_h_schur_ops = 3.0 * (d_msg + 1) * (n ** 2) + (d_msg ** 3)
    log2_sparse_h_schur = math.log2(sparse_h_schur_ops)

    # Amortized 1-column swap cost in dense systematic form (for Stern/Dumer/BJMM)
    log2_amortized_swap = math.log2(16.0 * m)

    # Exact per-iteration bit-op LA reduction (bits) relative to SDEstimator M4RI bit=1
    la_reduction_opt_vs_m4ri_bit1 = log2_m4ri_bitops - log2_sparse_h_opt
    la_reduction_schur_vs_m4ri_bit1 = log2_m4ri_bitops - log2_sparse_h_schur
    # And relative to textbook dense GE K^3 / log2(K)
    la_reduction_opt_vs_dense = log2_dense_textbook - log2_sparse_h_opt

    # Total Prange costs under each LA model
    fixed_sparse_ge = prange_hit + log2_sparse_wied_std
    fixed_sparse_h_opt_ge = prange_hit + log2_sparse_h_opt
    fixed_sparse_h_schur_ge = prange_hit + log2_sparse_h_schur
    fixed_dense_ge = prange_hit + log2_dense_textbook

    # Comparison against SDEstimator bit=1 and bit=0:
    # For Stern/BJMM, H_I^{-1} fills in to dense, so per-iteration amortized column-swap cost is O(m),
    # which is ALREADY smaller than single-iteration sparse Wiedemann O(3 n^2) (log2(16m) << log2(3n^2)).
    # Thus sparse-H helps unamortized Prange by la_reduction_opt_vs_m4ri_bit1 bits (relative to M4RI bit=1)
    # or la_reduction_opt_vs_dense bits (relative to K^3/log2 K), but does NOT undercut amortized
    # Stern/Dumer/BJMMd2, and bit=0 remains a strict lower bound on all ISD variants.
    sparse_vs_amortized_gap = log2_sparse_h_opt - log2_amortized_swap

    return {
        "dim_ct": dim_ct,
        "prange_hit_bits": prange_hit,
        "m4ri_r_opt": r_opt,
        "log2_m4ri_vecops_per_iter": log2_m4ri_vecops,
        "log2_m4ri_bitops_per_iter": log2_m4ri_bitops,
        "log2_dense_textbook_per_iter": log2_dense_textbook,
        "log2_sparse_wied_std_per_iter": log2_sparse_wied_std,
        "log2_sparse_h_opt_per_iter": log2_sparse_h_opt,
        "log2_sparse_h_schur_per_iter": log2_sparse_h_schur,
        "log2_amortized_swap_per_iter": log2_amortized_swap,
        "la_reduction_opt_vs_m4ri_bit1_bits": la_reduction_opt_vs_m4ri_bit1,
        "la_reduction_schur_vs_m4ri_bit1_bits": la_reduction_schur_vs_m4ri_bit1,
        "la_reduction_opt_vs_dense_bits": la_reduction_opt_vs_dense,
        "sparse_h_opt_minus_amortized_swap_bits": sparse_vs_amortized_gap,
        "fixed_sparse_ge_std": fixed_sparse_ge,
        "fixed_sparse_h_opt_ge": fixed_sparse_h_opt_ge,
        "fixed_sparse_h_schur_ge": fixed_sparse_h_schur_ge,
        "fixed_dense_ge": fixed_dense_ge,
        "sdest_prange_bit1": ct_prange_bit1,
        "sdest_prange_bit0": ct_prange_bit0,
        "sdest_best_bit1": ct_bit1,
        "sdest_best_bit0": ct_bit0,
        "bit1_minus_bit0_gap": ct_bit1 - ct_bit0,
        "sparse_h_opt_ge_minus_sdest_bit0": fixed_sparse_h_opt_ge - ct_bit0,
        "sparse_h_opt_ge_minus_sdest_bit1": fixed_sparse_h_opt_ge - ct_bit1,
    }


# ---------------------------------------------------------------------------
# Corrected 2-core peeling model: Mode A (multi-target) vs Mode B (single-target)
# ---------------------------------------------------------------------------
def run_corrected_peeling(
    n: int,
    m: int,
    c: int,
    k: int,
    L: int,
    d_msg: int,
    pool: ProcessPoolExecutor,
    timeout_s: int = 25,
) -> dict[str, Any]:
    """Evaluate Mode A (multi-target union, dim = core_m - core_n)
    and Mode B (single-target block b, dim = core_m - core_n - d_msg)
    under internal amortized Dumer and SDEstimator (bit=1 and bit=0).
    """
    touched = 3 * k // 2
    base_comb = _log_comb(n, touched)
    peel_cost = math.log2(3 * m)

    # Fine grid for internal Dumer (0.30..0.90 step 0.01)
    q_fine = [round(0.30 + 0.01 * i, 2) for i in range(61)]
    # Grid for SDEstimator (0.40..0.68 step 0.02, plus any fine internal optima)
    q_sd_set = {round(0.40 + 0.02 * i, 2) for i in range(15)}

    def _eval_internal(mode: str) -> tuple[dict[str, Any], list[dict[str, Any]]]:
        rows = []
        for q in q_fine:
            if math.floor(q * n) < touched:
                continue
            rf, cf = _core_fractions(float(c), q)
            core_m = max(k, round(m * rf))
            core_n = max(touched, round(n * cf))
            if mode == "A":
                dim = core_m - core_n
                hit = min(0.0, math.log2(L) + _log_comb(math.floor(q * n), touched) - base_comb)
                extra_cols = 0
            else:
                dim = core_m - core_n - d_msg
                hit = min(0.0, _log_comb(math.floor(q * n), touched) - base_comb)
                extra_cols = d_msg
            algebra = math.log2(max(core_m, 1) * max(min(core_m, core_n + extra_cols), 1))
            if dim <= 0 or core_m <= k:
                inner = algebra
            else:
                inner = dumer_isd_bitops(core_m, dim, k, gauss_model="amortized")["log2_bitops"]
                if dim <= 64:
                    inner = min(inner, algebra)
            tot = _log2_sum(peel_cost, inner) - hit
            rows.append({
                "q": q, "core_m": core_m, "core_n": core_n, "dim": dim,
                "outer_hit_bits": -hit, "inner_dumer": inner, "total_dumer": tot,
            })
        best = min(rows, key=lambda r: r["total_dumer"])
        return best, rows

    best_int_a, _ = _eval_internal("A")
    best_int_b, _ = _eval_internal("B")
    q_sd_set.add(best_int_a["q"])
    q_sd_set.add(best_int_b["q"])
    q_sd_grid = sorted(q for q in q_sd_set if math.floor(q * n) >= touched)

    def _eval_sd(mode: str) -> dict[str, Any]:
        sweep = []
        for q in q_sd_grid:
            rf, cf = _core_fractions(float(c), q)
            core_m = max(k, round(m * rf))
            core_n = max(touched, round(n * cf))
            if mode == "A":
                dim = core_m - core_n
                hit = min(0.0, math.log2(L) + _log_comb(math.floor(q * n), touched) - base_comb)
                extra_cols = 0
            else:
                dim = core_m - core_n - d_msg
                hit = min(0.0, _log_comb(math.floor(q * n), touched) - base_comb)
                extra_cols = d_msg
            algebra = math.log2(max(core_m, 1) * max(min(core_m, core_n + extra_cols), 1))
            if dim <= 0 or core_m <= k:
                a1, t1_in, m1_in = "Algebra", algebra, math.log2(max(core_m, 1))
                a0, t0_in, m0_in = "Algebra", algebra, math.log2(max(core_m, 1))
            else:
                a1, t1_in, m1_in, _ = run_sd_suite(
                    core_m, dim, k, algo_names=CORE4_ALGOS, bit_complexities=1, nsolutions=0,
                    timeout_s=timeout_s, pool=pool,
                )
                a0, t0_in, m0_in, _ = run_sd_suite(
                    core_m, dim, k, algo_names=CORE4_ALGOS, bit_complexities=0, nsolutions=0,
                    timeout_s=timeout_s, pool=pool,
                )
                if dim <= 64 and algebra < t1_in:
                    a1, t1_in = "Algebra", algebra
                if dim <= 64 and algebra < t0_in:
                    a0, t0_in = "Algebra", algebra
            t1_tot = _log2_sum(peel_cost, t1_in) - hit
            t0_tot = _log2_sum(peel_cost, t0_in) - hit
            sweep.append({
                "q": q, "core_m": core_m, "core_n": core_n, "dim": dim,
                "outer_hit_bits": -hit,
                "bit1_total": t1_tot, "bit1_inner": t1_in, "bit1_mem": m1_in, "bit1_algo": a1,
                "bit0_total": t0_tot, "bit0_inner": t0_in, "bit0_mem": m0_in, "bit0_algo": a0,
            })
        best_b1 = min(sweep, key=lambda r: r["bit1_total"])
        best_b0 = min(sweep, key=lambda r: r["bit0_total"])
        return {
            "internal_dumer": best_int_a if mode == "A" else best_int_b,
            "sdest_bit1_best": best_b1,
            "sdest_bit0_best": best_b0,
            "sweep": sweep,
        }

    return {
        "mode_A_multi_target": _eval_sd("A"),
        "mode_B_single_target": _eval_sd("B"),
    }


# ---------------------------------------------------------------------------
# Variable-parity R1 density & kernel check (d1 in {15, 16})
# ---------------------------------------------------------------------------
def _gf2_rank_packed(M_bits: np.ndarray) -> int:
    rows, cols = M_bits.shape
    pad = (-cols) % 64
    M_pad = np.pad(M_bits, ((0, 0), (0, pad))) if pad else M_bits
    words = np.packbits(M_pad, axis=1, bitorder="little").view("<u8").copy()
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        w_idx = c >> 6
        bit = np.uint64(1) << np.uint64(c & 63)
        hits = np.flatnonzero((words[r:, w_idx] & bit) != 0)
        if hits.size == 0:
            continue
        piv = r + int(hits[0])
        if piv != r:
            words[[r, piv]] = words[[piv, r]]
        if hits.size > 1:
            words[r + hits[1:]] ^= words[r]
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
    return np.array(sorted(flats), dtype=np.int32)


def _sample_M_var_parity(L: int, k: int, d1_max: int, rng: np.random.Generator) -> np.ndarray:
    t = 2 * L
    M = np.zeros((L, t), dtype=np.uint8)
    for b in range(L):
        cols = rng.integers(0, t, size=(k, d1_max), dtype=np.int32)
        for i in range(k):
            if np.unique(cols[i]).size < d1_max:
                cols[i] = rng.choice(t, size=d1_max, replace=False)
        coins = rng.integers(0, 2, size=k, dtype=np.uint8)
        np.bitwise_xor.at(M[b], cols[:, : d1_max - 1].ravel(), 1)
        extra_cols = cols[coins == 1, d1_max - 1]
        if extra_cols.size:
            np.bitwise_xor.at(M[b], extra_cols, 1)
    return M


def check_r1_density(L: int, k: int, m: int, d_msg: int, d1_max: int = 16, n_trials: int = 3) -> dict[str, Any]:
    t_cols = 2 * L
    d1_bar = d1_max - 0.5
    p_row_theory = 0.5 * (1.0 - (1.0 - d1_bar / L) ** k)
    p_4_theory = 0.5 * (1.0 - (1.0 - d1_bar / L) ** (4 * k))
    w_4_theory = t_cols * p_4_theory
    rm_checks = _rm35_weight4_supports()

    densities, odd_fracs, uM_weights = [], [], []
    one_not_in_ker = 0
    full_rank_count = 0

    for trial in range(n_trials):
        rng = np.random.default_rng(91_000 + d1_max * 1000 + L + k + trial)
        M = _sample_M_var_parity(L, k, d1_max, rng)
        rw = M.sum(axis=1)
        densities.append(float(rw.mean() / t_cols))
        odd_fracs.append(float(np.mean((rw & 1) == 1)))
        if np.any((rw & 1) == 1):
            one_not_in_ker += 1
        if _gf2_rank_packed(M) == L:
            full_rank_count += 1
        for blk in range(min(4, L // 32)):
            M_blk = M[blk * 32 : (blk + 1) * 32]
            uM = np.bitwise_xor.reduce(M_blk[rm_checks], axis=1)
            uM_weights.append(uM.sum(axis=1))

    all_ws = np.concatenate(uM_weights)
    mean_w4 = float(all_ws.mean())
    min_w4 = int(all_ws.min())
    return {
        "d1_pair": f"{{{d1_max - 1},{d1_max}}}",
        "theory_density": p_row_theory,
        "emp_density": float(np.mean(densities)),
        "odd_row_frac": float(np.mean(odd_fracs)),
        "one_not_in_ker": f"{one_not_in_ker}/{n_trials}",
        "full_rank": f"{full_rank_count}/{n_trials}",
        "uM_wt4_theory": w_4_theory,
        "uM_wt4_mean": mean_w4,
        "uM_wt4_min": min_w4,
        "log2_ambient_coset_min": _log_comb(t_cols, min_w4) - d_msg,
    }


# ---------------------------------------------------------------------------
# Full candidate evaluation (zero empty cells for Table 3 & Table 8)
# ---------------------------------------------------------------------------
def evaluate_full_candidate(
    label: str,
    n_out: int,
    dual: bool,
    k: int,
    tier: int,
    d_msg: int,
    n: int,
    pool: ProcessPoolExecutor,
    *,
    w_override: int | None = None,
    timeout_s: int = 25,
    run_r1_check: bool = False,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    d, c = 3, 12
    m = 4 * n
    L = (64 if dual else 32) * n_out
    payload_bytes = d_msg // 8
    dim_ct = n + d_msg

    if w_override is not None:
        w_ct = w_override
        dfr_info = fixed_weight_dfr_bound(n_out, k, m, w_ct, dual=dual)
        w_max_tier, _ = max_passing_w(n_out, k, m, tier, dual=dual)
    else:
        w_ct, dfr_info = max_passing_w(n_out, k, m, tier, dual=dual)
        w_max_tier = w_ct

    # Internal amortized Dumer
    ct_int = dumer_isd_bitops(m, dim_ct, w_ct, num_targets=1, gauss_model="amortized")
    dual_int = dumer_isd_bitops(m, m - dim_ct, k, num_targets=L, doom_sqrt=True, gauss_model="amortized")

    # CryptographicEstimators 2.1.1 CT ISD (bit=1 and bit=0, with memory)
    ct1_algo, ct1_t, ct1_m, ct1_all = run_sd_suite(
        m, dim_ct, w_ct, algo_names=FAST_ALGOS, bit_complexities=1, timeout_s=timeout_s, pool=pool
    )
    ct0_algo, ct0_t, ct0_m, ct0_all = run_sd_suite(
        m, dim_ct, w_ct, algo_names=FAST_ALGOS, bit_complexities=0, timeout_s=timeout_s, pool=pool
    )

    # Dual Key Recovery (nsolutions = log2(L))
    nsol = math.log2(L)
    dual1_algo, dual1_t, dual1_m, _ = run_sd_suite(
        m, m - dim_ct, k, algo_names=FAST_ALGOS, bit_complexities=1, nsolutions=nsol, timeout_s=timeout_s, pool=pool
    )
    dual0_algo, dual0_t, dual0_m, _ = run_sd_suite(
        m, m - dim_ct, k, algo_names=FAST_ALGOS, bit_complexities=0, nsolutions=nsol, timeout_s=timeout_s, pool=pool
    )

    # Sparse-H-aware ISD analysis & Fixed-CT GE
    ct_prange_b1 = ct1_all["Prange"]["time"]
    ct_prange_b0 = ct0_all["Prange"]["time"]
    sparse_h = sparse_h_isd_analysis(n, m, d_msg, w_ct, ct1_t, ct0_t, ct_prange_b1, ct_prange_b0)

    # Corrected 2-core peeling (Mode A & Mode B)
    peeling = run_corrected_peeling(n, m, c, k, L, d_msg, pool=pool, timeout_s=timeout_s)

    # Kikuchi (planted NC at ell*, ell*-1, ell*-2 + exact ambient 3-sparse CT)
    kik = kikuchi_all_metrics(n, m, c, k, w_ct)

    # Quantum Table 8 metrics
    tp = sparse_h["prange_hit_bits"]
    tg = ct_prange_b1 - tp
    q_prange = 0.5 * tp + tg
    peel_a_b1 = peeling["mode_A_multi_target"]["sdest_bit1_best"]["bit1_total"]
    peel_b_b1 = peeling["mode_B_single_target"]["sdest_bit1_best"]["bit1_total"]
    peel_a_b0 = peeling["mode_A_multi_target"]["sdest_bit0_best"]["bit0_total"]
    peel_b_b0 = peeling["mode_B_single_target"]["sdest_bit0_best"]["bit0_total"]

    quantum = {
        "ct_grover_05x_bit1": 0.5 * ct1_t,
        "ct_grover_05x_bit0": 0.5 * ct0_t,
        "ct_kt_058x_bit1": 0.58 * ct1_t,
        "ct_kt_058x_bit0": 0.58 * ct0_t,
        "ct_bernstein_q_prange": q_prange,
        "ct_bernstein_tp": tp,
        "ct_bernstein_tg": tg,
        "dual_grover_05x_bit1": 0.5 * dual1_t,
        "dual_grover_05x_bit0": 0.5 * dual0_t,
        "peel_mode_A_grover_05x_bit1": 0.5 * peel_a_b1,
        "peel_mode_A_grover_05x_bit0": 0.5 * peel_a_b0,
        "peel_mode_B_grover_05x_bit1": 0.5 * peel_b_b1,
        "peel_mode_B_grover_05x_bit0": 0.5 * peel_b_b0,
        "kikuchi": kik,
    }

    wires = wire_sizes(n, m, L, k, payload_bytes)
    planted_frac = (L * k) / m

    r1_info = check_r1_density(L, k, m, d_msg, d1_max=16, n_trials=3) if run_r1_check else None

    out = {
        "label": label,
        "n_out": n_out,
        "dual": dual,
        "L": L,
        "k": k,
        "tier": tier,
        "d_msg": d_msg,
        "n": n,
        "m": m,
        "w_ct": w_ct,
        "w_max_tier": w_max_tier,
        "w_over_m": w_ct / m,
        "planted_frac": planted_frac,
        "dfr": dfr_info,
        "wires": wires,
        "classical": {
            "ct_internal_dumer": ct_int["log2_bitops"],
            "dual_internal_dumer": dual_int["log2_bitops"],
            "ct_bit1": ct1_t,
            "ct_bit1_mem": ct1_m,
            "ct_bit1_algo": ct1_algo,
            "ct_bit0": ct0_t,
            "ct_bit0_mem": ct0_m,
            "ct_bit0_algo": ct0_algo,
            "dual_bit1": dual1_t,
            "dual_bit1_mem": dual1_m,
            "dual_bit1_algo": dual1_algo,
            "dual_bit0": dual0_t,
            "dual_bit0_mem": dual0_m,
            "dual_bit0_algo": dual0_algo,
            "sparse_h_analysis": sparse_h,
        },
        "peeling": peeling,
        "quantum": quantum,
        "r1_density_check": r1_info,
        "elapsed_s": round(time.perf_counter() - t0, 1),
    }

    print(
        f"  [FULL] {label:<28} | n={n:,} m={m:,} w={w_ct} ({wires['isog_version']}) | "
        f"DFR=2^{dfr_info['log2_dfr_tilted']:.2f} | "
        f"CT b1={ct1_t:.2f}({ct1_algo},m={ct1_m:.1f}) b0={ct0_t:.2f}({ct0_algo},m={ct0_m:.1f}) | "
        f"Dual b1={dual1_t:.2f} b0={dual0_t:.2f} | "
        f"PeelA={peel_a_b1:.2f}/{peel_a_b0:.2f} PeelB={peel_b_b1:.2f}/{peel_b_b0:.2f} | "
        f"SpGE={sparse_h['fixed_sparse_ge_std']:.2f} | "
        f"Kik(t1/t2 q)={kik['planted_tight_1']['quadratic_05x']:.2f}/{kik['planted_tight_2']['quadratic_05x']:.2f} | "
        f"PK={wires['pk_kib']:.1f}KiB CT={wires['ct_kib']:.1f}KiB ({out['elapsed_s']}s)",
        flush=True,
    )
    return out


# ---------------------------------------------------------------------------
# Fast sizing search for a given (n_out, k, tier, targets)
# ---------------------------------------------------------------------------
def find_min_n(
    n_out: int,
    k: int,
    tier: int,
    d_msg: int,
    dual: bool,
    *,
    target_bit0: float,
    target_bit1: float,
    target_tight1_quad: float,
    target_tight2_quad: float,
    target_sparse_ge: float,
    max_planted_frac: float,
    pool: ProcessPoolExecutor,
    timeout_s: int = 20,
) -> dict[str, Any]:
    """Find smallest even n satisfying all hard floors."""
    c = 12
    L = (64 if dual else 32) * n_out
    n_pack = math.ceil((L * k) / (4.0 * max_planted_frac))
    if n_pack % 2 == 1:
        n_pack += 1

    # Check Kikuchi feasibility at n_pack and at large n (up to 150,000 for 128-bit)
    def _kik_ok(n_val: int) -> bool:
        nc = kikuchi_nc_work(n_val, c, k)
        ell = int(nc["ell_star"])
        pref = math.log2(2 * math.comb(c, 2) * n_val)
        t1 = 0.5 * (pref + _log_comb(n_val - 4, ell - 3))
        t2 = 0.5 * (pref + _log_comb(n_val - 4, ell - 4))
        return t1 >= target_tight1_quad and t2 >= target_tight2_quad

    if not _kik_ok(200_000):
        nc = kikuchi_nc_work(max(n_pack, 50_000), c, k)
        ell = int(nc["ell_star"])
        pref = math.log2(2 * math.comb(c, 2) * max(n_pack, 50_000))
        t1 = 0.5 * (pref + _log_comb(max(n_pack, 50_000) - 4, ell - 3))
        t2 = 0.5 * (pref + _log_comb(max(n_pack, 50_000) - 4, ell - 4))
        return {
            "feasible": False,
            "reason": f"Kikuchi infeasible at k={k} (ell*={ell}, t1_quad@50k={t1:.2f}, t2_quad@50k={t2:.2f})",
            "n_out": n_out, "k": k, "tier": tier, "L": L,
        }

    # Find minimum even n passing Kikuchi first
    n_kik = n_pack
    while not _kik_ok(n_kik):
        n_kik += 2000
    if n_kik > n_pack:
        lo_k, hi_k = max(n_pack, n_kik - 2000), n_kik
        while hi_k - lo_k > 2:
            mid = ((lo_k + hi_k) // 4) * 2
            if _kik_ok(mid):
                hi_k = mid
            else:
                lo_k = mid
        n_kik = hi_k

    def _passes_fast(n_val: int) -> bool:
        if not _kik_ok(n_val):
            return False
        m_val = 4 * n_val
        dim_ct = n_val + d_msg
        w_val, _ = max_passing_w(n_out, k, m_val, tier, dual=dual)
        prange_hit = _log_comb(m_val, w_val) - _log_comb(m_val - dim_ct, w_val)
        sp_ge = prange_hit + math.log2(3.0 * (dim_ct ** 2))
        if sp_ge < target_sparse_ge:
            return False
        # Quick Dumer check before SDEstimator if far below
        f0 = pool.submit(_eval_one_sd, ("Stern", m_val, dim_ct, w_val, 0, None, timeout_s))
        f1 = pool.submit(_eval_one_sd, ("Stern", m_val, dim_ct, w_val, 1, None, timeout_s))
        t0_val = f0.result()[1]["time"]
        t1_val = f1.result()[1]["time"]
        return t0_val >= target_bit0 and t1_val >= target_bit1

    lo = n_kik
    if _passes_fast(lo):
        n_star = lo
    else:
        hi = lo + 4000
        while not _passes_fast(hi):
            lo = hi
            hi += 4000
            if hi > 300_000:
                return {"feasible": False, "reason": "n > 300,000", "n_out": n_out, "k": k, "tier": tier, "L": L}
        while hi - lo > 2:
            mid = ((lo + hi) // 4) * 2
            if _passes_fast(mid):
                hi = mid
            else:
                lo = mid
        n_star = hi

    # Verify against all FAST_ALGOS (in case BJMMd2/BallCollision/MayOzerovD2 is slightly below Stern)
    while True:
        m_star = 4 * n_star
        dim_ct = n_star + d_msg
        w_star, dfr_info = max_passing_w(n_out, k, m_star, tier, dual=dual)
        a0, t0_val, _, _ = run_sd_suite(
            m_star, dim_ct, w_star, algo_names=FAST_ALGOS, bit_complexities=0, timeout_s=timeout_s, pool=pool
        )
        a1, t1_val, _, _ = run_sd_suite(
            m_star, dim_ct, w_star, algo_names=FAST_ALGOS, bit_complexities=1, timeout_s=timeout_s, pool=pool
        )
        prange_hit = _log_comb(m_star, w_star) - _log_comb(m_star - dim_ct, w_star)
        sp_ge = prange_hit + math.log2(3.0 * (dim_ct ** 2))
        if t0_val >= target_bit0 and t1_val >= target_bit1 and sp_ge >= target_sparse_ge:
            break
        # Step proportionally to deficit
        deficit = max(target_bit0 - t0_val, target_bit1 - t1_val, target_sparse_ge - sp_ge)
        step = max(2, int(round(deficit * 400)) // 2 * 2)
        n_star += step

    wires = wire_sizes(n_star, 4 * n_star, L, k, d_msg // 8)
    kik = kikuchi_all_metrics(n_star, 4 * n_star, c, k, w_star)
    return {
        "feasible": True,
        "n_out": n_out, "k": k, "tier": tier, "L": L,
        "n": n_star, "m": 4 * n_star, "w_ct": w_star,
        "planted_frac": (L * k) / (4 * n_star),
        "log2_dfr_tilted": dfr_info["log2_dfr_tilted"],
        "ct_bit0": t0_val, "ct_bit0_algo": a0,
        "ct_bit1": t1_val, "ct_bit1_algo": a1,
        "fixed_sparse_ge": sp_ge,
        "tight1_quad": kik["planted_tight_1"]["quadratic_05x"],
        "tight2_quad": kik["planted_tight_2"]["quadratic_05x"],
        "ell_star": kik["planted_ell_star"]["ell"],
        "pk_bytes": wires["pk_bytes"],
        "ct_bytes": wires["ct_bytes"],
        "pk_plus_ct_bytes": wires["pk_plus_ct_bytes"],
        "isog_v1_compatible": wires["isog_v1_compatible"],
    }


# ---------------------------------------------------------------------------
# Section 3: Explicit Dual-LPN Baseline Derivation
# ---------------------------------------------------------------------------
def run_dual_lpn_derivation(
    eph_best: dict[str, Any],
    stat_best: dict[str, Any],
    stat256: dict[str, Any],
    pool: ProcessPoolExecutor,
    timeout_s: int = 25,
) -> dict[str, Any]:
    """Reproduce exact repo Dual-LPN formulas (Category 1 and Category 5) + verify with SDEstimator."""
    # 1. Exact repo Category-1 baseline from python/src/sizing/dual_lpn.py
    iso_legacy, cat1_legacy_rows = compare_dual_lpn()
    cat1_sq2 = next(r for r in cat1_legacy_rows if r["layout"] == "Square" and r["overlaps"] == 2)

    # 2. Exact repo Category-5 baseline from experiments/cat5_sizing_sweep.py
    # Uses Static256 projected BER, weight = ceil(256 / 0.85) = 302, side = isqrt(L - 1) + 1
    def _build_dual_lpn_row(
        name: str, security_bits: int, L: int, target_ber: float, two_overlaps: bool = True
    ) -> dict[str, Any]:
        weight = math.ceil(security_bits / 0.85)
        side = math.isqrt(L - 1) + 1
        n = _minimum_n(target_ber, weight, two_overlaps)
        m_samples = 2 * n
        pk_bytes = 32 + (m_samples * side + 7) // 8
        ct_bytes = (n * side + side * side + 7) // 8
        actual_ber = dual_lpn_projected_ber(n, weight, two_overlaps)
        # Check actual ISD work factor of the LPN instance (length 2n, dim n, noise weight)
        # Note: for n > 100k, SDEstimator on (2n, n, w) with rate 1/2 is well-defined
        dumer_int = dumer_isd_bitops(m_samples, n, weight, num_targets=1, gauss_model="amortized")
        a1, t1, m1, _ = run_sd_suite(
            m_samples, n, weight, algo_names=CORE4_ALGOS, bit_complexities=1, timeout_s=timeout_s, pool=pool
        )
        a0, t0, m0, _ = run_sd_suite(
            m_samples, n, weight, algo_names=CORE4_ALGOS, bit_complexities=0, timeout_s=timeout_s, pool=pool
        )
        # Also evaluate single-secret-row (n, n/2? no, C1 = R^T A + E1 has length n, dim? No: A is 2n x n,
        # so B = A S + E has length 2n, dim n, wt(e) = weight; C1^T = A^T R + E1^T has length n, noise wt = weight,
        # which is an LPN-like or syndrome decoding instance of length 2n+n? Actually in Alekhnovich/Dual-LPN:
        # B = A S + E (2n x a, A is 2n x n, S is n x a, E has col weight w) -> SD(2n, n, w)
        # C1 = R^T A + E1 (b x n, R has row weight w in F_2^{2n}, E1 has row weight w in F_2^n) -> SD(2n + n, n? No: [A^T | I_n] [R; E1] = C1^T, length 3n, dim 2n, weight 2w or per-block (2n, n, w)).
        return {
            "name": name,
            "security_target_bits": security_bits,
            "overlaps": 2 if two_overlaps else 1,
            "L": L,
            "layout": "Square",
            "a": side,
            "b": side,
            "padding_bits": side * side - L,
            "n": n,
            "m_samples": m_samples,
            "weight_proxy": weight,
            "noise_rate_E": weight / m_samples,
            "noise_rate_E1": weight / n if two_overlaps else 0.0,
            "target_projected_ber": target_ber,
            "actual_projected_ber": actual_ber,
            "pk_formula": "32 + ceil(2*n*a / 8)",
            "ct_formula": "ceil((n*b + a*b) / 8)",
            "pk_bytes": pk_bytes,
            "pk_kib": pk_bytes / 1024.0,
            "ct_bytes": ct_bytes,
            "ct_kib": ct_bytes / 1024.0,
            "pk_plus_ct_kib": (pk_bytes + ct_bytes) / 1024.0,
            "sd_2n_n_w_internal_dumer": dumer_int["log2_bitops"],
            "sd_2n_n_w_bit1": t1,
            "sd_2n_n_w_bit1_algo": a1,
            "sd_2n_n_w_bit1_mem": m1,
            "sd_2n_n_w_bit0": t0,
            "sd_2n_n_w_bit0_algo": a0,
            "sd_2n_n_w_bit0_mem": m0,
        }

    # Evaluate SDEstimator on legacy Cat-1 square 2-overlap too
    cat1_legacy_full = _build_dual_lpn_row(
        "Cat-1 Legacy (RS(64,16)+Golay(20,8,8), DFR<2^-40)",
        128,
        cat1_sq2["encoded_bits"],
        cat1_sq2["target_marginal_ber"],
        two_overlaps=True,
    )
    cat1_v08_eph = _build_dual_lpn_row(
        f"Cat-1 Matched to v0.8 Ephemeral ({eph_best['label']})",
        128,
        eph_best["L"],
        eph_best["dfr"]["p_hyp"],
        two_overlaps=True,
    )
    cat1_v08_stat = _build_dual_lpn_row(
        f"Cat-1 Matched to v0.8 Static ({stat_best['label']})",
        128,
        stat_best["L"],
        stat_best["dfr"]["p_hyp"],
        two_overlaps=True,
    )
    cat5_stat256 = _build_dual_lpn_row(
        f"Cat-5 Matched to Static256 ({stat256['label']})",
        256,
        stat256["L"],
        stat256["dfr"]["p_hyp"],
        two_overlaps=True,
    )

    return {
        "source_files": [
            "python/src/sizing/dual_lpn.py",
            "python/src/sizing/baselines.py",
            "experiments/cat5_sizing_sweep.py",
        ],
        "formulas": {
            "weight_proxy": "w = ceil(lambda / 0.85)  (151 for lambda=128, 302 for lambda=256)",
            "matrix_dims": "A in F_2^{(2n) x n}, S in F_2^{n x a}, B = A S + E in F_2^{(2n) x a}, C1 = R^T A + E1 in F_2^{b x n}, C2 = R^T B + M in F_2^{b x a}",
            "square_layout": "a = b = isqrt(L - 1) + 1",
            "overlap_ber_1": "p1(n, w) = Pr[|supp(r) cap supp(e)| is odd] for uniform weight-w subsets of [2n]",
            "overlap_ber_2": "p2(n, w) = p1(2n, w) + p1(n, w) - 2*p1(2n, w)*p1(n, w)",
            "n_selection": "smallest n >= 2w such that p2(n, w) <= target_projected_ber",
            "pk_bytes": "32 + ceil(2*n*a / 8)  (32B seed for A + packed B)",
            "ct_bytes": "ceil((n*b + a*b) / 8)  (packed C1 || C2)",
        },
        "legacy_cat1_isograph_ref": {
            "codec": "RS(64,16) + Golay(20,8,8)",
            "L": iso_legacy["L"],
            "projected_ber": iso_legacy["projected_ber"],
            "n": iso_legacy["n"],
            "pk_bytes": iso_legacy["pk_bytes"],
            "ct_bytes": iso_legacy["ct_bytes"],
        },
        "legacy_cat1_all_layouts": cat1_legacy_rows,
        "verified_baselines": [
            cat1_legacy_full,
            cat1_v08_eph,
            cat1_v08_stat,
            cat5_stat256,
        ],
    }


# ---------------------------------------------------------------------------
# Main orchestration
# ---------------------------------------------------------------------------
def main() -> None:
    parser = argparse.ArgumentParser(description="Pass 1 (v0.8 Hardening) Sizing Audit")
    parser.add_argument("--workers", type=int, default=min(10, os.cpu_count() or 4))
    parser.add_argument("--sd-timeout", type=int, default=25)
    parser.add_argument(
        "--out",
        "--json-out",
        dest="out",
        type=str,
        default=str(RESULTS_DIR / "sizing.json"),
    )
    parser.add_argument("--require-clean", action="store_true")
    args = parser.parse_args()

    t_all = time.perf_counter()
    report: dict[str, Any] = {
        "meta": {
            "d": 3, "c": 12, "m_over_n": 4, "d1_set": [15, 16],
            "noise_model": "fixed_weight_S_{m, w_ct}",
            "workers": args.workers,
        }
    }

    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        # ===================================================================
        # 1. EPHEMERAL SWEEP (128-bit, DFR <= -40, also checking -48 and -64)
        # ===================================================================
        print("\n" + "=" * 100)
        print("1. EPHEMERAL SWEEP (CT bit0 >= 136, bit1 >= 153, TightKik 0.5x >= 70, Tight2 >= 64, SpGE >= 155)")
        print("=" * 100, flush=True)

        eph_sweep = []
        for tier in (40, 48, 64):
            n_out_list = (40, 42, 44, 46, 48) if tier == 40 else (44, 46, 48, 50, 52)
            for n_out in n_out_list:
                for k in (112, 116, 120):
                    res = find_min_n(
                        n_out, k, tier, 128, False,
                        target_bit0=136.0, target_bit1=153.0,
                        target_tight1_quad=70.0, target_tight2_quad=64.0,
                        target_sparse_ge=155.0, max_planted_frac=0.85,
                        pool=pool, timeout_s=args.sd_timeout,
                    )
                    eph_sweep.append(res)
                    if res["feasible"]:
                        print(
                            f"  tier={tier:2d} RS({n_out},22) k={k:3d} | n={res['n']:6,} w={res['w_ct']:3d} | "
                            f"DFR=2^{res['log2_dfr_tilted']:.1f} | b0={res['ct_bit0']:.2f} b1={res['ct_bit1']:.2f} | "
                            f"SpGE={res['fixed_sparse_ge']:.1f} | KikQ={res['tight1_quad']:.2f}/{res['tight2_quad']:.2f} | "
                            f"Lk/m={res['planted_frac']:.3f} | PK={res['pk_bytes']/1024:.1f}KiB CT={res['ct_bytes']/1024:.1f}KiB "
                            f"v1={res['isog_v1_compatible']}",
                            flush=True,
                        )
        report["ephemeral_sweep"] = eph_sweep

        # Select top Ephemeral candidates for full evaluation:
        # Top 3 by PK+CT for tier 40, plus best by PK+CT for tier 48 and tier 64
        eph_t40 = sorted([r for r in eph_sweep if r["feasible"] and r["tier"] == 40], key=lambda r: r["pk_plus_ct_bytes"])
        eph_t48 = sorted([r for r in eph_sweep if r["feasible"] and r["tier"] == 48], key=lambda r: r["pk_plus_ct_bytes"])
        eph_t64 = sorted([r for r in eph_sweep if r["feasible"] and r["tier"] == 64], key=lambda r: r["pk_plus_ct_bytes"])

        eph_selected = []
        seen_eph = set()
        for r in eph_t40[:3] + eph_t48[:1] + eph_t64[:1]:
            key = (r["tier"], r["n_out"], r["k"], r["n"])
            if key not in seen_eph:
                seen_eph.add(key)
                eph_selected.append(r)

        print("\n--- Full Evaluation of Top Ephemeral Candidates ---", flush=True)
        eph_full = []
        for idx, r in enumerate(eph_selected):
            lbl = f"Ephemeral-T{r['tier']}-RS{r['n_out']}-k{r['k']}"
            eph_full.append(
                evaluate_full_candidate(
                    lbl, r["n_out"], False, r["k"], r["tier"], 128, r["n"], pool,
                    timeout_s=args.sd_timeout, run_r1_check=(idx == 0),
                )
            )
        report["ephemeral_top_candidates"] = eph_full

        # ===================================================================
        # 2. STATIC SWEEP (128-bit, DFR <= -128, CT bit0 >= 145)
        # ===================================================================
        print("\n" + "=" * 100)
        print("2. STATIC SWEEP (DFR <= 2^-128, CT bit0 >= 145, TightKik 0.5x >= 70, n_out in {56,58,60,62}, k in {108,112,116,120})")
        print("=" * 100, flush=True)

        stat_sweep = []
        for n_out in (56, 58, 60, 62):
            for k in (108, 112, 116, 120):
                res = find_min_n(
                    n_out, k, 128, 128, False,
                    target_bit0=145.0, target_bit1=160.0,
                    target_tight1_quad=70.0, target_tight2_quad=64.0,
                    target_sparse_ge=160.0, max_planted_frac=0.85,
                    pool=pool, timeout_s=args.sd_timeout,
                )
                stat_sweep.append(res)
                if res["feasible"]:
                    print(
                        f"  RS({n_out},22) k={k:3d} | n={res['n']:6,} w={res['w_ct']:3d} | "
                        f"DFR=2^{res['log2_dfr_tilted']:.1f} | b0={res['ct_bit0']:.2f} b1={res['ct_bit1']:.2f} | "
                        f"SpGE={res['fixed_sparse_ge']:.1f} | KikQ={res['tight1_quad']:.2f}/{res['tight2_quad']:.2f} | "
                        f"Lk/m={res['planted_frac']:.3f} | PK={res['pk_bytes']/1024:.1f}KiB CT={res['ct_bytes']/1024:.1f}KiB "
                        f"v1={res['isog_v1_compatible']}",
                        flush=True,
                    )
                else:
                    print(f"  RS({n_out},22) k={k:3d} | INFEASIBLE: {res['reason']}", flush=True)
        report["static_sweep"] = stat_sweep

        # Select top 3 Pareto-frontier Static candidates (minimize PK+CT, also include best ISOG v1 if any)
        stat_ok = sorted([r for r in stat_sweep if r["feasible"]], key=lambda r: r["pk_plus_ct_bytes"])
        stat_v1 = sorted([r for r in stat_ok if r["isog_v1_compatible"]], key=lambda r: r["pk_plus_ct_bytes"])
        stat_selected = []
        seen_stat = set()
        for r in (stat_v1[:2] + stat_ok[:3]):
            key = (r["n_out"], r["k"], r["n"])
            if key not in seen_stat:
                seen_stat.add(key)
                stat_selected.append(r)
            if len(stat_selected) >= 3:
                break

        print("\n--- Full Evaluation of Top 3 Static Candidates ---", flush=True)
        stat_full = []
        for idx, r in enumerate(stat_selected):
            lbl = f"Static-T128-RS{r['n_out']}-k{r['k']}"
            stat_full.append(
                evaluate_full_candidate(
                    lbl, r["n_out"], False, r["k"], 128, 128, r["n"], pool,
                    timeout_s=args.sd_timeout, run_r1_check=(idx == 0),
                )
            )
        report["static_top_candidates"] = stat_full

        # ===================================================================
        # 3. STATIC256 AUDIT (current n=221,366, m=885,464, k=196, w_ct=682)
        # ===================================================================
        print("\n" + "=" * 100)
        print("3. STATIC256 AUDIT (n=221,366, m=885,464, k=196, w_ct=682, dual RS(60,22))")
        print("=" * 100, flush=True)

        stat256_full = evaluate_full_candidate(
            "Static256-RS60x2-k196",
            60, True, 196, 128, 256, 221_366, pool,
            w_override=682, timeout_s=args.sd_timeout, run_r1_check=True,
        )
        report["static256_audit"] = stat256_full

        # ===================================================================
        # 4. EXPLICIT DUAL-LPN BASELINE DERIVATION
        # ===================================================================
        print("\n" + "=" * 100)
        print("4. EXPLICIT DUAL-LPN BASELINE DERIVATION (Category 1 & Category 5)")
        print("=" * 100, flush=True)

        dual_lpn_report = run_dual_lpn_derivation(
            eph_full[0], stat_full[0], stat256_full, pool, timeout_s=args.sd_timeout
        )
        for row in dual_lpn_report["verified_baselines"]:
            print(
                f"  {row['name']:<52} | n={row['n']:7,} m={row['m_samples']:7,} w={row['weight_proxy']:3d} | "
                f"a=b={row['a']:2d} | BER={row['actual_projected_ber']:.5f} | "
                f"PK={row['pk_kib']:8.2f}KiB CT={row['ct_kib']:7.2f}KiB | "
                f"SD(2n,n,w) b1={row['sd_2n_n_w_bit1']:.2f}({row['sd_2n_n_w_bit1_algo']}) "
                f"b0={row['sd_2n_n_w_bit0']:.2f}({row['sd_2n_n_w_bit0_algo']})",
                flush=True,
            )
        report["dual_lpn_derivation"] = dual_lpn_report

    report["total_wall_clock_s"] = round(time.perf_counter() - t_all, 1)
    out_path = write_result(
        "sizing",
        report,
        out_path=Path(args.out),
        require_clean=args.require_clean,
    )
    print(f"\nDONE in {report['total_wall_clock_s']:.1f}s. JSON written to {out_path}", flush=True)


if __name__ == "__main__":
    main()
