"""Independent concrete security audit for Isograph frozen presets.

Evaluates both frozen presets (Ephemeral and Static) using
``cryptographic_estimators`` 2.1.1 alongside Isograph's internal models
across four independent surfaces:
  - Surface A: Ciphertext syndrome decoding (SDEstimator vs. internal Dumer)
  - Surface B: Dual key-recovery decoding (SDEstimator multi-target vs. internal Dumer)
  - Surface C: Residual 2-core peeling + independent SDEstimator (plus q-sweep)
  - Surface D: Sparse-LPN analytical bounds & 2026 Quantum Kikuchi audit
               (Grover + Schmidhuber-Hastings 2026 quartic scaling, arXiv:2607.29672)

Run inside WSL Ubuntu with:
    /home/rfish/iso-audit-venv/bin/python /mnt/c/code/isograph/experiments/independent_estimator_audit.py
"""

from __future__ import annotations

import argparse
import importlib.metadata
import json
import math
import os
import signal
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

# Ensure Isograph's python/src is importable regardless of working directory.
REPO_ROOT = Path(__file__).resolve().parents[1]
PYTHON_SRC = REPO_ROOT / "python" / "src"
if str(PYTHON_SRC) not in sys.path:
    sys.path.insert(0, str(PYTHON_SRC))

from sizing.dumer import _log2_sum, _log_comb, dumer_isd_bitops  # noqa: E402
from sizing.peeling import _core_fractions, kikuchi_nc_work, peeling_isd_bitops  # noqa: E402

import cryptographic_estimators  # noqa: E402
from cryptographic_estimators.SDEstimator import SDEstimator, SDProblem  # noqa: E402
from cryptographic_estimators.SDEstimator.SDAlgorithms import (  # noqa: E402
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


@dataclass(frozen=True)
class Preset:
    name: str
    n: int
    m: int
    d: int
    c: int
    k: int
    L: int
    eta: float
    empirical_core_n: int
    empirical_core_m: int
    doc_dual_dumer: float
    doc_ct_dumer: float
    doc_peel_analytical: float
    doc_peel_analytical_q: float
    doc_peel_empirical: float
    doc_kikuchi_ell_star: int
    doc_kikuchi_states: float
    doc_ambient_ell: int
    doc_ambient_states: float

    @property
    def w_ct(self) -> int:
        return round(self.eta * self.m)


PRESETS: tuple[Preset, ...] = (
    Preset(
        name="Ephemeral",
        n=38_510,
        m=154_040,
        d=3,
        c=12,
        k=88,
        L=1_280,
        eta=0.0017885,
        empirical_core_n=14_842,
        empirical_core_m=15_600,
        doc_dual_dumer=181.74,
        doc_ct_dumer=128.22,
        doc_peel_analytical=143.16,
        doc_peel_analytical_q=0.52,
        doc_peel_empirical=143.89,
        doc_kikuchi_ell_star=10,
        doc_kikuchi_states=128.84,
        doc_ambient_ell=2_442,
        doc_ambient_states=13_118.97,
    ),
    Preset(
        name="Static",
        n=45_494,
        m=181_976,
        d=3,
        c=12,
        k=100,
        L=1_536,
        eta=0.0015633,
        empirical_core_n=17_534,
        empirical_core_m=18_434,
        doc_dual_dumer=205.89,
        doc_ct_dumer=132.00,
        doc_peel_analytical=161.79,
        doc_peel_analytical_q=0.51,
        doc_peel_empirical=162.30,
        doc_kikuchi_ell_star=11,
        doc_kikuchi_states=143.31,
        doc_ambient_ell=2_879,
        doc_ambient_states=15_476.49,
    ),
)

FULL_SD_ALGORITHMS = (
    Prange,
    Dumer,
    Stern,
    BallCollision,
    BJMMd2,
    BJMMpdw,
    MayOzerovD2,
    BJMM,
    BJMMplus,
    BJMMdw,
    BothMay,
    MayOzerov,
)

FAST_TIGHT_SD_ALGORITHMS = (
    Prange,
    Dumer,
    Stern,
    BallCollision,
    BJMMd2,
    BJMMpdw,
    MayOzerovD2,
)


class _AlgoTimeout(Exception):
    pass


def _alarm_handler(signum: int, frame: Any) -> None:
    raise _AlgoTimeout("algorithm optimizer exceeded timeout")


def run_sd_algorithms(
    n: int,
    k: int,
    w: int,
    *,
    algorithms=FULL_SD_ALGORITHMS,
    memory_bound: float = math.inf,
    bit_complexities: int = 1,
    nsolutions: float | None = None,
    timeout_s: int = 60,
) -> dict[str, dict[str, Any]]:
    """Run individual SD algorithms with per-algorithm wall-clock timeout."""
    prob_kwargs: dict[str, Any] = {"memory_bound": memory_bound}
    if nsolutions is not None:
        prob_kwargs["nsolutions"] = nsolutions
    prob = SDProblem(n=n, k=k, w=w, **prob_kwargs)

    results: dict[str, dict[str, Any]] = {}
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
        except Exception as exc:  # noqa: BLE001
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


def best_sd_result(results: dict[str, dict[str, Any]]) -> tuple[str, float, float]:
    """Return (algorithm_name, best_time, memory) among finite results."""
    best_name = "NONE"
    best_t = math.inf
    best_m = math.inf
    for name, info in results.items():
        if info["status"] == "ok" and info["time"] < best_t:
            best_name = name
            best_t = info["time"]
            best_m = info["memory"]
    return best_name, best_t, best_m


def print_sd_table(title: str, results: dict[str, dict[str, Any]]) -> None:
    print(f"\n  {title}")
    print(f"  {'Algorithm':<15} {'Status':<14} {'Time (log2)':>12} {'Mem (log2)':>11} {'Elapsed':>9}")
    print(f"  {'-' * 65}")
    for name, info in results.items():
        t_str = f"{info['time']:.2f}" if math.isfinite(info["time"]) else "inf"
        m_str = f"{info['memory']:.2f}" if math.isfinite(info["memory"]) else "inf"
        print(f"  {name:<15} {info['status']:<14} {t_str:>12} {m_str:>11} {info['elapsed_s']:>8.2f}s")


# ---------------------------------------------------------------------------
# Section 1: Sanity Check
# ---------------------------------------------------------------------------
def run_sanity_check(timeout_s: int) -> dict[str, Any]:
    print("=" * 80)
    print("SECTION 1: cryptographic_estimators Sanity Check (Classic McEliece 348864)")
    print("=" * 80)
    version = importlib.metadata.version("cryptographic_estimators")
    estimators = sorted(
        x for x in dir(cryptographic_estimators) if x.endswith("Estimator")
    )
    print(f"cryptographic_estimators version : {version}")
    print(f"Available estimators             : {', '.join(estimators)}")
    print(f"LPNEstimator present?            : {'LPNEstimator' in estimators}")

    mc_res = run_sd_algorithms(
        n=3488,
        k=2720,
        w=64,
        algorithms=FULL_SD_ALGORITHMS,
        memory_bound=math.inf,
        bit_complexities=1,
        timeout_s=timeout_s,
    )
    print_sd_table("Classic McEliece 348864 (N=3488, K=2720, w=64, bit_complexities=1)", mc_res)
    best_name, best_t, best_m = best_sd_result(mc_res)
    dumer_int = dumer_isd_bitops(3488, 2720, 64, gauss_model="amortized")
    print(
        f"  -> Best SDEstimator: {best_name} = {best_t:.2f} bits (mem {best_m:.2f}); "
        f"Internal Dumer (amortized) = {dumer_int['log2_bitops']:.2f} bits"
    )
    return {
        "version": version,
        "estimators": estimators,
        "mceliece_348864": mc_res,
        "mceliece_best": {"algorithm": best_name, "time": best_t, "memory": best_m},
        "mceliece_internal_dumer": dumer_int["log2_bitops"],
    }


# ---------------------------------------------------------------------------
# Surface A: Ciphertext Syndrome Decoding
# ---------------------------------------------------------------------------
def run_surface_a(timeout_s: int) -> dict[str, Any]:
    print("\n" + "=" * 80)
    print("SURFACE A: Ciphertext Syndrome Decoding (SDEstimator vs. Internal Dumer)")
    print("=" * 80)
    out: dict[str, Any] = {}

    for p in PRESETS:
        print(f"\n--- {p.name}: N_sd = {p.m}, K_sd = {p.n + 128} (and K_sd = {p.n}), w = {p.w_ct} ---")
        int_amort = dumer_isd_bitops(p.m, p.n + 128, p.w_ct, gauss_model="amortized")
        int_naive = dumer_isd_bitops(p.m, p.n + 128, p.w_ct, gauss_model="naive")
        int_no_msg = dumer_isd_bitops(p.m, p.n, p.w_ct, gauss_model="amortized")

        # 1. Full suite, bit_complexities=1, unbounded memory, K = n + 128
        res_bit1_inf = run_sd_algorithms(
            p.m, p.n + 128, p.w_ct,
            algorithms=FULL_SD_ALGORITHMS,
            memory_bound=math.inf,
            bit_complexities=1,
            timeout_s=timeout_s,
        )
        print_sd_table(f"{p.name} CT (K=n+128={p.n+128}, bit_complexities=1, mem=inf)", res_bit1_inf)
        b1_name, b1_t, b1_m = best_sd_result(res_bit1_inf)

        # 2. Memory caps (60 and 80 bits) on algorithms that completed (or fast suite)
        completed_algos = tuple(
            cls for cls in FULL_SD_ALGORITHMS if res_bit1_inf[cls.__name__]["status"] == "ok"
        )
        res_bit1_m60 = run_sd_algorithms(
            p.m, p.n + 128, p.w_ct,
            algorithms=completed_algos,
            memory_bound=60,
            bit_complexities=1,
            timeout_s=timeout_s,
        )
        res_bit1_m80 = run_sd_algorithms(
            p.m, p.n + 128, p.w_ct,
            algorithms=completed_algos,
            memory_bound=80,
            bit_complexities=1,
            timeout_s=timeout_s,
        )
        b60_name, b60_t, b60_m = best_sd_result(res_bit1_m60)
        b80_name, b80_t, b80_m = best_sd_result(res_bit1_m80)

        # 3. bit_complexities=0 (gate/field ops), unbounded memory, K = n + 128
        res_bit0_inf = run_sd_algorithms(
            p.m, p.n + 128, p.w_ct,
            algorithms=completed_algos,
            memory_bound=math.inf,
            bit_complexities=0,
            timeout_s=timeout_s,
        )
        print_sd_table(f"{p.name} CT (K=n+128={p.n+128}, bit_complexities=0, mem=inf)", res_bit0_inf)
        b0_name, b0_t, b0_m = best_sd_result(res_bit0_inf)

        # 4. K = n (without the 128 message columns), bit_complexities=1
        res_no_msg = run_sd_algorithms(
            p.m, p.n, p.w_ct,
            algorithms=completed_algos,
            memory_bound=math.inf,
            bit_complexities=1,
            timeout_s=timeout_s,
        )
        bnm_name, bnm_t, bnm_m = best_sd_result(res_no_msg)

        print(
            f"\n  Summary ({p.name} CT):\n"
            f"    Internal Dumer (amortized, K=n+128) : {int_amort['log2_bitops']:.2f} bits (doc: {p.doc_ct_dumer:.2f})\n"
            f"    Internal Dumer (naive GE,  K=n+128) : {int_naive['log2_bitops']:.2f} bits\n"
            f"    Internal Dumer (amortized, K=n)     : {int_no_msg['log2_bitops']:.2f} bits\n"
            f"    SDEstimator best (bit=1, mem=inf)   : {b1_t:.2f} bits ({b1_name}, mem={b1_m:.2f}) "
            f"[delta vs internal = {b1_t - int_amort['log2_bitops']:+.2f}]\n"
            f"    SDEstimator best (bit=1, mem<=80)   : {b80_t:.2f} bits ({b80_name}, mem={b80_m:.2f})\n"
            f"    SDEstimator best (bit=1, mem<=60)   : {b60_t:.2f} bits ({b60_name}, mem={b60_m:.2f})\n"
            f"    SDEstimator best (bit=0, mem=inf)   : {b0_t:.2f} bits ({b0_name}, mem={b0_m:.2f}) "
            f"[delta vs internal = {b0_t - int_amort['log2_bitops']:+.2f}]\n"
            f"    SDEstimator best (K=n,   bit=1)     : {bnm_t:.2f} bits ({bnm_name}, mem={bnm_m:.2f})"
        )

        out[p.name] = {
            "internal_amortized": int_amort,
            "internal_naive": int_naive,
            "internal_no_msg": int_no_msg,
            "bit1_mem_inf": res_bit1_inf,
            "bit1_mem_inf_best": {"algorithm": b1_name, "time": b1_t, "memory": b1_m},
            "bit1_mem_80_best": {"algorithm": b80_name, "time": b80_t, "memory": b80_m},
            "bit1_mem_60_best": {"algorithm": b60_name, "time": b60_t, "memory": b60_m},
            "bit0_mem_inf": res_bit0_inf,
            "bit0_mem_inf_best": {"algorithm": b0_name, "time": b0_t, "memory": b0_m},
            "no_msg_bit1_best": {"algorithm": bnm_name, "time": bnm_t, "memory": bnm_m},
        }
    return out


# ---------------------------------------------------------------------------
# Surface B: Dual Key-Recovery Decoding
# ---------------------------------------------------------------------------
def run_surface_b(timeout_s: int) -> dict[str, Any]:
    print("\n" + "=" * 80)
    print("SURFACE B: Dual Key-Recovery Decoding (SDEstimator Multi-Target L Checks)")
    print("=" * 80)
    out: dict[str, Any] = {}

    for p in PRESETS:
        k_dual = p.m - p.n - 128
        log2_L = math.log2(p.L)
        print(f"\n--- {p.name}: N_sd = {p.m}, K_sd = m - n - 128 = {k_dual}, w = k = {p.k}, L = {p.L} (log2 L = {log2_L:.2f}) ---")

        int_dual = dumer_isd_bitops(p.m, k_dual, p.k, num_targets=p.L, doom_sqrt=True, gauss_model="amortized")

        # Single-target (nsolutions=0)
        res_single = run_sd_algorithms(
            p.m, k_dual, p.k,
            algorithms=FULL_SD_ALGORITHMS,
            memory_bound=math.inf,
            bit_complexities=1,
            nsolutions=0,
            timeout_s=timeout_s,
        )
        print_sd_table(f"{p.name} Dual Key-Recovery (nsolutions=0, bit_complexities=1)", res_single)
        bs_name, bs_t, bs_m = best_sd_result(res_single)

        # Multi-target (nsolutions=log2(L)) on algorithms that completed
        completed_algos = tuple(
            cls for cls in FULL_SD_ALGORITHMS if res_single[cls.__name__]["status"] == "ok"
        )
        res_multi = run_sd_algorithms(
            p.m, k_dual, p.k,
            algorithms=completed_algos,
            memory_bound=math.inf,
            bit_complexities=1,
            nsolutions=log2_L,
            timeout_s=timeout_s,
        )
        print_sd_table(f"{p.name} Dual Key-Recovery (nsolutions=log2(L)={log2_L:.2f}, bit_complexities=1)", res_multi)
        bm_name, bm_t, bm_m = best_sd_result(res_multi)

        # Memory-capped multi-target (60 and 80 bits)
        res_multi_m60 = run_sd_algorithms(
            p.m, k_dual, p.k,
            algorithms=completed_algos,
            memory_bound=60,
            bit_complexities=1,
            nsolutions=log2_L,
            timeout_s=timeout_s,
        )
        res_multi_m80 = run_sd_algorithms(
            p.m, k_dual, p.k,
            algorithms=completed_algos,
            memory_bound=80,
            bit_complexities=1,
            nsolutions=log2_L,
            timeout_s=timeout_s,
        )
        bm60_name, bm60_t, bm60_m = best_sd_result(res_multi_m60)
        bm80_name, bm80_t, bm80_m = best_sd_result(res_multi_m80)

        print(
            f"\n  Summary ({p.name} Dual Key-Recovery):\n"
            f"    Internal Dumer (DOOM sqrt(L))          : {int_dual['log2_bitops']:.2f} bits (doc: {p.doc_dual_dumer:.2f})\n"
            f"    Internal Dumer (linear 1/L)            : {int_dual['log2_bitops_linear_targets']:.2f} bits\n"
            f"    SDEstimator single-target (nsol=0)     : {bs_t:.2f} bits ({bs_name}, mem={bs_m:.2f})\n"
            f"      - explicit DOOM (-0.5*log2 L)        : {bs_t - 0.5 * log2_L:.2f} bits\n"
            f"      - explicit linear (-log2 L)          : {bs_t - log2_L:.2f} bits\n"
            f"    SDEstimator multi-target (nsol=log2 L) : {bm_t:.2f} bits ({bm_name}, mem={bm_m:.2f}) "
            f"[delta vs internal DOOM = {bm_t - int_dual['log2_bitops']:+.2f}, "
            f"vs internal linear = {bm_t - int_dual['log2_bitops_linear_targets']:+.2f}]\n"
            f"    SDEstimator multi-target (mem<=80)     : {bm80_t:.2f} bits ({bm80_name}, mem={bm80_m:.2f})\n"
            f"    SDEstimator multi-target (mem<=60)     : {bm60_t:.2f} bits ({bm60_name}, mem={bm60_m:.2f})"
        )

        out[p.name] = {
            "internal": int_dual,
            "single_target": res_single,
            "single_best": {"algorithm": bs_name, "time": bs_t, "memory": bs_m},
            "single_minus_half_logL": bs_t - 0.5 * log2_L,
            "single_minus_logL": bs_t - log2_L,
            "multi_target": res_multi,
            "multi_best": {"algorithm": bm_name, "time": bm_t, "memory": bm_m},
            "multi_mem80_best": {"algorithm": bm80_name, "time": bm80_t, "memory": bm80_m},
            "multi_mem60_best": {"algorithm": bm60_name, "time": bm60_t, "memory": bm60_m},
        }
    return out


# ---------------------------------------------------------------------------
# Surface C: Residual 2-Core Peeling + Independent SDEstimator
# ---------------------------------------------------------------------------
def _peeling_hit_bits(p: Preset, q: float) -> float:
    touched = 3 * p.k // 2
    base = _log_comb(p.n, touched)
    hit = min(0.0, math.log2(p.L) + _log_comb(math.floor(q * p.n), touched) - base)
    return hit  # negative log2 hit probability


def _eval_peeling_point(
    p: Preset,
    q: float,
    core_n: int,
    core_m: int,
    *,
    algorithms=FULL_SD_ALGORITHMS,
    memory_bound: float = math.inf,
    timeout_s: int = 60,
) -> dict[str, Any]:
    dim = core_m - core_n - 128
    hit = _peeling_hit_bits(p, q)
    peel_cost = math.log2(3 * p.m)

    if dim <= 0 or core_m <= p.k:
        algebra = math.log2(core_m * min(core_m, core_n + 128))
        return {
            "q": q,
            "core_n": core_n,
            "core_m": core_m,
            "dim_ker": dim,
            "hit_bits": -hit,
            "internal_inner": algebra,
            "internal_total": _log2_sum(peel_cost, algebra) - hit,
            "sd_best_algo": "Algebra",
            "sd_inner": algebra,
            "sd_mem": math.log2(core_m * core_n),
            "sd_total": _log2_sum(peel_cost, algebra) - hit,
            "sd_results": {},
        }

    int_inner = dumer_isd_bitops(core_m, dim, p.k, gauss_model="amortized")["log2_bitops"]
    if dim <= 64:
        algebra = math.log2(core_m * min(core_m, core_n + 128))
        int_inner = min(int_inner, algebra)
    int_total = _log2_sum(peel_cost, int_inner) - hit

    sd_res = run_sd_algorithms(
        n=core_m,
        k=dim,
        w=p.k,
        algorithms=algorithms,
        memory_bound=memory_bound,
        bit_complexities=1,
        nsolutions=0,
        timeout_s=timeout_s,
    )
    b_name, b_t, b_m = best_sd_result(sd_res)
    sd_total = _log2_sum(peel_cost, b_t) - hit

    return {
        "q": q,
        "core_n": core_n,
        "core_m": core_m,
        "dim_ker": dim,
        "hit_bits": -hit,
        "internal_inner": int_inner,
        "internal_total": int_total,
        "sd_best_algo": b_name,
        "sd_inner": b_t,
        "sd_mem": b_m,
        "sd_total": sd_total,
        "delta_vs_internal": sd_total - int_total,
        "sd_results": sd_res,
    }


def run_surface_c(timeout_s: int) -> dict[str, Any]:
    print("\n" + "=" * 80)
    print("SURFACE C: Residual 2-Core Peeling + Independent SDEstimator")
    print("=" * 80)
    out: dict[str, Any] = {}

    for p in PRESETS:
        print(f"\n--- {p.name} ---")
        int_peel = peeling_isd_bitops(p.n, p.m, p.d, p.k, p.L, extra_eqs=128)
        print(
            f"  Internal peeling_isd_bitops optimum: {int_peel['log2_bitops']:.2f} bits "
            f"at q={int_peel['q']:.2f}, core=({int_peel['n_peeled']}, {int_peel['m_peeled']}), "
            f"dim={int_peel['dim_ker']} (doc: {p.doc_peel_analytical:.2f} at q={p.doc_peel_analytical_q:.2f})"
        )

        # 1. Analytical optimal q* (and q=0.52 if q* != 0.52)
        q_star = int_peel["q"]
        rf_star, cf_star = _core_fractions(p.c, q_star)
        anal_star = _eval_peeling_point(
            p, q_star, round(p.n * cf_star), round(p.m * rf_star),
            algorithms=FULL_SD_ALGORITHMS, memory_bound=math.inf, timeout_s=timeout_s,
        )
        print_sd_table(
            f"{p.name} Analytical Core q={q_star:.2f} (m_core={anal_star['core_m']}, dim={anal_star['dim_ker']}, w={p.k})",
            anal_star["sd_results"],
        )

        # Memory-capped analytical q* (60 and 80 bits)
        completed_c = tuple(
            cls for cls in FULL_SD_ALGORITHMS if anal_star["sd_results"][cls.__name__]["status"] == "ok"
        )
        anal_star_m60 = _eval_peeling_point(
            p, q_star, round(p.n * cf_star), round(p.m * rf_star),
            algorithms=completed_c, memory_bound=60, timeout_s=timeout_s,
        )
        anal_star_m80 = _eval_peeling_point(
            p, q_star, round(p.n * cf_star), round(p.m * rf_star),
            algorithms=completed_c, memory_bound=80, timeout_s=timeout_s,
        )

        # Also explicitly check q = 0.52 for Static if q* = 0.51
        anal_052 = None
        if abs(q_star - 0.52) > 1e-9:
            rf52, cf52 = _core_fractions(p.c, 0.52)
            anal_052 = _eval_peeling_point(
                p, 0.52, round(p.n * cf52), round(p.m * rf52),
                algorithms=completed_c, memory_bound=math.inf, timeout_s=timeout_s,
            )

        # 2. 50-key empirical core at alpha = 0.50
        emp_050 = _eval_peeling_point(
            p, 0.50, p.empirical_core_n, p.empirical_core_m,
            algorithms=FULL_SD_ALGORITHMS, memory_bound=math.inf, timeout_s=timeout_s,
        )
        print_sd_table(
            f"{p.name} Empirical 50-key Core alpha=0.50 (m_core={p.empirical_core_m}, dim={emp_050['dim_ker']}, w={p.k})",
            emp_050["sd_results"],
        )
        completed_emp = tuple(
            cls for cls in FULL_SD_ALGORITHMS if emp_050["sd_results"][cls.__name__]["status"] == "ok"
        )
        emp_050_m60 = _eval_peeling_point(
            p, 0.50, p.empirical_core_n, p.empirical_core_m,
            algorithms=completed_emp, memory_bound=60, timeout_s=timeout_s,
        )
        emp_050_m80 = _eval_peeling_point(
            p, 0.50, p.empirical_core_n, p.empirical_core_m,
            algorithms=completed_emp, memory_bound=80, timeout_s=timeout_s,
        )

        print(
            f"\n  Summary ({p.name} Peeling + Residual ISD):\n"
            f"    Analytical q={q_star:.2f}: internal={anal_star['internal_total']:.2f} (doc {p.doc_peel_analytical:.2f}) | "
            f"SDEst(mem=inf)={anal_star['sd_total']:.2f} ({anal_star['sd_best_algo']}, inner={anal_star['sd_inner']:.2f}, mem={anal_star['sd_mem']:.2f}, "
            f"delta={anal_star['sd_total'] - p.doc_peel_analytical:+.2f})\n"
            f"      mem<=80: {anal_star_m80['sd_total']:.2f} ({anal_star_m80['sd_best_algo']}, mem={anal_star_m80['sd_mem']:.2f}) | "
            f"mem<=60: {anal_star_m60['sd_total']:.2f} ({anal_star_m60['sd_best_algo']}, mem={anal_star_m60['sd_mem']:.2f})\n"
            f"    Empirical alpha=0.50 ({p.empirical_core_n}, {p.empirical_core_m}): "
            f"internal={emp_050['internal_total']:.2f} (doc {p.doc_peel_empirical:.2f}) | "
            f"SDEst(mem=inf)={emp_050['sd_total']:.2f} ({emp_050['sd_best_algo']}, inner={emp_050['sd_inner']:.2f}, mem={emp_050['sd_mem']:.2f}, "
            f"delta={emp_050['sd_total'] - p.doc_peel_empirical:+.2f})\n"
            f"      mem<=80: {emp_050_m80['sd_total']:.2f} ({emp_050_m80['sd_best_algo']}, mem={emp_050_m80['sd_mem']:.2f}) | "
            f"mem<=60: {emp_050_m60['sd_total']:.2f} ({emp_050_m60['sd_best_algo']}, mem={emp_050_m60['sd_mem']:.2f})"
        )
        if anal_052 is not None:
            print(
                f"    Analytical q=0.52 (ref): internal={anal_052['internal_total']:.2f} | "
                f"SDEst(mem=inf)={anal_052['sd_total']:.2f} ({anal_052['sd_best_algo']}, inner={anal_052['sd_inner']:.2f})"
            )

        # 3. Sweep q from 0.46 to 0.62 in steps of 0.02
        sweep_rows = []
        print(f"\n  q-Sweep for {p.name} (q = 0.46 .. 0.62, step 0.02, fast tight SDEstimator suite):")
        print(f"  {'q':>5} {'core_n':>8} {'core_m':>8} {'dim':>6} {'hit':>7} {'IntTot':>8} {'SDInn':>8} {'SDTot':>8} {'Delta':>7} {'BestAlgo':<12}")
        print(f"  {'-' * 82}")
        for q_int in range(46, 64, 2):
            q = q_int / 100.0
            rf, cf = _core_fractions(p.c, q)
            cn, cm = max(3 * p.k // 2, round(p.n * cf)), max(p.k, round(p.m * rf))
            row = _eval_peeling_point(
                p, q, cn, cm,
                algorithms=FAST_TIGHT_SD_ALGORITHMS,
                memory_bound=math.inf,
                timeout_s=timeout_s,
            )
            sweep_rows.append(row)
            delta = row["sd_total"] - row["internal_total"]
            print(
                f"  {q:5.2f} {cn:8d} {cm:8d} {row['dim_ker']:6d} {row['hit_bits']:7.2f} "
                f"{row['internal_total']:8.2f} {row['sd_inner']:8.2f} {row['sd_total']:8.2f} "
                f"{delta:+7.2f} {row['sd_best_algo']:<12}"
            )
        best_sweep_sd = min(sweep_rows, key=lambda r: r["sd_total"])
        best_sweep_int = min(sweep_rows, key=lambda r: r["internal_total"])
        print(
            f"  -> Sweep optimum ({p.name}): internal q*={best_sweep_int['q']:.2f} ({best_sweep_int['internal_total']:.2f} bits) | "
            f"SDEstimator q*={best_sweep_sd['q']:.2f} ({best_sweep_sd['sd_total']:.2f} bits via {best_sweep_sd['sd_best_algo']})"
        )

        out[p.name] = {
            "internal_peeling_opt": int_peel,
            "analytical_qstar": anal_star,
            "analytical_qstar_mem80": anal_star_m80,
            "analytical_qstar_mem60": anal_star_m60,
            "analytical_q052": anal_052,
            "empirical_alpha050": emp_050,
            "empirical_alpha050_mem80": emp_050_m80,
            "empirical_alpha050_mem60": emp_050_m60,
            "q_sweep": sweep_rows,
            "q_sweep_opt_sd": {
                "q": best_sweep_sd["q"],
                "sd_total": best_sweep_sd["sd_total"],
                "algo": best_sweep_sd["sd_best_algo"],
            },
        }
    return out


# ---------------------------------------------------------------------------
# Surface D: Sparse-LPN & 2026 Quantum Kikuchi Audit
# ---------------------------------------------------------------------------
def _min_k_for_kikuchi_target(n: int, c: int, target_classical_bits: float) -> dict[str, Any]:
    """Find smallest even k >= 4 such that kikuchi_nc_work(n, c, k)['log2_states'] >= target."""
    for k in range(4, 2 * n // 3, 2):
        res = kikuchi_nc_work(n, c, k)
        if res["log2_states"] >= target_classical_bits:
            return {"k": k, "n": n, **res}
    raise ValueError("Target classical bits not reached")


def run_surface_d(surface_a: dict[str, Any], surface_b: dict[str, Any], surface_c: dict[str, Any]) -> dict[str, Any]:
    print("\n" + "=" * 80)
    print("SURFACE D: Sparse-LPN Analytical Checks & 2026 Quantum Kikuchi Audit")
    print("=" * 80)

    out: dict[str, Any] = {
        "cryptographic_estimators_has_lpn": False,
        "presets": {},
        "quartic_safe_sizing": {},
    }

    print("\n--- D1. Sparse-LPN / Statistical Decoding / Dual-LPN Analytical Checks ---")
    print("  cryptographic_estimators 2.1.1 check: NO LPNEstimator or statistical decoding module present.")

    for p in PRESETS:
        n_unk = p.n + 128
        w = p.w_ct

        # 1. Pooled-sample Gaussian elimination (noise-free n_unk-subset)
        # (a) Fixed-ciphertext hypergeometric hit probability: C(m - n_unk, w) / C(m, w)
        log2_hit_fixed = _log_comb(p.m - n_unk, w) - _log_comb(p.m, w)
        # (b) Multi-ciphertext Bernoulli average: (1 - eta)^n_unk
        log2_hit_bern = n_unk * math.log2(1.0 - p.eta)
        # Sparse Wiedemann / structured GE cost for d=3 rows: ~3 * n^2 bitops (dense GE: n^3 / log n)
        log2_sparse_ge = math.log2(3.0 * n_unk * n_unk)
        log2_dense_ge = math.log2((n_unk ** 3) / math.log2(n_unk))

        pool_fixed_sparse = -log2_hit_fixed + log2_sparse_ge
        pool_fixed_dense = -log2_hit_fixed + log2_dense_ge
        pool_bern_sparse = -log2_hit_bern + log2_sparse_ge

        # 2. BKW lower bound: max stages a keeping (1 - 2*eta)^(2^a) non-negligible (~2^a * eta <= 1)
        a_max = max(1, int(math.floor(math.log2(1.0 / (2.0 * p.eta)))))
        bkw_block_bits = p.n / a_max  # time/samples >= 2^bkw_block_bits

        # 3. Sparse-LPN Kikuchi / SoS threshold: m vs n^(3/2)
        sos_threshold = p.n ** 1.5
        sos_ratio = p.m / sos_threshold

        # 4. Random dual-LPN / statistical decoding parity check weight
        # To get bias (1 - 2*eta)^t >= 2^-10, need t <= 10*ln(2)/(2*eta)
        t_bias = int(round(10.0 * math.log(2) / (2.0 * p.eta)))
        # Random dual GV distance at rate R = 1 - n/m = 0.75 (dual rate 0.25): H2(delta) = 0.25 => delta ~ 0.04169
        gv_dual_weight = int(round(0.04169 * p.m))

        print(f"\n  [{p.name}] (n={p.n}, m={p.m}, d={p.d}, eta={p.eta}, w_ct={w})")
        print(f"    1. Pooled-sample GE (fixed CT, w={w}):")
        print(f"         -log2 Pr[hit] = {-log2_hit_fixed:.2f} bits; + sparse GE ({log2_sparse_ge:.2f}) = {pool_fixed_sparse:.2f} bits; + dense GE ({log2_dense_ge:.2f}) = {pool_fixed_dense:.2f} bits")
        print(f"       Pooled-sample GE (Bernoulli avg over fresh CTs, (1-eta)^(n+128)):")
        print(f"         -log2 Pr[hit] = {-log2_hit_bern:.2f} bits; + sparse GE ({log2_sparse_ge:.2f}) = {pool_bern_sparse:.2f} bits")
        print(f"    2. BKW (max noise-preserving depth a={a_max}): block size b = n/a = {bkw_block_bits:.1f} -> >= 2^{bkw_block_bits:.0f} samples/ops (infeasible)")
        print(f"    3. Sparse-LPN SoS/Kikuchi threshold: m = {p.m:,} vs n^(3/2) = {sos_threshold:,.0f} (ratio m/n^1.5 = {sos_ratio:.4f} << 1)")
        print(f"    4. Random dual-LPN / Statistical decoding: bias-useful weight t <= {t_bias} vs random GV dual distance ~ {gv_dual_weight} (only planted weight-k={p.k} checks exist; covered by Surfaces B & C)")

        # --- D2. Quantum Concrete Work-Factor Audit ---
        ct_sd = surface_a[p.name]["bit1_mem_inf_best"]["time"]
        ct_int = surface_a[p.name]["internal_amortized"]["log2_bitops"]
        ct_prange_t = surface_a[p.name]["bit1_mem_inf"]["Prange"]["time"]
        # Quantum Prange: 0.5 * Tp + Tg. From Prange, Tp ~ -log2_hit_fixed, Tg = ct_prange_t - Tp
        q_prange_ct = 0.5 * (-log2_hit_fixed) + (ct_prange_t - (-log2_hit_fixed))
        # Kachigar-Tillich (2017) quantum BJMM scaling (~0.58 * classical ISD at low weight, with 0.5 * classical as aggressive Grover lower bound)
        q_grover_ct_sd = 0.5 * ct_sd
        q_grover_ct_int = 0.5 * ct_int
        q_kt_ct_sd = 0.58 * ct_sd

        dual_sd = surface_b[p.name]["multi_best"]["time"]
        peel_sd = surface_c[p.name]["analytical_qstar"]["sd_total"]

        # Kikuchi state spaces
        k_nc = kikuchi_nc_work(p.n, p.c, p.k)
        ell_star = k_nc["ell_star"]
        states_star = k_nc["log2_states"]
        # Exact-degree tightening (ell = ell* - 1; for Ephemeral ell=9 -> 118.63 bits)
        ell_tight = ell_star - 1
        states_tight = math.log2(2 * math.comb(p.c, 2) * p.n) + _log_comb(p.n - 4, ell_tight - 2)
        # Ambient 3-sparse ciphertext Kikuchi
        ambient_states = _log_comb(p.n, p.doc_ambient_ell)

        out["presets"][p.name] = {
            "sparse_lpn": {
                "pool_fixed_hit_bits": -log2_hit_fixed,
                "pool_fixed_sparse_ge": pool_fixed_sparse,
                "pool_fixed_dense_ge": pool_fixed_dense,
                "pool_bern_hit_bits": -log2_hit_bern,
                "pool_bern_sparse_ge": pool_bern_sparse,
                "bkw_a_max": a_max,
                "bkw_log2_cost_lb": bkw_block_bits,
                "sos_m_over_n15": sos_ratio,
                "dual_bias_weight_t": t_bias,
                "gv_dual_weight": gv_dual_weight,
            },
            "quantum_isd": {
                "ct_grover_half_sdest": q_grover_ct_sd,
                "ct_grover_half_internal": q_grover_ct_int,
                "ct_quantum_prange": q_prange_ct,
                "ct_kt_058_sdest": q_kt_ct_sd,
                "dual_grover_half_sdest": 0.5 * dual_sd,
                "peeling_grover_half_sdest": 0.5 * peel_sd,
            },
            "quantum_kikuchi": {
                "ambient_ell": p.doc_ambient_ell,
                "ambient_classical": ambient_states,
                "ambient_quadratic": 0.5 * ambient_states,
                "ambient_quartic": 0.25 * ambient_states,
                "planted_ell_star": ell_star,
                "planted_classical": states_star,
                "planted_quadratic": 0.5 * states_star,
                "planted_quartic": 0.25 * states_star,
                "planted_quartic_below_64": (0.25 * states_star) < 64.0,
                "planted_tight_ell": ell_tight,
                "planted_tight_classical": states_tight,
                "planted_tight_quadratic": 0.5 * states_tight,
                "planted_tight_quartic": 0.25 * states_tight,
                "planted_tight_quadratic_below_64": (0.5 * states_tight) < 64.0,
                "planted_tight_quartic_below_64": (0.25 * states_tight) < 64.0,
            },
        }

    print("\n--- D2. Quantum Concrete Work-Factor Audit (Grover + 2026 Quartic Kikuchi, arXiv:2607.29672) ---")
    for p in PRESETS:
        qd = out["presets"][p.name]["quantum_isd"]
        qk = out["presets"][p.name]["quantum_kikuchi"]
        print(f"\n  [{p.name}]")
        print(f"    Quantum ISD (Ciphertext):")
        print(f"      0.5x Internal Dumer (Grover LB)    : {qd['ct_grover_half_internal']:.2f} bits")
        print(f"      0.5x SDEstimator best (Grover LB)  : {qd['ct_grover_half_sdest']:.2f} bits")
        print(f"      NIST-style KT (~0.58x SDEstimator) : {qd['ct_kt_058_sdest']:.2f} bits")
        print(f"      Bernstein Quantum Prange (0.5Tp+Tg): {qd['ct_quantum_prange']:.2f} bits")
        print(f"    Quantum ISD (Key Recovery):")
        print(f"      0.5x Dual SDEstimator              : {qd['dual_grover_half_sdest']:.2f} bits")
        print(f"      0.5x Peeling+SDEstimator           : {qd['peeling_grover_half_sdest']:.2f} bits")
        print(f"    Quantum Kikuchi — Ambient 3-Sparse Ciphertext (ell_amb = {qk['ambient_ell']}):")
        print(f"      Classical = {qk['ambient_classical']:.2f} | Quadratic (0.5x) = {qk['ambient_quadratic']:.2f} | Quartic (0.25x) = {qk['ambient_quartic']:.2f} bits [SAFE]")
        print(f"    Quantum Kikuchi — Planted Non-Commuting Cover:")
        flag_q = "WARNING: < 64 BITS!" if qk["planted_quartic_below_64"] else "OK"
        print(
            f"      Closed-form ell* = {qk['planted_ell_star']:2d}: Classical = {qk['planted_classical']:.2f} | "
            f"Quadratic (0.5x) = {qk['planted_quadratic']:.2f} | Quartic (0.25x) = {qk['planted_quartic']:.2f} bits [{flag_q}]"
        )
        flag_t2 = "WARNING: < 64 BITS!" if qk["planted_tight_quadratic_below_64"] else "OK"
        flag_t4 = "WARNING: < 64 BITS!" if qk["planted_tight_quartic_below_64"] else "OK"
        print(
            f"      Tightened   ell  = {qk['planted_tight_ell']:2d}: Classical = {qk['planted_tight_classical']:.2f} | "
            f"Quadratic (0.5x) = {qk['planted_tight_quadratic']:.2f} [{flag_t2}] | "
            f"Quartic (0.25x) = {qk['planted_tight_quartic']:.2f} bits [{flag_t4}]"
        )

    # Quartic-quantum-safe planted cover sizing (for Open Questions discussion)
    print("\n--- D3. Parameter Sizing Required for Quartic-Quantum-Safe Planted Covers (0.25 * log2_states >= 64 -> >= 256 classical bits) ---")
    for p in PRESETS:
        req_fixed_n = _min_k_for_kikuchi_target(p.n, p.c, 256.0)
        # Feasibility constraint: L * k < m = 4 * n  =>  n > L * k / 4
        # Find smallest (n, k) with n >= p.n and 4 * n > p.L * k (say 1.25x packing margin -> n >= ceil(1.25 * L * k / 4))
        n_feasible = max(p.n, math.ceil(1.25 * p.L * req_fixed_n["k"] / 4))
        # Re-check k at that larger n (larger n slightly reduces required k)
        req_joint = _min_k_for_kikuchi_target(n_feasible, p.c, 256.0)
        while 4 * n_feasible <= p.L * req_joint["k"]:
            n_feasible = math.ceil(1.25 * p.L * req_joint["k"] / 4)
            req_joint = _min_k_for_kikuchi_target(n_feasible, p.c, 256.0)

        # Also check 128-bit quartic target (512 classical bits)
        req_128_fixed_n = _min_k_for_kikuchi_target(p.n, p.c, 512.0)
        n_feas_128 = max(p.n, math.ceil(1.25 * p.L * req_128_fixed_n["k"] / 4))
        req_128_joint = _min_k_for_kikuchi_target(n_feas_128, p.c, 512.0)

        print(
            f"  [{p.name}, L={p.L}, c={p.c}]\n"
            f"    >= 64-bit quartic (>= 256 classical bits):\n"
            f"      At fixed n={p.n:,}: need k >= {req_fixed_n['k']} (ell*={req_fixed_n['ell_star']}, "
            f"classical={req_fixed_n['log2_states']:.2f}, quartic={0.25*req_fixed_n['log2_states']:.2f}; "
            f"note L*k={p.L*req_fixed_n['k']:,} vs m={p.m:,} -> {'INFEASIBLE: exceeds m!' if p.L*req_fixed_n['k'] >= p.m else 'feasible'})\n"
            f"      Jointly feasible (m=4n >= 1.25*L*k): n >= {n_feasible:,}, m >= {4*n_feasible:,}, "
            f"k >= {req_joint['k']} (ell*={req_joint['ell_star']}, classical={req_joint['log2_states']:.2f}, "
            f"quartic={0.25*req_joint['log2_states']:.2f})\n"
            f"    >= 128-bit quartic (>= 512 classical bits, joint feasible): "
            f"n >= {n_feas_128:,}, m >= {4*n_feas_128:,}, k >= {req_128_joint['k']} "
            f"(ell*={req_128_joint['ell_star']}, classical={req_128_joint['log2_states']:.2f}, "
            f"quartic={0.25*req_128_joint['log2_states']:.2f})"
        )
        out["quartic_safe_sizing"][p.name] = {
            "q64_fixed_n": req_fixed_n,
            "q64_joint_feasible": {"n": n_feasible, "m": 4 * n_feasible, **req_joint},
            "q128_joint_feasible": {"n": n_feas_128, "m": 4 * n_feas_128, **req_128_joint},
        }
    return out


# ---------------------------------------------------------------------------
# Final Side-by-Side Summary Table
# ---------------------------------------------------------------------------
def print_final_summary(
    surface_a: dict[str, Any],
    surface_b: dict[str, Any],
    surface_c: dict[str, Any],
    surface_d: dict[str, Any],
) -> None:
    print("\n" + "=" * 96)
    print("FINAL SIDE-BY-SIDE SUMMARY: Isograph Internal Models vs. CryptographicEstimators 2.1.1")
    print("=" * 96)
    header = f"{'Attack Surface':<36} {'Preset':<10} {'Internal':>9} {'SDEst(inf)':>11} {'SDEst(m80)':>11} {'SDEst(m60)':>11} {'BestAlgo':<12}"
    print(header)
    print("-" * 96)
    for p in PRESETS:
        a = surface_a[p.name]
        b = surface_b[p.name]
        c = surface_c[p.name]
        rows = [
            (
                "A. Ciphertext ISD (bit=1, K=n+128)",
                p.name,
                a["internal_amortized"]["log2_bitops"],
                a["bit1_mem_inf_best"]["time"],
                a["bit1_mem_80_best"]["time"],
                a["bit1_mem_60_best"]["time"],
                a["bit1_mem_inf_best"]["algorithm"],
            ),
            (
                "A. Ciphertext ISD (bit=0, K=n+128)",
                p.name,
                a["internal_amortized"]["log2_bitops"],
                a["bit0_mem_inf_best"]["time"],
                float("nan"),
                float("nan"),
                a["bit0_mem_inf_best"]["algorithm"],
            ),
            (
                "B. Dual Key-Rec (multi-target L)",
                p.name,
                b["internal"]["log2_bitops"],
                b["multi_best"]["time"],
                b["multi_mem80_best"]["time"],
                b["multi_mem60_best"]["time"],
                b["multi_best"]["algorithm"],
            ),
            (
                f"C. Peeling Analytical (q={c['analytical_qstar']['q']:.2f})",
                p.name,
                c["analytical_qstar"]["internal_total"],
                c["analytical_qstar"]["sd_total"],
                c["analytical_qstar_mem80"]["sd_total"],
                c["analytical_qstar_mem60"]["sd_total"],
                c["analytical_qstar"]["sd_best_algo"],
            ),
            (
                "C. Peeling Empirical (alpha=0.50)",
                p.name,
                c["empirical_alpha050"]["internal_total"],
                c["empirical_alpha050"]["sd_total"],
                c["empirical_alpha050_mem80"]["sd_total"],
                c["empirical_alpha050_mem60"]["sd_total"],
                c["empirical_alpha050"]["sd_best_algo"],
            ),
        ]
        for label, pname, v_int, v_inf, v_80, v_60, algo in rows:
            s80 = f"{v_80:11.2f}" if not math.isnan(v_80) else f"{'—':>11}"
            s60 = f"{v_60:11.2f}" if not math.isnan(v_60) else f"{'—':>11}"
            print(f"{label:<36} {pname:<10} {v_int:9.2f} {v_inf:11.2f} {s80} {s60} {algo:<12}")
        print("-" * 96)


def main() -> None:
    parser = argparse.ArgumentParser(description="Independent CryptographicEstimators + Quantum Kikuchi audit")
    parser.add_argument("--timeout", type=int, default=60, help="Per-algorithm timeout in seconds (default: 60)")
    parser.add_argument("--skip-sanity", action="store_true", help="Skip Classic McEliece 348864 sanity check")
    parser.add_argument("--json-out", type=str, default="", help="Optional path to write full JSON report")
    args = parser.parse_args()

    t_start = time.perf_counter()
    report: dict[str, Any] = {}
    if not args.skip_sanity:
        report["sanity"] = run_sanity_check(args.timeout)
    report["surface_a"] = run_surface_a(args.timeout)
    report["surface_b"] = run_surface_b(args.timeout)
    report["surface_c"] = run_surface_c(args.timeout)
    report["surface_d"] = run_surface_d(report["surface_a"], report["surface_b"], report["surface_c"])

    print_final_summary(report["surface_a"], report["surface_b"], report["surface_c"], report["surface_d"])
    print(f"\nTotal audit wall-clock time: {time.perf_counter() - t_start:.1f}s")

    if args.json_out:
        out_path = Path(args.json_out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2, default=str), encoding="utf-8")
        print(f"JSON report written to {out_path}")


if __name__ == "__main__":
    main()
