"""Phase 1 Revision Audit for Isograph.

Sections:
  1. Ephemeral k-bump sizing sweep (k in {96, 98, 100}, RS(40,22), DFR < 2^-40)
  2. Quantitative offline failure-boosting (FFP-NK) analysis across all presets
  3. Clean paired (H, T_sparse) vs. (H, T_dense) XOR-SAT ablation (d_msg=12, L=8, 2L=16 > 12)
  4. Full-graph Hashimoto spectrum, 4-cycle / background-stub assortativity,
     combinadic-rank KS diagnosis + column-permutation test, and M = V R_1 kernel check.

Run inside WSL Ubuntu (where cryptographic_estimators 2.1.1 and pycryptosat 5.18.1 live):
    /home/rfish/iso-audit-venv/bin/python -u /mnt/c/code/isograph/experiments/revision_audit.py
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import math
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import types
from typing import Any

import numpy as np
from scipy import stats
from scipy.sparse import bmat, csr_matrix, diags, eye as speye
from scipy.sparse.linalg import svds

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

from src.codecs.rm_rs import RMRSCodec, _RM_CODEBOOK  # noqa: E402
from src.diagnostics.metrics import compute_auroc  # noqa: E402
from src.graphs import minimum_background_rows  # noqa: E402
from src.pke import (  # noqa: E402
    HARDENED_NOISE_RATE,
    STATIC256_NOISE_RATE,
    STATIC_NOISE_RATE,
    expand_R1_sparse,
    keygen_gf2,
    solve_underdetermined_gf2,
)
from src.sizing.dumer import _log2_sum, _log_comb, dumer_isd_bitops  # noqa: E402
from src.sizing.packing import projected_ber  # noqa: E402
from src.sizing.peeling import _core_fractions, kikuchi_nc_work, peeling_isd_bitops  # noqa: E402
from src.wire import _ef_graph_len, _lex_ranks, deserialize_public_key  # noqa: E402


# ---------------------------------------------------------------------------
# Optional WSL-only dependencies (loaded lazily so --sections works everywhere)
# ---------------------------------------------------------------------------
def _import_sd_estimator():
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
    fast = (
        Prange,
        Dumer,
        Stern,
        BallCollision,
        BJMMd2,
        BJMMpdw,
        MayOzerovD2,
    )
    return SDProblem, full, fast


class _AlgoTimeout(Exception):
    pass


def _alarm_handler(signum: int, frame: Any) -> None:
    raise _AlgoTimeout("algorithm optimizer exceeded timeout")


def _eval_one_sd_algo(args: tuple[str, int, int, int, int, float | None, int]) -> tuple[str, dict[str, Any]]:
    algo_name, n, k, w, bit_complexities, nsolutions, timeout_s = args
    SDProblem, full_algos, _ = _import_sd_estimator()
    cls = next(c for c in full_algos if c.__name__ == algo_name)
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


def run_sd_algorithms(
    n: int,
    k: int,
    w: int,
    *,
    fast_only: bool = False,
    algo_names: tuple[str, ...] | None = None,
    bit_complexities: int = 1,
    nsolutions: float | None = None,
    timeout_s: int = 45,
    pool: ProcessPoolExecutor | None = None,
) -> tuple[str, float, float, dict[str, dict[str, Any]]]:
    _, full_algos, fast_algos = _import_sd_estimator()
    if algo_names is not None:
        names = algo_names
    else:
        names = tuple(c.__name__ for c in (fast_algos if fast_only else full_algos))

    tasks = [(nm, n, k, w, bit_complexities, nsolutions, timeout_s) for nm in names]
    if pool is not None and len(tasks) > 1:
        pairs = list(pool.map(_eval_one_sd_algo, tasks))
    else:
        pairs = [_eval_one_sd_algo(t) for t in tasks]

    results: dict[str, dict[str, Any]] = dict(pairs)
    best_name = "NONE"
    best_t = math.inf
    best_m = math.inf
    for name, info in results.items():
        if info["status"] == "ok" and info["time"] < best_t:
            best_name, best_t, best_m = name, info["time"], info["memory"]
    return best_name, best_t, best_m, results


# ===========================================================================
# SECTION 1: Ephemeral Sizing Sweep (k in {96, 98, 100}, RS(40,22), DFR < 2^-40)
# ===========================================================================
def round_down_sigfigs(x: float, sig: int = 7) -> float:
    if x <= 0.0:
        return 0.0
    exp = math.floor(math.log10(x))
    scale = 10.0 ** (sig - 1 - exp)
    return math.floor(x * scale) / scale


def exact_max_eta(codec: RMRSCodec, k: int, dfr_bits: int = 40) -> tuple[float, float, float, float]:
    target = 2.0 ** (-dfr_bits)
    lo, hi = 0.0, 0.5
    while math.nextafter(lo, hi) < hi:
        mid = (lo + hi) / 2.0
        if codec.failure_probability(projected_ber(k, mid)) < target:
            lo = mid
        else:
            hi = mid
    eta_max = lo
    dfr_max = codec.failure_probability(projected_ber(k, eta_max))
    eta_7sf = round_down_sigfigs(eta_max, 7)
    dfr_7sf = codec.failure_probability(projected_ber(k, eta_7sf))
    assert dfr_7sf < target, f"Rounded eta {eta_7sf} failed DFR target"
    return eta_max, dfr_max, eta_7sf, dfr_7sf


def nc_kikuchi_metrics(n: int, c: int, k: int) -> dict[str, Any]:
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
        "log2_nc_quantum": float(nc["log2_states"]) / 2.0,
        "log2_tight": float(log2_tight),
        "log2_tight_quantum": float(log2_tight) / 2.0,
    }


def min_even_n_for_tight_128(c: int, k: int) -> int:
    lo, hi = 2_000, 200_000
    while nc_kikuchi_metrics(hi, c, k)["log2_tight"] < 128.0:
        hi *= 2
    while hi - lo > 2:
        mid = ((lo + hi) // 4) * 2
        if nc_kikuchi_metrics(mid, c, k)["log2_tight"] >= 128.0:
            hi = mid
        else:
            lo = mid
    return hi


def _size_one_k(args: tuple[int, int]) -> dict[str, Any]:
    k, timeout_s = args
    codec = RMRSCodec(40, erasure_radius=7)
    d, c, L = 3, 12, 1_280
    q_grid = [round(0.44 + 0.02 * i, 2) for i in range(9)]  # 0.44 .. 0.60 step 0.02
    t0 = time.perf_counter()

    eta_max, dfr_max, eta_7sf, dfr_7sf = exact_max_eta(codec, k, dfr_bits=40)
    print(
        f"  [k={k}] eta_max={eta_max:.12f}, eta_7sf={eta_7sf:.9f} (log2 DFR={math.log2(dfr_7sf):.3f})",
        flush=True,
    )

    # Fast initial estimate using internal Dumer (instant, tracks Stern bit=0 within ~200 columns)
    n_est = 35_000
    while dumer_isd_bitops(4 * n_est, n_est + 128, round(eta_7sf * 4 * n_est), gauss_model="amortized")["log2_bitops"] < 127.5:
        n_est += 100
    lo = max(30_000, n_est - 800)
    lo -= lo % 2
    hi = n_est + 1_200
    hi -= hi % 2

    def _passes_stern(n_cand: int) -> bool:
        m_cand = 4 * n_cand
        w_cand = round(eta_7sf * m_cand)
        if nc_kikuchi_metrics(n_cand, c, k)["log2_nc"] < 128.0:
            return False
        t1 = _eval_one_sd_algo(("Stern", m_cand, n_cand + 128, w_cand, 1, None, timeout_s))[1]["time"]
        if t1 < 143.0:
            return False
        t0_sd = _eval_one_sd_algo(("Stern", m_cand, n_cand + 128, w_cand, 0, None, timeout_s))[1]["time"]
        return t0_sd >= 128.0

    while _passes_stern(lo):
        lo = max(2_000, lo - 1_000)
    while not _passes_stern(hi):
        lo = hi
        hi += 1_000

    # Bisect on even n using Stern
    while hi - lo > 2:
        mid = ((lo + hi) // 4) * 2
        if _passes_stern(mid):
            hi = mid
        else:
            lo = mid
    n_star = hi
    print(f"  [k={k}] Stern bisection found n*={n_star} in {time.perf_counter() - t0:.1f}s", flush=True)

    # Verify n_star with FAST_TIGHT_SD_ALGORITHMS (and FULL on final n_star)
    fast_names = ("Prange", "Dumer", "Stern", "BallCollision", "BJMMd2", "BJMMpdw", "MayOzerovD2")
    while True:
        m_star = 4 * n_star
        w_star = round(eta_7sf * m_star)
        ct1_algo, ct1_t, ct1_m, _ = run_sd_algorithms(
            m_star, n_star + 128, w_star, algo_names=fast_names, bit_complexities=1, timeout_s=timeout_s
        )
        ct0_algo, ct0_t, ct0_m, _ = run_sd_algorithms(
            m_star, n_star + 128, w_star, algo_names=fast_names, bit_complexities=0, timeout_s=timeout_s
        )
        kik = nc_kikuchi_metrics(n_star, c, k)
        if ct1_t >= 143.0 and ct0_t >= 128.0 and kik["log2_nc"] >= 128.0:
            break
        n_star += 2

    # Check n_star - 2 with tight core algorithms to confirm minimality
    m_prev = 4 * (n_star - 2)
    w_prev = round(eta_7sf * m_prev)
    core4 = ("Dumer", "Stern", "BallCollision", "BJMMd2")
    _, ct1_prev, _, _ = run_sd_algorithms(
        m_prev, (n_star - 2) + 128, w_prev, algo_names=core4, bit_complexities=1, timeout_s=timeout_s
    )
    _, ct0_prev, _, _ = run_sd_algorithms(
        m_prev, (n_star - 2) + 128, w_prev, algo_names=core4, bit_complexities=0, timeout_s=timeout_s
    )
    print(
        f"  [k={k}] Verified n*={n_star}: CT bit1={ct1_t:.2f} ({ct1_algo}), bit0={ct0_t:.2f} ({ct0_algo}); "
        f"n*-2={n_star-2}: bit1={ct1_prev:.2f}, bit0={ct0_prev:.2f}",
        flush=True,
    )

    # Dual key recovery (nsolutions = log2(L))
    nsol = math.log2(L)
    dual1_algo, dual1_t, dual1_m, _ = run_sd_algorithms(
        m_star, m_star - n_star - 128, k,
        algo_names=fast_names, bit_complexities=1, nsolutions=nsol, timeout_s=timeout_s,
    )
    dual0_algo, dual0_t, dual0_m, _ = run_sd_algorithms(
        m_star, m_star - n_star - 128, k,
        algo_names=fast_names, bit_complexities=0, nsolutions=nsol, timeout_s=timeout_s,
    )

    # Global 2-core peeling sweep q in [0.44, 0.60] step 0.02
    peel_sweep = []
    peel_cost = math.log2(3 * m_star)
    touched = 3 * k // 2
    base_comb = _log_comb(n_star, touched)
    for q in q_grid:
        rf, cf = _core_fractions(float(c), q)
        core_m = max(k, round(m_star * rf))
        core_n = max(touched, round(n_star * cf))
        dim = core_m - core_n - 128
        hit = min(0.0, math.log2(L) + _log_comb(math.floor(q * n_star), touched) - base_comb)
        if dim <= 0 or core_m <= k:
            alg = math.log2(max(core_m, 1) * max(min(core_m, core_n + 128), 1))
            t1_tot = _log2_sum(peel_cost, alg) - hit
            t0_tot = t1_tot
            a1, a0 = "Algebra", "Algebra"
        else:
            a1, t1_in, _, _ = run_sd_algorithms(
                core_m, dim, k, algo_names=core4, bit_complexities=1, nsolutions=0, timeout_s=timeout_s
            )
            a0, t0_in, _, _ = run_sd_algorithms(
                core_m, dim, k, algo_names=core4, bit_complexities=0, nsolutions=0, timeout_s=timeout_s
            )
            t1_tot = _log2_sum(peel_cost, t1_in) - hit
            t0_tot = _log2_sum(peel_cost, t0_in) - hit
        peel_sweep.append({
            "q": q, "core_n": core_n, "core_m": core_m, "dim": dim,
            "hit_bits": -hit, "bit1": t1_tot, "bit1_algo": a1, "bit0": t0_tot, "bit0_algo": a0,
        })

    best_peel1 = min(peel_sweep, key=lambda r: r["bit1"])
    best_peel0 = min(peel_sweep, key=lambda r: r["bit0"])
    int_peel = peeling_isd_bitops(n_star, m_star, d, k, L, extra_eqs=128)
    int_ct = dumer_isd_bitops(m_star, n_star + 128, w_star, gauss_model="amortized")["log2_bitops"]

    # Exact wire sizes (ISOG v1, CT, ISGS v1, ISGK v1)
    pk_bytes = 16 + 32 + 2 * L * 16 + _ef_graph_len(n_star, m_star)
    ct_bytes = (m_star + 7) // 8
    isgs_bytes = 16 + 4 * L * k
    isgk_bytes = 76 + pk_bytes + isgs_bytes
    planted_frac = (L * k) / m_star
    lam_doubles = k * (d - 1) ** 2 * (2.0 * c - 3.0) / (4.0 * m_star)
    n_tight_128 = min_even_n_for_tight_128(c, k)

    row = {
        "k": k,
        "n": n_star,
        "m": m_star,
        "w_ct": w_star,
        "eta_max": eta_max,
        "dfr_max_log2": math.log2(dfr_max),
        "eta_7sf": eta_7sf,
        "dfr_7sf_log2": math.log2(dfr_7sf),
        "ct_bit1": ct1_t,
        "ct_bit1_algo": ct1_algo,
        "ct_bit1_mem": ct1_m,
        "ct_bit0": ct0_t,
        "ct_bit0_algo": ct0_algo,
        "ct_bit0_mem": ct0_m,
        "ct_prev_bit1": ct1_prev,
        "ct_prev_bit0": ct0_prev,
        "ct_internal_dumer": int_ct,
        "dual_bit1": dual1_t,
        "dual_bit1_algo": dual1_algo,
        "dual_bit0": dual0_t,
        "dual_bit0_algo": dual0_algo,
        "peel_bit1_min": best_peel1["bit1"],
        "peel_bit1_q": best_peel1["q"],
        "peel_bit1_algo": best_peel1["bit1_algo"],
        "peel_bit0_min": best_peel0["bit0"],
        "peel_bit0_q": best_peel0["q"],
        "peel_bit0_algo": best_peel0["bit0_algo"],
        "peel_internal": int_peel["log2_bitops"],
        "peel_sweep": peel_sweep,
        "kikuchi": kik,
        "n_for_tight_128": n_tight_128,
        "pk_bytes": pk_bytes,
        "ct_bytes": ct_bytes,
        "isgs_bytes": isgs_bytes,
        "isgk_bytes": isgk_bytes,
        "planted_frac": planted_frac,
        "lam_doubles": lam_doubles,
        "elapsed_s": round(time.perf_counter() - t0, 1),
    }
    print(
        f"  [k={k}] DONE in {row['elapsed_s']}s: n*={n_star}, m*={m_star}, w={w_star} | "
        f"CT bit1={ct1_t:.2f} ({ct1_algo}), bit0={ct0_t:.2f} ({ct0_algo}) | "
        f"Dual bit1={dual1_t:.2f}, bit0={dual0_t:.2f} | Peel bit1={best_peel1['bit1']:.2f} @ q={best_peel1['q']:.2f} | "
        f"Kikuchi ell*={kik['ell_star']} ({kik['log2_nc']:.2f}), tight ell={kik['ell_tight']} ({kik['log2_tight']:.2f}, n_128={n_tight_128}) | "
        f"PK={pk_bytes:,}B, CT={ct_bytes:,}B",
        flush=True,
    )
    return row


def run_section_1(timeout_s: int = 25) -> dict[str, Any]:
    print("\n" + "=" * 100)
    print("SECTION 1: Ephemeral Sizing Sweep (k in {96, 98, 100}, RS(40,22), R=7, DFR < 2^-40)")
    print("=" * 100, flush=True)
    with ProcessPoolExecutor(max_workers=3) as pool:
        rows = list(pool.map(_size_one_k, [(96, timeout_s), (98, timeout_s), (100, timeout_s)]))
    return {"rows": rows}


# ===========================================================================
# SECTION 2: Quantitative Offline Failure-Boosting (FFP-NK) Analysis
# ===========================================================================
def _log2_binom_pmf(m: int, p: float, j: int) -> float:
    return (
        _log_comb(m, j)
        + j * math.log2(p)
        + (m - j) * math.log2(1.0 - p)
    )


def log2_binom_tail(m: int, p: float, w: int) -> float:
    """Exact log2(Pr[Bin(m, p) >= w]) without underflow."""
    if w <= 0:
        return 0.0
    if w > m:
        return -math.inf
    mu = m * p
    if w <= math.floor(mu):
        # Complement is small; compute exact upper tail directly or via 1 - lower tail
        # Use direct sum from w to m only if needed; here for w <= mu, use scipy.stats.binom.sf
        val = float(stats.binom.sf(w - 1, m, p))
        return math.log2(val) if val > 0.0 else -math.inf

    # For w > mu, terms decrease geometrically with ratio r = ((m-j)/(j+1)) * (p/(1-p)) < 1
    log2_lead = _log2_binom_pmf(m, p, w)
    total = 1.0
    term = 1.0
    odds = p / (1.0 - p)
    for j in range(w, m):
        term *= ((m - j) / (j + 1)) * odds
        total += term
        if term < 1e-16 * total:
            break
    return log2_lead + math.log2(total)


def w_max_for_queries(m: int, eta_q: float, log2_q_eff: float) -> tuple[int, float]:
    """Smallest w such that -log2 Pr[Bin(m, eta_q) >= w] >= log2_q_eff."""
    mu = int(math.ceil(m * eta_q))
    lo = mu
    hi = min(m, mu + max(200, int(10 * math.sqrt(m * eta_q * max(log2_q_eff, 1.0)))))
    while hi < m and -log2_binom_tail(m, eta_q, hi) < log2_q_eff:
        lo = hi
        hi = min(m, hi + max(200, (hi - mu)))
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if -log2_binom_tail(m, eta_q, mid) >= log2_q_eff:
            hi = mid
        else:
            lo = mid
    return hi, -log2_binom_tail(m, eta_q, hi)


def projected_ber_hypergeom(m: int, k: int, w: int) -> float:
    """Exact Pr[|supp(e) cap supp(v)| is odd | wt(e) = w, wt(v) = k]."""
    denom = _log_comb(m, k)
    j_max = min(k, w)
    j_min = max(1, k + w - m)
    if j_min % 2 == 0:
        j_min += 1
    terms = []
    for j in range(j_min, j_max + 1, 2):
        log2_p = _log_comb(w, j) + _log_comb(m - w, k - j) - denom
        if log2_p > -1000.0:
            terms.append(2.0 ** log2_p)
    return math.fsum(terms)


def projected_ber_bern(m: int, k: int, w: int) -> float:
    return 0.5 * (1.0 - (1.0 - 2.0 * w / m) ** k)


def run_section_2(cand_ephemeral_k100: dict[str, Any] | None = None) -> dict[str, Any]:
    print("\n" + "=" * 100)
    print("SECTION 2: Quantitative Offline Failure-Boosting (FFP-NK) Analysis")
    print("=" * 100, flush=True)

    if cand_ephemeral_k100 is None:
        # Fallback if Section 1 was skipped
        codec_eph = RMRSCodec(40, erasure_radius=7)
        _, _, eta_k100, _ = exact_max_eta(codec_eph, 100, 40)
        cand_n, cand_m, cand_eta = 44_370, 177_480, eta_k100
    else:
        cand_n = cand_ephemeral_k100["n"]
        cand_m = cand_ephemeral_k100["m"]
        cand_eta = cand_ephemeral_k100["eta_7sf"]

    presets = [
        {
            "name": "Ephemeral (k=88, current)",
            "n": 38_510, "m": 154_040, "k": 88, "L": 1_280,
            "eta": HARDENED_NOISE_RATE, "rs_n_out": 40, "blocks": 1,
        },
        {
            "name": "Ephemeral (k=100, cand.)",
            "n": cand_n, "m": cand_m, "k": 100, "L": 1_280,
            "eta": cand_eta, "rs_n_out": 40, "blocks": 1,
        },
        {
            "name": "Static (k=100)",
            "n": 45_494, "m": 181_976, "k": 100, "L": 1_536,
            "eta": STATIC_NOISE_RATE, "rs_n_out": 48, "blocks": 1,
        },
        {
            "name": "Static256 (k=196)",
            "n": 221_366, "m": 885_464, "k": 196, "L": 3_840,
            "eta": STATIC256_NOISE_RATE, "rs_n_out": 60, "blocks": 2,
        },
    ]

    query_points = [
        ("Classical 2^32", 32.0, "classical"),
        ("Classical 2^48", 48.0, "classical"),
        ("Classical 2^64", 64.0, "classical"),
        ("Classical 2^80", 80.0, "classical"),
        ("Quantum Q_q=2^32 (Q_eff=2^64)", 64.0, "quantum"),
        ("Quantum Q_q=2^48 (Q_eff=2^96)", 96.0, "quantum"),
        ("Quantum Q_q=2^64 (Q_eff=2^128)", 128.0, "quantum"),
    ]

    results = []
    for p in presets:
        codec = RMRSCodec(p["rs_n_out"], erasure_radius=7, blocks=p["blocks"])
        eta_q = math.floor(p["eta"] * (1 << 32)) / float(1 << 32)
        base_dfr = codec.failure_probability(projected_ber(p["k"], eta_q))
        mu_w = p["m"] * eta_q

        table = []
        for label, log2_q, regime in query_points:
            w_max, actual_log2_q = w_max_for_queries(p["m"], eta_q, log2_q)
            p_hyp = projected_ber_hypergeom(p["m"], p["k"], w_max)
            p_brn = projected_ber_bern(p["m"], p["k"], w_max)
            dfr_hyp = codec.failure_probability(p_hyp)
            dfr_brn = codec.failure_probability(p_brn)
            log2_dfr_hyp = math.log2(dfr_hyp) if dfr_hyp > 0.0 else -math.inf
            log2_dfr_brn = math.log2(dfr_brn) if dfr_brn > 0.0 else -math.inf
            table.append({
                "label": label,
                "regime": regime,
                "log2_q_eff": log2_q,
                "w_max": w_max,
                "actual_log2_q": actual_log2_q,
                "p_hyper": p_hyp,
                "p_bern": p_brn,
                "log2_dfr_hyper": log2_dfr_hyp,
                "log2_dfr_bern": log2_dfr_brn,
            })

        # Global optimum min_w (log2 Q_eff(w) - log2 DFR_boost(w))
        best_cl = (math.inf, 0, 0.0, 0.0, 0.0)
        w_start = max(1, int(math.floor(mu_w)))
        w_end = min(p["m"], w_start + int(30 * math.sqrt(mu_w) + 500))
        # Coarse-to-fine scan over w
        for w in range(w_start, w_end + 1):
            log2_q_w = max(0.0, -log2_binom_tail(p["m"], eta_q, w))
            if log2_q_w >= best_cl[0]:
                break
            p_h = projected_ber_hypergeom(p["m"], p["k"], w)
            dfr_h = codec.failure_probability(p_h)
            if dfr_h <= 0.0:
                continue
            log2_dfr_h = math.log2(dfr_h)
            work = log2_q_w - log2_dfr_h
            if work < best_cl[0]:
                best_cl = (work, w, log2_q_w, log2_dfr_h, p_h)

        entry = {
            "name": p["name"],
            "n": p["n"],
            "m": p["m"],
            "k": p["k"],
            "eta": p["eta"],
            "eta_q": eta_q,
            "mu_w": mu_w,
            "base_log2_dfr": math.log2(base_dfr),
            "table": table,
            "opt_classical_work": best_cl[0],
            "opt_quantum_work": best_cl[0] / 2.0,
            "opt_w": best_cl[1],
            "opt_log2_q": best_cl[2],
            "opt_log2_dfr": best_cl[3],
            "opt_p_hyper": best_cl[4],
        }
        results.append(entry)

        print(
            f"\n--- {p['name']} (m={p['m']:,}, k={p['k']}, eta_q={eta_q:.10f}, E[w]={mu_w:.2f}, "
            f"base log2 DFR={math.log2(base_dfr):.2f}) ---"
        )
        print(
            f"  Optimum failure-finding work: classical = {best_cl[0]:.2f} bits, "
            f"quantum (Grover) = {best_cl[0]/2.0:.2f} bits at w*={best_cl[1]} "
            f"(log2 Q={best_cl[2]:.2f}, p_hyp={best_cl[4]:.6f}, log2 DFR={best_cl[3]:.2f})"
        )
        for r in table:
            print(
                f"  {r['label']:<32} w_max={r['w_max']:>4}  p_hyp={r['p_hyper']:.6f}  "
                f"p_bern={r['p_bern']:.6f}  log2_DFR(hyp)={r['log2_dfr_hyper']:>7.2f}"
            )

    return {"presets": results}


# ===========================================================================
# SECTION 3: Clean Paired (H, T_sparse) vs (H, T_dense) XOR-SAT Ablation
# ===========================================================================
def _gf2_rank(mat: np.ndarray) -> int:
    A = (np.asarray(mat, dtype=np.uint8) & 1).copy()
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = -1
        for i in range(r, rows):
            if A[i, c]:
                piv = i
                break
        if piv < 0:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        below = np.flatnonzero(A[r + 1 :, c]) + (r + 1)
        if below.size:
            A[below] ^= A[r]
        r += 1
    return r


def _add_exact_weight_sinz(solver: Any, m: int, k: int) -> None:
    def s(i: int, j: int) -> int:
        return m + (i - 1) * k + j

    solver.add_clause([-1, s(1, 1)])
    solver.add_clause([-s(1, 1), 1])
    for j in range(2, k + 1):
        solver.add_clause([-s(1, j)])

    for i in range(2, m + 1):
        solver.add_clause([-i, s(i, 1)])
        solver.add_clause([-s(i - 1, 1), s(i, 1)])
        solver.add_clause([-s(i, 1), i, s(i - 1, 1)])
        for j in range(2, k + 1):
            s_cur = s(i, j)
            s_prev = s(i - 1, j)
            s_diag = s(i - 1, j - 1)
            solver.add_clause([-s_prev, s_cur])
            solver.add_clause([-i, -s_diag, s_cur])
            solver.add_clause([-s_cur, s_prev, i])
            solver.add_clause([-s_cur, s_prev, s_diag])
        solver.add_clause([-i, -s(i - 1, k)])
    solver.add_clause([s(m, k)])


def _solve_one_xorsat_task(task: dict[str, Any]) -> dict[str, Any]:
    import pycryptosat

    H_cols: np.ndarray = task["H_cols"]
    n: int = task["n"]
    k: int = task["k"]
    V_rows: np.ndarray = task["V_rows"]
    target_block_idx: int = task["target_block_idx"]
    extra_xors: list[tuple[list[int], bool]] = task["extra_xors"]
    time_limit: float = task["time_limit"]

    m = H_cols.shape[0]
    solver = pycryptosat.Solver(threads=1, time_limit=time_limit)

    inc: list[list[int]] = [[] for _ in range(n)]
    for r in range(m):
        for col in H_cols[r]:
            inc[int(col)].append(r + 1)
    for u in range(n):
        if inc[u]:
            solver.add_xor_clause(inc[u], False)

    for lits, rhs in extra_xors:
        if lits:
            solver.add_xor_clause(lits, bool(rhs))
        elif rhs:
            solver.add_clause([])

    _add_exact_weight_sinz(solver, m, k)

    t0 = time.perf_counter()
    sat, model = solver.solve(time_limit=time_limit)
    elapsed = time.perf_counter() - t0

    if sat is True:
        supp = [j for j in range(m) if model[j + 1]]
        assert len(supp) == k
        parity = np.bincount(H_cols[supp].ravel(), minlength=n) & 1
        assert int(parity.sum()) == 0
        supp_set = frozenset(supp)
        target_hit = supp_set == frozenset(int(x) for x in V_rows[target_block_idx])
        return {"status": "SAT", "elapsed": elapsed, "target_hit": target_hit}
    if sat is False:
        return {"status": "UNSAT", "elapsed": elapsed, "target_hit": False}
    return {"status": "TIMEOUT", "elapsed": time_limit, "target_hit": False}


def _summarize_sat(outs: list[dict[str, Any]], time_limit: float) -> dict[str, Any]:
    n_sat = sum(1 for o in outs if o["status"] == "SAT")
    n_unsat = sum(1 for o in outs if o["status"] == "UNSAT")
    n_to = sum(1 for o in outs if o["status"] == "TIMEOUT")
    n_tgt = sum(1 for o in outs if o["target_hit"])
    censored = [min(o["elapsed"], time_limit) if o["status"] == "TIMEOUT" else o["elapsed"] for o in outs]
    solved_t = [o["elapsed"] for o in outs if o["status"] in ("SAT", "UNSAT")]
    return {
        "trials": len(outs),
        "sat": n_sat,
        "unsat": n_unsat,
        "timeout": n_to,
        "target_hits": n_tgt,
        "median_s": float(np.median(censored)),
        "solved_median_s": float(np.median(solved_t)) if solved_t else None,
        "mean_s": float(np.mean(censored)),
        "raw_times": censored,
    }


def _paired_wilcoxon(t_sparse: list[float], t_dense: list[float]) -> dict[str, Any]:
    a = np.asarray(t_sparse, dtype=np.float64)
    b = np.asarray(t_dense, dtype=np.float64)
    diff = a - b
    tol = 1e-4
    sp_wins = int(np.sum(diff < -tol))
    dn_wins = int(np.sum(diff > tol))
    ties = int(a.size - sp_wins - dn_wins)
    nz = diff[np.abs(diff) > tol]
    if nz.size == 0:
        return {"sp_wins": sp_wins, "dn_wins": dn_wins, "ties": ties, "test": "none", "p_value": 1.0}
    try:
        res = stats.wilcoxon(nz, alternative="two-sided", zero_method="wilcox")
        return {"sp_wins": sp_wins, "dn_wins": dn_wins, "ties": ties, "test": "wilcoxon", "p_value": float(res.pvalue)}
    except Exception:  # noqa: BLE001
        p = float(stats.binomtest(sp_wins, sp_wins + dn_wins, 0.5, alternative="two-sided").pvalue)
        return {"sp_wins": sp_wins, "dn_wins": dn_wins, "ties": ties, "test": "sign", "p_value": p}


def run_section_3(time_limit: float = 30.0) -> dict[str, Any]:
    print("\n" + "=" * 100)
    print(f"SECTION 3: Clean Paired (H, T_sparse) vs (H, T_dense) XOR-SAT Ablation (d_msg=12, L=8, 2L=16, 12 seeds, limit={time_limit:.0f}s)")
    print("=" * 100, flush=True)

    d_msg = 12
    L = 8
    t_cols = 2 * L
    n_seeds = 12
    rows = []

    with ProcessPoolExecutor(max_workers=6) as pool:
        for k in (6, 8, 10, 12):
            n = max(24, 3 * k)
            m = 4 * n
            min_bg = minimum_background_rows(n, m, 3)
            assert L * k <= m - min_bg, f"L={L} does not fit at k={k}"

            tasks_sparse = []
            tasks_dense = []
            ranks_sp = []
            ranks_dn = []

            for s_idx in range(n_seeds):
                seed = 44_000 + k * 97 + s_idx
                rng = np.random.default_rng(seed)
                pk, sk = keygen_gf2(
                    n, m, 3, k, L,
                    mode="matched_bethe_gf2",
                    min_host_girth=0,
                    seed=seed,
                    compress_u=False,
                )
                V_rows = sk["V_rows"]
                V_mat = np.zeros((L, m), dtype=np.uint8)
                for b_idx, r_idxs in enumerate(V_rows):
                    V_mat[b_idx, r_idxs] = 1

                # Sample full-rank G_small (L x d_msg = 8 x 12 -> rank 8) and ensure T_sparse & T_dense both have rank d_msg = 12!
                while True:
                    G_small = rng.integers(0, 2, size=(L, d_msg), dtype=np.uint8)
                    if _gf2_rank(G_small) == min(L, d_msg):
                        break

                T_sparse = None
                for _ in range(128):
                    r_seed = rng.bytes(32)
                    r1_sup = expand_R1_sparse(r_seed, m, t_cols, d1=6)
                    VR1 = np.zeros((L, t_cols), dtype=np.uint8)
                    for b_idx, r_idxs in enumerate(V_rows):
                        for r in r_idxs:
                            VR1[b_idx, r1_sup[r]] ^= 1
                    P_tilde = solve_underdetermined_gf2(VR1, G_small, rng)
                    if P_tilde is None:
                        continue
                    cand_sp = np.zeros((m, d_msg), dtype=np.uint8)
                    for slot in range(6):
                        cand_sp ^= P_tilde[r1_sup[:, slot]]
                    if _gf2_rank(cand_sp) == d_msg:
                        assert np.array_equal((V_mat.astype(int) @ cand_sp.astype(int)) & 1, G_small)
                        T_sparse = cand_sp
                        break
                assert T_sparse is not None, f"Failed to sample rank-{d_msg} T_sparse at k={k}, seed={seed}"

                T_dense = None
                for _ in range(64):
                    cand_dn = solve_underdetermined_gf2(V_mat, G_small, rng)
                    if cand_dn is not None and _gf2_rank(cand_dn) == d_msg:
                        assert np.array_equal((V_mat.astype(int) @ cand_dn.astype(int)) & 1, G_small)
                        T_dense = cand_dn
                        break
                assert T_dense is not None, f"Failed to sample rank-{d_msg} T_dense at k={k}, seed={seed}"

                ranks_sp.append(_gf2_rank(T_sparse))
                ranks_dn.append(_gf2_rank(T_dense))

                g0 = G_small[0]

                def mk_xors(T_mat: np.ndarray) -> list[tuple[list[int], bool]]:
                    return [((np.flatnonzero(T_mat[:, col]) + 1).tolist(), bool(g0[col])) for col in range(d_msg)]

                tasks_sparse.append({
                    "H_cols": pk["H_cols"], "n": n, "k": k, "V_rows": V_rows,
                    "target_block_idx": 0, "extra_xors": mk_xors(T_sparse), "time_limit": time_limit,
                })
                tasks_dense.append({
                    "H_cols": pk["H_cols"], "n": n, "k": k, "V_rows": V_rows,
                    "target_block_idx": 0, "extra_xors": mk_xors(T_dense), "time_limit": time_limit,
                })

            assert all(r == d_msg for r in ranks_sp) and all(r == d_msg for r in ranks_dn)
            outs_sp = list(pool.map(_solve_one_xorsat_task, tasks_sparse))
            outs_dn = list(pool.map(_solve_one_xorsat_task, tasks_dense))
            st_sp = _summarize_sat(outs_sp, time_limit)
            st_dn = _summarize_sat(outs_dn, time_limit)
            paired = _paired_wilcoxon(st_sp["raw_times"], st_dn["raw_times"])

            unc_sp = f"{st_sp['solved_median_s']:.2f}s" if st_sp["solved_median_s"] is not None else "—"
            unc_dn = f"{st_dn['solved_median_s']:.2f}s" if st_dn["solved_median_s"] is not None else "—"
            print(
                f"  k={k:>2} ({n:>2},{m:>3}) L={L} rank=12/12 | "
                f"Sparse: {st_sp['sat']:>2}/{st_sp['unsat']}/{st_sp['timeout']:<2} V0={st_sp['target_hits']:>2}/12 med={st_sp['median_s']:5.2f}s (unc {unc_sp}) | "
                f"Dense: {st_dn['sat']:>2}/{st_dn['unsat']}/{st_dn['timeout']:<2} V0={st_dn['target_hits']:>2}/12 med={st_dn['median_s']:5.2f}s (unc {unc_dn}) | "
                f"{paired['sp_wins']}W/{paired['dn_wins']}L/{paired['ties']}T p={paired['p_value']:.4f} ({paired['test']})",
                flush=True,
            )
            rows.append({
                "k": k, "n": n, "m": m, "L": L, "d_msg": d_msg,
                "rank_verified": True,
                "sparse": st_sp, "dense": st_dn, "paired": paired,
            })

    return {"rows": rows}


# ===========================================================================
# SECTION 4: Hashimoto Spectrum, 4-Cycle Assortativity, KS Diagnosis, M Kernel
# ===========================================================================
def _find_interop_exe() -> Path:
    cand = REPO_ROOT / "rust" / "target" / "release" / "examples" / "interop.exe"
    if cand.exists():
        return cand
    cand_unix = REPO_ROOT / "rust" / "target" / "release" / "examples" / "interop"
    if cand_unix.exists():
        return cand_unix
    raise FileNotFoundError(f"Rust interop binary not found at {cand}")


def _to_win_path(p: Path) -> str:
    if os.name == "nt":
        return str(p)
    proc = subprocess.run(["wslpath", "-w", str(p)], capture_output=True, text=True, check=True)
    return proc.stdout.strip()


def load_rust_keys(preset_name: str, start_seed: int, count: int, L: int, k: int) -> list[dict[str, Any]]:
    exe = _find_interop_exe()
    # Create temp dir under REPO_ROOT/.tmp_audit or system temp accessible from Windows
    base_tmp = REPO_ROOT / "experiments" / "_tmp_interop"
    base_tmp.mkdir(parents=True, exist_ok=True)
    tmp_dir = Path(tempfile.mkdtemp(prefix=f"{preset_name}_{start_seed}_", dir=base_tmp))
    try:
        win_dir = _to_win_path(tmp_dir)
        proc = subprocess.run(
            [str(exe), "dump-batch", preset_name, str(start_seed), str(count), win_dir],
            capture_output=True, text=True, check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"interop dump-batch failed: {proc.stderr or proc.stdout}")
        keys = []
        for seed in range(start_seed, start_seed + count):
            pk_bytes = (tmp_dir / f"pk_{seed}.bin").read_bytes()
            pk = deserialize_public_key(pk_bytes)
            raw = np.frombuffer((tmp_dir / f"sk_{seed}.bin").read_bytes(), dtype="<u4")
            v_rows = raw.reshape(L, k).copy()
            mask = np.zeros(pk["m"], dtype=np.uint8)
            mask[v_rows.ravel()] = 1
            keys.append({"seed": seed, "pk": pk, "v_rows": v_rows, "mask": mask})
        return keys
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)
        try:
            if base_tmp.exists() and not any(base_tmp.iterdir()):
                base_tmp.rmdir()
        except OSError:
            pass


def null_biregular(n: int, m: int, rng: np.random.Generator) -> np.ndarray:
    degree = 3 * m // n
    stubs = np.repeat(np.arange(n, dtype=np.int32), degree)
    rng.shuffle(stubs)
    rows = stubs.reshape(m, 3).copy()
    for _ in range(30):
        bad = (rows[:, 0] == rows[:, 1]) | (rows[:, 0] == rows[:, 2]) | (rows[:, 1] == rows[:, 2])
        if not bad.any():
            break
        for row in np.flatnonzero(bad):
            for _attempt in range(500):
                other = int(rng.integers(0, m))
                slot = int(rng.integers(0, 3))
                duplicate = int(rows[row, 1] if rows[row, 1] == rows[row, 0] else rows[row, 2])
                replacement = int(rows[other, slot])
                if replacement not in rows[row] and duplicate not in rows[other]:
                    idx = 1 if rows[row, 1] == duplicate else 2
                    rows[row, idx] = replacement
                    rows[other, slot] = duplicate
                    break
    rows.sort(axis=1)
    return rows


def hashimoto_top_nontrivial(h_cols: np.ndarray, n: int, n_nontrivial: int = 6) -> dict[str, Any]:
    """Exact top nontrivial eigenvalue moduli of the Ihara-Bass non-backtracking matrix K.

    For a (d, c)=(3, 12)-biregular bipartite graph, the Ihara-Bass block matrix
    K = [[0, D-I], [-I, A]] of size 2(m+n) x 2(m+n) has eigenvalues mu satisfying
    (mu^2 + d - 1)(mu^2 + c - 1) = mu^2 * sigma^2 for each singular value sigma of H.
    We compute the top singular triplets via symmetric Lanczos (`svds`) and verify
    the exact Ihara-Bass residual ||K z - mu z||_2 / ||z||_2 on K directly.
    """
    m = h_cols.shape[0]
    row_idx = np.repeat(np.arange(m, dtype=np.int32), 3)
    H = csr_matrix((np.ones(m * 3, dtype=np.float64), (row_idx, h_cols.ravel())), shape=(m, n))

    v0 = np.random.default_rng(12345).standard_normal(n)
    u_mat, sigmas, vt_mat = svds(H, k=n_nontrivial + 1, which="LM", v0=v0, tol=1e-8)
    order = np.argsort(sigmas)[::-1]
    sigmas = sigmas[order]
    u_mat = u_mat[:, order]
    vt_mat = vt_mat[order, :]

    # Build sparse Ihara-Bass matrix K for exact eigenvector residual verification
    A = bmat([[None, H], [H.T, None]], format="csr")
    deg_minus_1 = np.empty(m + n, dtype=np.float64)
    deg_minus_1[:m] = 2.0
    deg_minus_1[m:] = 11.0
    D_minus_I = diags(deg_minus_1, format="csr")
    I_mn = speye(m + n, format="csr", dtype=np.float64)
    K = bmat([[None, D_minus_I], [-I_mn, A]], format="csr")

    def _ihara_root(sigma: float) -> complex:
        b = sigma * sigma - 13.0
        disc = b * b - 88.0
        if disc >= 0.0:
            mu2 = 0.5 * (b + math.sqrt(disc))
            return complex(math.sqrt(mu2), 0.0)
        mu2 = complex(0.5 * b, 0.5 * math.sqrt(-disc))
        return np.sqrt(mu2)

    pf_mu = abs(_ihara_root(float(sigmas[0])))
    nontrivial_sigmas = [float(s) for s in sigmas[1 : 1 + n_nontrivial]]
    nontrivial_mus = [_ihara_root(s) for s in nontrivial_sigmas]
    nontrivial_mags = [float(abs(mu)) for mu in nontrivial_mus]

    # Verify exact Ihara-Bass eigenpair K z = mu z on the leading nontrivial mode
    mu1 = nontrivial_mus[0]
    s1 = nontrivial_sigmas[0]
    y_top = (mu1 * s1) * u_mat[:, 1].astype(np.complex128)
    y_bot = (mu1 * mu1 + 2.0) * vt_mat[1, :].astype(np.complex128)
    y = np.concatenate([y_top, y_bot])
    x = (deg_minus_1 * y) / mu1
    z = np.concatenate([x, y])
    res = float(np.linalg.norm(K.dot(z) - mu1 * z) / np.linalg.norm(z))

    return {
        "pf_sigma": float(sigmas[0]),
        "pf_mu": float(pf_mu),
        "top6_sigmas": nontrivial_sigmas,
        "top6_nontrivial_distinct": nontrivial_mags,
        "max_nontrivial": nontrivial_mags[0],
        "ihara_bass_residual": res,
    }


def per_row_four_cycles(h_cols: np.ndarray, n: int) -> np.ndarray:
    """Exact per-row 4-cycle count in the bipartite Tanner graph G(H)."""
    m = h_cols.shape[0]
    c0 = h_cols[:, 0].astype(np.int64)
    c1 = h_cols[:, 1].astype(np.int64)
    c2 = h_cols[:, 2].astype(np.int64)
    n64 = np.int64(n)
    pairs = np.concatenate([c0 * n64 + c1, c0 * n64 + c2, c1 * n64 + c2])
    _, inv, counts = np.unique(pairs, return_inverse=True, return_counts=True)
    pair_excess = (counts[inv] - 1).reshape(3, m)
    return pair_excess.sum(axis=0).astype(np.int32)


def four_cycle_and_assortativity(h_cols: np.ndarray, mask: np.ndarray, n: int) -> dict[str, float]:
    m = h_cols.shape[0]
    c4 = per_row_four_cycles(h_cols, n).astype(np.float64)
    planted = mask.astype(bool)
    mu_pl = float(c4[planted].mean())
    mu_bg = float(c4[~planted].mean())

    # 1-hop and 2-hop neighbor mean c4 via sparse biadjacency H
    row_idx = np.repeat(np.arange(m, dtype=np.int32), 3)
    H = csr_matrix((np.ones(m * 3, dtype=np.float64), (row_idx, h_cols.ravel())), shape=(m, n))
    # Sum of c4 over 1-hop neighbors (rows sharing a column with r, excluding self 3 times)
    hop1_sum = H.dot(H.T.dot(c4)) - 3.0 * c4
    hop2_sum = H.dot(H.T.dot(hop1_sum)) - 3.0 * hop1_sum

    auroc_c4 = compute_auroc(c4, mask)
    auroc_hop1 = compute_auroc(hop1_sum, mask)
    auroc_hop2 = compute_auroc(hop2_sum, mask)
    return {
        "mu_pl": mu_pl,
        "mu_bg": mu_bg,
        "auroc_c4": auroc_c4,
        "auroc_hop1": auroc_hop1,
        "auroc_hop2": auroc_hop2,
    }


def _fast_ks_stat(ranks: np.ndarray, planted: np.ndarray) -> tuple[float, float, float]:
    """Return (D_plus, D_minus, D_max) for planted vs background ranks."""
    order = np.argsort(ranks, kind="mergesort")
    pl_sorted = planted[order]
    n_pl = int(pl_sorted.sum())
    n_bg = int(pl_sorted.size - n_pl)
    cdf_pl = np.cumsum(pl_sorted, dtype=np.float64) / n_pl
    cdf_bg = np.cumsum(~pl_sorted, dtype=np.float64) / n_bg
    diff = cdf_pl - cdf_bg
    d_plus = float(diff.max())
    d_minus = float((-diff).max())
    return d_plus, d_minus, max(d_plus, d_minus)


def _ks_perm_worker(args: tuple[np.ndarray, np.ndarray, int, int, int]) -> dict[str, Any]:
    h_cols, mask, n, seed, n_perms = args
    planted = mask.astype(bool)
    ranks = _lex_ranks(n, h_cols).astype(np.int64)
    d_plus, d_minus, d_obs = _fast_ks_stat(ranks, planted)
    ks_res = stats.ks_2samp(ranks[planted], ranks[~planted])
    p_iid = float(ks_res.pvalue)
    mean_diff = float(ranks[planted].mean() - ranks[~planted].mean())

    med = float(np.median(ranks))
    f_pl_half = float(np.mean(ranks[planted] <= med))
    f_bg_half = float(np.mean(ranks[~planted] <= med))
    delta_half = f_pl_half - f_bg_half

    rng = np.random.default_rng(seed + 999_000)
    ge_count = 0
    for _ in range(n_perms):
        perm = rng.permutation(n).astype(np.int32)
        relabeled = np.sort(perm[h_cols], axis=1)
        r_perm = _lex_ranks(n, relabeled).astype(np.int64)
        _, _, d_perm = _fast_ks_stat(r_perm, planted)
        if d_perm >= d_obs - 1e-15:
            ge_count += 1
    p_perm = (1 + ge_count) / (n_perms + 1)
    return {
        "seed": seed,
        "d_obs": d_obs,
        "d_plus": d_plus,
        "d_minus": d_minus,
        "signed_diff": d_plus - d_minus,
        "mean_diff": mean_diff,
        "delta_half": delta_half,
        "p_iid": p_iid,
        "p_perm": p_perm,
    }


def _rm35_weight4_supports() -> np.ndarray:
    """All 1,240 weight-4 dual codewords (affine 2-flats) of RM(1,5) in GF(2)^5."""
    flats = set()
    for a in range(32):
        for b in range(a + 1, 32):
            for c in range(b + 1, 32):
                d = a ^ b ^ c
                if d > c:
                    flats.add((a, b, c, d))
    arr = np.array(sorted(flats), dtype=np.int32)
    assert arr.shape == (1240, 4)
    # Verify orthogonality to RM(1,5) codebook
    for row in arr:
        parity = np.bitwise_xor.reduce(_RM_CODEBOOK[:, row], axis=1)
        assert not np.any(parity), "RM(3,5) weight-4 check failed orthogonality!"
    return arr


def audit_M_kernel(keys: list[dict[str, Any]], preset_name: str, k: int, L: int, d_msg: int) -> dict[str, Any]:
    rm_checks = _rm35_weight4_supports()
    t_cols = 2 * L
    p_row_theory = 0.5 * (1.0 - (1.0 - 6.0 / L) ** k)
    p_4_theory = 0.5 * (1.0 - (1.0 - 6.0 / L) ** (4 * k))
    w_4_theory = t_cols * p_4_theory

    densities = []
    all_even = True
    uM_weights = []
    ker_hits = 0
    ker_total = 0

    for key in keys:
        pk, v_rows = key["pk"], key["v_rows"]
        m = pk["m"]
        r1_sup = expand_R1_sparse(pk["r_seed"], m, t_cols, d1=6)
        M = np.zeros((L, t_cols), dtype=np.uint8)
        for b_idx in range(L):
            cols = r1_sup[v_rows[b_idx]].ravel()
            np.bitwise_xor.at(M[b_idx], cols, 1)

        row_weights = M.sum(axis=1)
        if np.any(row_weights & 1):
            all_even = False
        densities.append(float(row_weights.mean() / t_cols))

        # Check RM(3,5) weight-4 checks u^T M in ker^L(P_tilde)
        P_tilde = pk["P_tilde"].astype(np.uint8)
        n_rm_blocks = L // 32
        # Evaluate all 1,240 checks on first 4 RM blocks (4,960 checks/key)
        for blk in range(min(4, n_rm_blocks)):
            M_blk = M[blk * 32 : (blk + 1) * 32]
            uM = np.bitwise_xor.reduce(M_blk[rm_checks], axis=1)  # (1240, 2L)
            ws = uM.sum(axis=1)
            uM_weights.append(ws)
            # Verify u^T M P_tilde == 0 (mod 2)
            prod = (uM.astype(np.int32) @ P_tilde.astype(np.int32)) & 1
            ker_hits += int(np.sum(np.all(prod == 0, axis=1)))
            ker_total += uM.shape[0]

    all_ws = np.concatenate(uM_weights)
    mean_w4 = float(all_ws.mean())
    min_w4 = int(all_ws.min())
    max_w4 = int(all_ws.max())
    w_rep = round(mean_w4)
    log2_ambient_coset = _log_comb(t_cols, w_rep) - d_msg
    log2_ambient_min_w = _log_comb(t_cols, min_w4) - d_msg

    return {
        "preset": preset_name,
        "L": L,
        "k": k,
        "d_msg": d_msg,
        "n_keys": len(keys),
        "emp_row_density": float(np.mean(densities)),
        "theory_row_density": p_row_theory,
        "all_rows_even_weight": all_even,
        "uM_in_ker_Ptilde": f"{ker_hits}/{ker_total}",
        "uM_weight_mean": mean_w4,
        "uM_weight_theory": w_4_theory,
        "uM_weight_min": min_w4,
        "uM_weight_max": max_w4,
        "log2_ambient_coset_mean_w": log2_ambient_coset,
        "log2_ambient_coset_min_w": log2_ambient_min_w,
        "total_rm35_w4_checks": (L // 32) * 1240,
    }


def run_section_4(n_perms: int = 199) -> dict[str, Any]:
    print("\n" + "=" * 100)
    print("SECTION 4: Hashimoto Spectrum, 4-Cycle Assortativity, KS Diagnosis, and M=VR_1 Kernel Check")
    print("=" * 100, flush=True)

    t0 = time.perf_counter()
    print("Loading 50 Rust keys each for Ephemeral & Static (seeds 101..150) + Static256 seed 101...", flush=True)
    keys_eph = load_rust_keys("ephemeral", 101, 50, 1_280, 88)
    keys_sta = load_rust_keys("static", 101, 50, 1_536, 100)
    keys_s256 = load_rust_keys("static256", 101, 1, 3_840, 196)
    print(f"Loaded all 101 keys in {time.perf_counter() - t0:.1f}s", flush=True)

    # --- 4.1 Hashimoto spectrum (5 planted + 5 null for Ephemeral and Static) ---
    print("\n[4.1] Hashimoto (Ihara-Bass) non-backtracking spectrum (5 planted + 5 null each)...", flush=True)
    t_s = time.perf_counter()
    hashimoto_res: dict[str, Any] = {}
    for pname, keys, n, m in (
        ("Ephemeral", keys_eph[:5], 38_510, 154_040),
        ("Static", keys_sta[:5], 45_494, 181_976),
    ):
        pl_specs = [hashimoto_top_nontrivial(k["pk"]["H_cols"], n) for k in keys]
        null_specs = []
        for idx in range(5):
            h_null = null_biregular(n, m, np.random.default_rng(70_000 + n + idx))
            null_specs.append(hashimoto_top_nontrivial(h_null, n))

        pl_top6 = np.mean([s["top6_nontrivial_distinct"] for s in pl_specs], axis=0).tolist()
        nl_top6 = np.mean([s["top6_nontrivial_distinct"] for s in null_specs], axis=0).tolist()
        pl_max = [s["max_nontrivial"] for s in pl_specs]
        nl_max = [s["max_nontrivial"] for s in null_specs]
        hashimoto_res[pname] = {
            "ramanujan_bipartite_radius": 22.0 ** 0.25,
            "ramanujan_sigma_bound": math.sqrt(2.0) + math.sqrt(11.0),
            "pf_radius": math.sqrt(22.0),
            "planted_top6_mean": pl_top6,
            "null_top6_mean": nl_top6,
            "planted_top6_sigma_mean": np.mean([s["top6_sigmas"] for s in pl_specs], axis=0).tolist(),
            "null_top6_sigma_mean": np.mean([s["top6_sigmas"] for s in null_specs], axis=0).tolist(),
            "planted_max_mean": float(np.mean(pl_max)),
            "planted_max_range": [float(np.min(pl_max)), float(np.max(pl_max))],
            "null_max_mean": float(np.mean(nl_max)),
            "null_max_range": [float(np.min(nl_max)), float(np.max(nl_max))],
            "max_ihara_bass_residual": float(max(s["ihara_bass_residual"] for s in pl_specs + null_specs)),
        }
        print(
            f"  {pname:<10} (22^1/4 = {22.0**0.25:.4f}, max_res={hashimoto_res[pname]['max_ihara_bass_residual']:.2e}): "
            f"Planted max|mu| = {np.mean(pl_max):.4f} [{np.min(pl_max):.4f}, {np.max(pl_max):.4f}] | "
            f"Null max|mu| = {np.mean(nl_max):.4f} [{np.min(nl_max):.4f}, {np.max(nl_max):.4f}]",
            flush=True,
        )
    print(f"  [4.1 elapsed: {time.perf_counter() - t_s:.1f}s]", flush=True)

    # --- 4.2 Background-stub segregation & 4-cycle check ---
    print("\n[4.2] Background-stub segregation & 4-cycle / assortativity check...", flush=True)
    t_c = time.perf_counter()
    c4_res: dict[str, Any] = {}
    for pname, keys, n, m, L, k in (
        ("Ephemeral", keys_eph[:5], 38_510, 154_040, 1_280, 88),
        ("Static", keys_sta[:5], 45_494, 181_976, 1_536, 100),
        ("Static256", keys_s256[:1], 221_366, 885_464, 3_840, 196),
    ):
        q_bg = 1.0 - (L * k) / m
        theory_pl = 242.0 / m
        theory_bg = 240.0 / m + 2.0 / (q_bg * m)
        per_key = [four_cycle_and_assortativity(key["pk"]["H_cols"], key["mask"], n) for key in keys]
        summary = {
            "n_keys": len(keys),
            "q_bg": q_bg,
            "theory_mu_pl": theory_pl,
            "theory_mu_bg": theory_bg,
            "emp_mu_pl": float(np.mean([x["mu_pl"] for x in per_key])),
            "emp_mu_bg": float(np.mean([x["mu_bg"] for x in per_key])),
            "auroc_c4_mean": float(np.mean([x["auroc_c4"] for x in per_key])),
            "auroc_c4_range": [float(np.min([x["auroc_c4"] for x in per_key])), float(np.max([x["auroc_c4"] for x in per_key]))],
            "auroc_hop1_mean": float(np.mean([x["auroc_hop1"] for x in per_key])),
            "auroc_hop1_range": [float(np.min([x["auroc_hop1"] for x in per_key])), float(np.max([x["auroc_hop1"] for x in per_key]))],
            "auroc_hop2_mean": float(np.mean([x["auroc_hop2"] for x in per_key])),
            "auroc_hop2_range": [float(np.min([x["auroc_hop2"] for x in per_key])), float(np.max([x["auroc_hop2"] for x in per_key]))],
        }
        c4_res[pname] = summary
        print(
            f"  {pname:<10} q={q_bg:.4f} | mu_pl emp={summary['emp_mu_pl']:.6f} (th {theory_pl:.6f}) | "
            f"mu_bg emp={summary['emp_mu_bg']:.6f} (th {theory_bg:.6f}) | "
            f"AUROC c4={summary['auroc_c4_mean']:.4f}, 1-hop={summary['auroc_hop1_mean']:.4f}, 2-hop={summary['auroc_hop2_mean']:.4f}",
            flush=True,
        )
    print(f"  [4.2 elapsed: {time.perf_counter() - t_c:.1f}s]", flush=True)

    # --- 4.3 Combinadic-rank KS diagnosis (50 keys each, Ephemeral & Static) ---
    print(f"\n[4.3] Combinadic-rank KS diagnosis + column-permutation test (50 keys each, B={n_perms})...", flush=True)
    t_k = time.perf_counter()
    ks_res: dict[str, Any] = {}
    with ProcessPoolExecutor(max_workers=6) as pool:
        for pname, keys, n, m, L, k in (
            ("Ephemeral", keys_eph, 38_510, 154_040, 1_280, 88),
            ("Static", keys_sta, 45_494, 181_976, 1_536, 100),
        ):
            tasks = [(key["pk"]["H_cols"], key["mask"], n, key["seed"], n_perms) for key in keys]
            outs = list(pool.map(_ks_perm_worker, tasks))
            n_pl = L * k
            n_bg = m - n_pl
            var_iid = 0.25 * (1.0 / n_pl + 1.0 / n_bg)
            deltas = np.array([o["delta_half"] for o in outs], dtype=np.float64)
            var_emp = float(np.var(deltas, ddof=1))
            vif = var_emp / var_iid

            pos_signed = sum(1 for o in outs if o["signed_diff"] > 0)
            pos_mean = sum(1 for o in outs if o["mean_diff"] > 0)
            sign_p_ks = float(stats.binomtest(pos_signed, len(outs), 0.5, alternative="two-sided").pvalue)
            sign_p_mean = float(stats.binomtest(pos_mean, len(outs), 0.5, alternative="two-sided").pvalue)

            iid_lt01 = sum(1 for o in outs if o["p_iid"] < 0.01)
            iid_lt05 = sum(1 for o in outs if o["p_iid"] < 0.05)
            perm_lt01 = sum(1 for o in outs if o["p_perm"] < 0.01)
            perm_lt05 = sum(1 for o in outs if o["p_perm"] < 0.05)

            ks_res[pname] = {
                "n_keys": len(outs),
                "n_perms": n_perms,
                "pos_signed_D": pos_signed,
                "sign_p_D": sign_p_ks,
                "pos_mean_rank_diff": pos_mean,
                "sign_p_mean": sign_p_mean,
                "var_emp_half": var_emp,
                "var_iid_half": var_iid,
                "vif": vif,
                "iid_p_median": float(np.median([o["p_iid"] for o in outs])),
                "iid_lt_001": iid_lt01,
                "iid_lt_005": iid_lt05,
                "perm_p_median": float(np.median([o["p_perm"] for o in outs])),
                "perm_lt_001": perm_lt01,
                "perm_lt_005": perm_lt05,
            }
            print(
                f"  {pname:<10} | D+>D-: {pos_signed}/50 (p={sign_p_ks:.3f}) | mean_pl>bg: {pos_mean}/50 (p={sign_p_mean:.3f}) | "
                f"VIF={vif:.2f}x | i.i.d. p<0.01: {iid_lt01}/50 (med {ks_res[pname]['iid_p_median']:.3f}) | "
                f"Col-perm p<0.01: {perm_lt01}/50, p<0.05: {perm_lt05}/50 (med {ks_res[pname]['perm_p_median']:.3f})",
                flush=True,
            )
    print(f"  [4.3 elapsed: {time.perf_counter() - t_k:.1f}s]", flush=True)

    # --- 4.4 Sparsity and even-weight kernel check of M = V R_1 ---
    print("\n[4.4] Sparsity & even-weight kernel check of M = V R_1 + RM(3,5) weight-4 checks...", flush=True)
    t_m = time.perf_counter()
    m_res = [
        audit_M_kernel(keys_eph[:5], "Ephemeral", 88, 1_280, 128),
        audit_M_kernel(keys_sta[:5], "Static", 100, 1_536, 128),
        audit_M_kernel(keys_s256[:1], "Static256", 196, 3_840, 256),
    ]
    for r in m_res:
        print(
            f"  {r['preset']:<10} | density emp={r['emp_row_density']:.6f} vs th={r['theory_row_density']:.6f} | "
            f"100% even={r['all_rows_even_weight']} | u^T M in ker^L(P~): {r['uM_in_ker_Ptilde']} | "
            f"wt(u^T M) mean={r['uM_weight_mean']:.1f} (th {r['uM_weight_theory']:.1f}, min={r['uM_weight_min']}) | "
            f"log2 ambient coset={r['log2_ambient_coset_mean_w']:.1f} bits",
            flush=True,
        )
    print(f"  [4.4 elapsed: {time.perf_counter() - t_m:.1f}s]", flush=True)

    return {
        "hashimoto": hashimoto_res,
        "four_cycles": c4_res,
        "ks_diagnosis": ks_res,
        "m_kernel": m_res,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Phase 1 Revision Audit for Isograph")
    parser.add_argument(
        "--sections",
        nargs="+",
        type=int,
        default=[1, 2, 3, 4],
        help="Which sections to run (1, 2, 3, 4)",
    )
    parser.add_argument("--sd-timeout", type=int, default=45, help="Per-algorithm SDEstimator timeout (s)")
    parser.add_argument("--sat-timeout", type=float, default=30.0, help="CryptoMiniSat timeout per instance (s)")
    parser.add_argument("--ks-perms", type=int, default=199, help="Column permutations per key for KS test")
    parser.add_argument(
        "--json-out",
        type=str,
        default=str(REPO_ROOT / "experiments" / "revision_audit_results.json"),
        help="Output JSON path",
    )
    args = parser.parse_args()

    t_all = time.perf_counter()
    report: dict[str, Any] = {}

    cand_k100 = None
    if 1 in args.sections:
        report["section_1_ephemeral_sizing"] = run_section_1(timeout_s=args.sd_timeout)
        for row in report["section_1_ephemeral_sizing"]["rows"]:
            if row["k"] == 100:
                cand_k100 = row

    if 2 in args.sections:
        report["section_2_ffp_nk"] = run_section_2(cand_ephemeral_k100=cand_k100)

    if 3 in args.sections:
        report["section_3_clean_sat_ablation"] = run_section_3(time_limit=args.sat_timeout)

    if 4 in args.sections:
        report["section_4_graph_ks_kernel"] = run_section_4(n_perms=args.ks_perms)

    report["total_wall_clock_s"] = round(time.perf_counter() - t_all, 1)
    print(f"\nTotal wall-clock time: {report['total_wall_clock_s']:.1f}s", flush=True)

    if args.json_out:
        out_path = Path(args.json_out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2, default=str), encoding="utf-8")
        print(f"JSON written to {out_path}", flush=True)


if __name__ == "__main__":
    main()
