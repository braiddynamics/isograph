"""Hard sub-GV unique-cover SAT scaling and high-power paired (H, T) ablation.

Benchmark 1: Sub-GV unique-cover scaling ladder (c = 6, m = 2n, n = 36k, L = 1)
  - k in {4, 6, 8, 10, 12, 14}, 5 seeds/rung, time_limit = 45.0s
  - Families: Planted Isograph, Planted Unstructured Even Cover, Degree-Matched Null

Benchmark 2: Full-degree (c = 12, m = 4n) sub-GV unique-cover ladder (n = 180k, L = 1)
  - k in {4, 6, 8, 10}, 3 seeds/rung, time_limit = 60.0s
  - Plus planted-density comparison at k = 6 (L = 1 vs L = 20 on n = 1080, m = 4320)

Benchmark 3: High-power paired joint (H, T = R_1 P_tilde) vs (H, T_dense) ablation (d_msg = 24)
  - k in {6, 8, 10, 12}, c = 12, n = max(24, 3k), m = 4n, 12 matched seeds/rung, time_limit = 30.0s
  - Paired win/loss/tie counts and two-sided Wilcoxon / sign-test p-values

Run inside WSL Ubuntu with:
    /home/rfish/iso-audit-venv/bin/python -u /mnt/c/code/isograph/experiments/sub_gv_sat_audit.py
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import importlib.util
import json
import math
from pathlib import Path
import sys
import time
import types
from typing import Any

import numpy as np
import pycryptosat
from scipy.stats import binomtest, wilcoxon

from experiments.common import REPO_ROOT, RESULTS_DIR, write_result

# Load Isograph's exact graphs.py and pke.py without requiring optional reedsolo.
PYTHON_SRC = REPO_ROOT / "python" / "isograph"


def _load_isograph_modules() -> tuple[types.ModuleType, types.ModuleType]:
    if "isograph" not in sys.modules:
        pkg = types.ModuleType("isograph")
        pkg.__path__ = [str(PYTHON_SRC)]
        sys.modules["isograph"] = pkg
    if "isograph.codecs" not in sys.modules:
        cpk = types.ModuleType("isograph.codecs")
        cpk.__path__ = [str(PYTHON_SRC / "codecs")]
        sys.modules["isograph.codecs"] = cpk
    if "isograph.codecs.golay" not in sys.modules:
        golay_stub = types.ModuleType("isograph.codecs.golay")
        golay_stub.decode_payload = None
        golay_stub.encode_payload = None
        sys.modules["isograph.codecs.golay"] = golay_stub

    def _load(name: str, path: Path) -> types.ModuleType:
        if name in sys.modules:
            return sys.modules[name]
        spec = importlib.util.spec_from_file_location(name, path)
        assert spec is not None and spec.loader is not None
        mod = importlib.util.module_from_spec(spec)
        sys.modules[name] = mod
        spec.loader.exec_module(mod)
        return mod

    graphs_mod = _load("isograph.graphs", PYTHON_SRC / "graphs.py")
    pke_mod = _load("isograph.pke", PYTHON_SRC / "pke.py")
    return graphs_mod, pke_mod


_graphs_mod, _pke_mod = _load_isograph_modules()
fill_background_stubs = _graphs_mod.fill_background_stubs
init_column_budget = _graphs_mod.init_column_budget
minimum_background_rows = _graphs_mod.minimum_background_rows
expand_R1_sparse = _pke_mod.expand_R1_sparse
keygen_gf2 = _pke_mod.keygen_gf2
solve_underdetermined_gf2 = _pke_mod.solve_underdetermined_gf2


# ---------------------------------------------------------------------------
# Analytical Sub-GV Expectation & Graph Samplers
# ---------------------------------------------------------------------------
def _log2_comb(n: int, k: int) -> float:
    if not 0 <= k <= n:
        return -math.inf
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2.0)


def expected_accidental_covers(n: int, m: int, c: int, k: int) -> float:
    """Exact configuration-model expectation C(m,k)*C(n,3k/2)*C(c,2)^(3k/2) / C(3m,3k)."""
    p = (3 * k) // 2
    log2_e = (
        _log2_comb(m, k)
        + _log2_comb(n, p)
        + p * math.log2(math.comb(c, 2))
        - _log2_comb(3 * m, 3 * k)
    )
    return 2.0 ** log2_e


def sample_unstructured_even_cover_graph(
    n: int, m: int, d: int, k: int, L: int, seed: int
) -> tuple[np.ndarray, np.ndarray]:
    """Sample a (3, c)-regular graph with L unstructured weight-k even covers."""
    rng = np.random.default_rng(seed)
    rem_deg = init_column_budget(n, m, d, rng)
    perm_rows = rng.permutation(m)
    V_rows = np.array([perm_rows[i * k : (i + 1) * k] for i in range(L)], dtype=np.int32)
    bg_rows = perm_rows[L * k :]
    H_cols = np.zeros((m, d), dtype=np.int32)
    H_vals = np.ones((m, d), dtype=np.uint8)
    p = (k * d) // 2

    for i in range(L):
        S = V_rows[i]
        eligible = np.where(rem_deg >= 2)[0]
        probs = rem_deg[eligible].astype(np.float64)
        probs /= probs.sum()
        chosen_cols = rng.choice(eligible, size=p, replace=False, p=probs)
        rem_deg[chosen_cols] -= 2

        stubs = np.repeat(chosen_cols.astype(np.int32), 2)
        for _ in range(64):
            rng.shuffle(stubs)
            block = stubs.reshape(k, d).copy()
            ok = True
            for r in range(k):
                tries = 0
                while len(set(block[r].tolist())) < d and tries < 200:
                    tries += 1
                    seen = set()
                    dup_j = 0
                    for j, c_val in enumerate(block[r]):
                        if int(c_val) in seen:
                            dup_j = j
                            break
                        seen.add(int(c_val))
                    c_dup = int(block[r, dup_j])
                    r2 = int(rng.integers(0, k))
                    if r2 == r:
                        continue
                    j2 = int(rng.integers(0, d))
                    c2 = int(block[r2, j2])
                    if c2 not in block[r] and c_dup not in block[r2]:
                        block[r, dup_j] = c2
                        block[r2, j2] = c_dup
                if len(set(block[r].tolist())) < d:
                    ok = False
                    break
            if ok:
                H_cols[S] = block
                break
        else:
            raise RuntimeError(f"Failed to form simple unstructured even cover block at k={k}")

    fill_background_stubs(bg_rows, rem_deg, d, rng, H_cols, H_vals)
    return H_cols, V_rows


# ---------------------------------------------------------------------------
# Bidirectional Sinz Exact-Weight Counter & CryptoMiniSat Worker
# ---------------------------------------------------------------------------
def _add_exact_weight_sinz(solver: pycryptosat.Solver, m: int, k: int) -> None:
    """Encode sum_{i=1..m} v_i == k using a bidirectional Sinz sequential counter."""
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
    """Worker: encode v H = 0 (+ optional extra XORs) and |v| = k, solve via CryptoMiniSat."""
    H_cols: np.ndarray = task["H_cols"]
    n: int = task["n"]
    k: int = task["k"]
    V_rows: np.ndarray | None = task["V_rows"]
    target_block_idx: int | None = task.get("target_block_idx")
    extra_xors: list[tuple[list[int], bool]] = task.get("extra_xors", [])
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
        assert len(supp) == k, f"SAT model weight {len(supp)} != {k}"
        parity = np.bincount(H_cols[supp].ravel(), minlength=n) & 1
        assert int(parity.sum()) == 0, "SAT model failed v H == 0 verification"

        planted_hit = False
        target_hit = False
        if V_rows is not None:
            supp_set = frozenset(supp)
            for b_idx, row_block in enumerate(V_rows):
                if supp_set == frozenset(int(x) for x in row_block):
                    planted_hit = True
                    if target_block_idx is not None and b_idx == target_block_idx:
                        target_hit = True
                    break
        return {
            "status": "SAT",
            "elapsed": elapsed,
            "planted_hit": planted_hit,
            "target_hit": target_hit,
        }
    if sat is False:
        return {"status": "UNSAT", "elapsed": elapsed, "planted_hit": False, "target_hit": False}
    return {"status": "TIMEOUT", "elapsed": time_limit, "planted_hit": False, "target_hit": False}


def _summarize_outcomes(outs: list[dict[str, Any]], time_limit: float) -> dict[str, Any]:
    n_sat = sum(1 for o in outs if o["status"] == "SAT")
    n_unsat = sum(1 for o in outs if o["status"] == "UNSAT")
    n_to = sum(1 for o in outs if o["status"] == "TIMEOUT")
    n_pl = sum(1 for o in outs if o["planted_hit"])
    n_tgt = sum(1 for o in outs if o["target_hit"])
    censored = [min(o["elapsed"], time_limit) if o["status"] == "TIMEOUT" else o["elapsed"] for o in outs]
    solved_t = [o["elapsed"] for o in outs if o["status"] in ("SAT", "UNSAT")]
    q25, q50, q75 = np.percentile(censored, [25, 50, 75])
    return {
        "trials": len(outs),
        "sat": n_sat,
        "unsat": n_unsat,
        "timeout": n_to,
        "planted_hits": n_pl,
        "target_hits": n_tgt,
        "median_s": float(q50),
        "iqr_s": float(q75 - q25),
        "mean_s": float(np.mean(censored)),
        "solved_median_s": float(np.median(solved_t)) if solved_t else None,
        "raw_times": censored,
        "raw_statuses": [o["status"] for o in outs],
    }


def _fit_exp_slope(ks: list[int], med_times: list[float]) -> float | None:
    pts = [(k, math.log2(t)) for k, t in zip(ks, med_times) if t > 1e-4]
    if len(pts) < 2:
        return None
    xs = np.array([p[0] for p in pts], dtype=np.float64)
    ys = np.array([p[1] for p in pts], dtype=np.float64)
    slope, _ = np.polyfit(xs, ys, 1)
    return float(slope)


def _fmt_rung(st: dict[str, Any], show_planted: bool) -> str:
    tag = f"{st['sat']}/{st['unsat']}/{st['timeout']}"
    if show_planted:
        return f"{tag} pl={st['planted_hits']}/{st['trials']} med={st['median_s']:5.2f}s (IQR {st['iqr_s']:4.2f})"
    return f"{tag} med={st['median_s']:5.2f}s (IQR {st['iqr_s']:4.2f})"


# ---------------------------------------------------------------------------
# Benchmark 1: Sub-GV Unique-Cover Scaling Ladder (c = 6, m = 2n, n = 36k)
# ---------------------------------------------------------------------------
def run_benchmark_1(time_limit: float = 45.0) -> dict[str, Any]:
    print("=" * 124)
    print(f"BENCHMARK 1: Sub-GV Unique-Cover Scaling Ladder (c=6, m=2n, n=36k, L=1, 5 seeds/rung, time_limit={time_limit:.1f}s)")
    print("=" * 124)
    print(
        f"{'k':>2} {'n':>4} {'m':>4} {'E[N_k]':>10} | "
        f"{'Planted Iso (S/U/T, pl, med, IQR)':<34} | "
        f"{'Unstruct EC (S/U/T, pl, med, IQR)':<34} | "
        f"{'Null Ctrl (S/U/T, med, IQR)':<28}"
    )
    print("-" * 124, flush=True)

    t0 = time.perf_counter()
    k_values = [4, 6, 8, 10, 12, 14]
    n_seeds = 5
    rows = []
    consec_zero_planted = 0

    with ProcessPoolExecutor(max_workers=n_seeds) as pool:
        for k in k_values:
            c = 6
            n = 36 * k
            m = 72 * k
            L = 1
            e_nk = expected_accidental_covers(n, m, c, k)
            girth = 6 if k >= 14 else 0

            fam_stats: dict[str, dict[str, Any]] = {}
            for fam in ("planted", "unstruct", "null"):
                tasks = []
                for s_idx in range(n_seeds):
                    seed = 11_000 + k * 53 + s_idx
                    if fam == "planted":
                        pk, sk = keygen_gf2(
                            n, m, 3, k, L,
                            mode="matched_bethe_gf2",
                            min_host_girth=girth,
                            seed=seed,
                            compress_u=False,
                        )
                        H_cols, V_rows = pk["H_cols"], sk["V_rows"]
                    elif fam == "unstruct":
                        H_cols, V_rows = sample_unstructured_even_cover_graph(n, m, 3, k, L, seed)
                    else:
                        pk_nu, _ = keygen_gf2(
                            n, m, 3, k, L,
                            mode="null_control",
                            seed=seed + 90_000,
                            compress_u=False,
                        )
                        H_cols, V_rows = pk_nu["H_cols"], None
                    tasks.append({
                        "H_cols": H_cols, "n": n, "k": k, "V_rows": V_rows,
                        "time_limit": time_limit,
                    })
                outs = list(pool.map(_solve_one_xorsat_task, tasks))
                fam_stats[fam] = _summarize_outcomes(outs, time_limit)

            print(
                f"{k:>2} {n:>4} {m:>4} {e_nk:>10.2e} | "
                f"{_fmt_rung(fam_stats['planted'], True):<34} | "
                f"{_fmt_rung(fam_stats['unstruct'], True):<34} | "
                f"{_fmt_rung(fam_stats['null'], False):<28}",
                flush=True,
            )
            rows.append({"k": k, "n": n, "m": m, "L": L, "E_Nk": e_nk, **fam_stats})

            if fam_stats["planted"]["sat"] == 0:
                consec_zero_planted += 1
            else:
                consec_zero_planted = 0
            if consec_zero_planted >= 2:
                print(f"  -> Early-stopping Benchmark 1 after 2 consecutive 0/{n_seeds} planted rungs (at k={k}).", flush=True)
                break

    slopes = {}
    for fam in ("planted", "unstruct", "null"):
        ks_s = [r["k"] for r in rows if r[fam]["timeout"] < r[fam]["trials"]]
        ts_s = [r[fam]["median_s"] for r in rows if r[fam]["timeout"] < r[fam]["trials"]]
        slopes[fam] = _fit_exp_slope(ks_s, ts_s)

    print(
        f"  -> Fitted sub-GV log2(median_s)/k slopes (c=6): "
        f"Planted={slopes['planted']} | Unstruct={slopes['unstruct']} | Null={slopes['null']}",
        flush=True,
    )
    print(f"Benchmark 1 elapsed: {time.perf_counter() - t0:.1f}s\n", flush=True)
    return {"rows": rows, "slopes_log2_per_k": slopes}


# ---------------------------------------------------------------------------
# Benchmark 2: Full-Degree (c = 12, m = 4n) Sub-GV Ladder (n = 180k)
# ---------------------------------------------------------------------------
def run_benchmark_2(time_limit: float = 60.0) -> dict[str, Any]:
    print("=" * 124)
    print(f"BENCHMARK 2: Full-Degree Sub-GV Ladder (c=12, m=4n, n=180k, L=1 & density check, 3 seeds/rung, time_limit={time_limit:.1f}s)")
    print("=" * 124)
    print(
        f"{'k':>2} {'n':>4} {'m':>4} {'L':>2} {'E[N_k]':>10} | "
        f"{'Planted Iso (S/U/T, pl, med, IQR)':<34} | "
        f"{'Unstruct EC (S/U/T, pl, med, IQR)':<34} | "
        f"{'Null Ctrl (S/U/T, med, IQR)':<26}"
    )
    print("-" * 124, flush=True)

    t0 = time.perf_counter()
    n_seeds = 3
    rows = []
    consec_zero = 0

    with ProcessPoolExecutor(max_workers=n_seeds) as pool:
        for k in (4, 6, 8, 10):
            c = 12
            n = 180 * k
            m = 720 * k
            L = 1
            e_nk = expected_accidental_covers(n, m, c, k)

            fam_stats: dict[str, dict[str, Any]] = {}
            for fam in ("planted", "unstruct", "null"):
                tasks = []
                for s_idx in range(n_seeds):
                    seed = 22_000 + k * 71 + s_idx
                    if fam == "planted":
                        pk, sk = keygen_gf2(
                            n, m, 3, k, L,
                            mode="matched_bethe_gf2",
                            min_host_girth=0,
                            seed=seed,
                            compress_u=False,
                        )
                        H_cols, V_rows = pk["H_cols"], sk["V_rows"]
                    elif fam == "unstruct":
                        H_cols, V_rows = sample_unstructured_even_cover_graph(n, m, 3, k, L, seed)
                    else:
                        pk_nu, _ = keygen_gf2(
                            n, m, 3, k, L,
                            mode="null_control",
                            seed=seed + 90_000,
                            compress_u=False,
                        )
                        H_cols, V_rows = pk_nu["H_cols"], None
                    tasks.append({
                        "H_cols": H_cols, "n": n, "k": k, "V_rows": V_rows,
                        "time_limit": time_limit,
                    })
                outs = list(pool.map(_solve_one_xorsat_task, tasks))
                fam_stats[fam] = _summarize_outcomes(outs, time_limit)

            print(
                f"{k:>2} {n:>4} {m:>4} {L:>2} {e_nk:>10.2e} | "
                f"{_fmt_rung(fam_stats['planted'], True):<34} | "
                f"{_fmt_rung(fam_stats['unstruct'], True):<34} | "
                f"{_fmt_rung(fam_stats['null'], False):<26}",
                flush=True,
            )
            rows.append({"k": k, "n": n, "m": m, "L": L, "E_Nk": e_nk, **fam_stats})

            if fam_stats["planted"]["sat"] == 0:
                consec_zero += 1
            else:
                consec_zero = 0
            if consec_zero >= 2:
                print(f"  -> Early-stopping Benchmark 2 ladder after 2 consecutive 0/{n_seeds} planted rungs (at k={k}).", flush=True)
                break

        # Planted-density comparison at k = 6: L = 20 on n = 1080, m = 4320
        k_d, n_d, m_d, L_d = 6, 1080, 4320, 20
        e_nk_d = expected_accidental_covers(n_d, m_d, 12, k_d)
        dens_stats: dict[str, dict[str, Any]] = {}
        for fam in ("planted", "unstruct"):
            tasks = []
            for s_idx in range(n_seeds):
                seed = 29_000 + s_idx
                if fam == "planted":
                    pk, sk = keygen_gf2(
                        n_d, m_d, 3, k_d, L_d,
                        mode="matched_bethe_gf2",
                        min_host_girth=0,
                        seed=seed,
                        compress_u=False,
                    )
                    H_cols, V_rows = pk["H_cols"], sk["V_rows"]
                else:
                    H_cols, V_rows = sample_unstructured_even_cover_graph(n_d, m_d, 3, k_d, L_d, seed)
                tasks.append({
                    "H_cols": H_cols, "n": n_d, "k": k_d, "V_rows": V_rows,
                    "time_limit": time_limit,
                })
            outs = list(pool.map(_solve_one_xorsat_task, tasks))
            dens_stats[fam] = _summarize_outcomes(outs, time_limit)

        print(
            f"{k_d:>2} {n_d:>4} {m_d:>4} {L_d:>2} {e_nk_d:>10.2e} | "
            f"{_fmt_rung(dens_stats['planted'], True):<34} | "
            f"{_fmt_rung(dens_stats['unstruct'], True):<34} | "
            f"{'(density ctrl: L=20)':<26}",
            flush=True,
        )

    print(f"Benchmark 2 elapsed: {time.perf_counter() - t0:.1f}s\n", flush=True)
    return {"rows": rows, "density_k6_L20": dens_stats}


# ---------------------------------------------------------------------------
# Benchmark 3: High-Power Paired Joint (H, T) Ablation (d_msg = 24, 12 seeds)
# ---------------------------------------------------------------------------
def _paired_test(t_sparse: list[float], t_dense: list[float]) -> dict[str, Any]:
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
        res = wilcoxon(nz, alternative="two-sided", zero_method="wilcox")
        p_val = float(res.pvalue)
        test_name = "wilcoxon"
    except Exception:  # noqa: BLE001
        p_val = float(binomtest(sp_wins, sp_wins + dn_wins, 0.5, alternative="two-sided").pvalue)
        test_name = "sign"
    return {"sp_wins": sp_wins, "dn_wins": dn_wins, "ties": ties, "test": test_name, "p_value": p_val}


def run_benchmark_3(time_limit: float = 30.0) -> dict[str, Any]:
    print("=" * 124)
    print(f"BENCHMARK 3: High-Power Paired Joint (H, T=R1*P~) vs (H, T_dense) Ablation (d_msg=24, 12 seeds/rung, time_limit={time_limit:.1f}s)")
    print("=" * 124)
    print(
        f"{'k':>2} {'n':>3} {'m':>3} {'L':>2} | "
        f"{'H+T_sparse (S/U/T, V0, med/unc, mean)':<38} | "
        f"{'H+T_dense  (S/U/T, V0, med/unc, mean)':<38} | "
        f"{'Paired W/L/T & p-val':<24}"
    )
    print("-" * 124, flush=True)

    t0 = time.perf_counter()
    d_msg = 24
    n_seeds = 12
    rows = []

    with ProcessPoolExecutor(max_workers=6) as pool:
        for k in (6, 8, 10, 12):
            c = 12
            n = max(24, 3 * k)
            m = 4 * n
            min_bg = minimum_background_rows(n, m, 3)
            L = max(1, min(int(math.floor(0.70 * m / k)), (m - min_bg) // k))
            t_cols = 2 * L

            tasks_sparse = []
            tasks_dense = []
            for s_idx in range(n_seeds):
                seed = 33_000 + k * 97 + s_idx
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
                G_small = rng.integers(0, 2, size=(L, d_msg), dtype=np.uint8)

                T_sparse = None
                for _ in range(32):
                    r_seed = rng.bytes(32)
                    r1_sup = expand_R1_sparse(r_seed, m, t_cols, d1=6)
                    VR1 = np.zeros((L, t_cols), dtype=np.uint8)
                    for b_idx, r_idxs in enumerate(V_rows):
                        for r in r_idxs:
                            VR1[b_idx, r1_sup[r]] ^= 1
                    P_tilde = solve_underdetermined_gf2(VR1, G_small, rng)
                    if P_tilde is not None:
                        T_sparse = np.zeros((m, d_msg), dtype=np.uint8)
                        for slot in range(6):
                            T_sparse ^= P_tilde[r1_sup[:, slot]]
                        assert np.array_equal((V_mat.astype(int) @ T_sparse.astype(int)) & 1, G_small)
                        break
                assert T_sparse is not None, f"Failed to sample full-rank VR1 at k={k}"

                T_dense = solve_underdetermined_gf2(V_mat, G_small, rng)
                assert T_dense is not None
                assert np.array_equal((V_mat.astype(int) @ T_dense.astype(int)) & 1, G_small)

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

            outs_sp = list(pool.map(_solve_one_xorsat_task, tasks_sparse))
            outs_dn = list(pool.map(_solve_one_xorsat_task, tasks_dense))
            st_sp = _summarize_outcomes(outs_sp, time_limit)
            st_dn = _summarize_outcomes(outs_dn, time_limit)
            paired = _paired_test(st_sp["raw_times"], st_dn["raw_times"])

            def fmt_b3(st: dict[str, Any]) -> str:
                unc = f"{st['solved_median_s']:.2f}" if st["solved_median_s"] is not None else "—"
                return (
                    f"{st['sat']:>2}/{st['unsat']}/{st['timeout']:<2} V0={st['target_hits']:>2}/{n_seeds} "
                    f"m={st['median_s']:5.2f}/{unc:<5} mu={st['mean_s']:5.2f}"
                )

            p_str = f"{paired['sp_wins']}W/{paired['dn_wins']}L/{paired['ties']}T p={paired['p_value']:.3f} ({paired['test'][:4]})"
            print(
                f"{k:>2} {n:>3} {m:>3} {L:>2} | "
                f"{fmt_b3(st_sp):<38} | "
                f"{fmt_b3(st_dn):<38} | "
                f"{p_str:<24}",
                flush=True,
            )
            rows.append({"k": k, "n": n, "m": m, "L": L, "sparse": st_sp, "dense": st_dn, "paired": paired})

            if st_sp["sat"] == 0 and st_dn["sat"] == 0:
                print(f"  -> Early-stopping Benchmark 3 after 0/{n_seeds} solves in both modes (at k={k}).", flush=True)
                break

    print(f"Benchmark 3 elapsed: {time.perf_counter() - t0:.1f}s\n", flush=True)
    return {"rows": rows}


def main() -> None:
    parser = argparse.ArgumentParser(description="Hard sub-GV SAT scaling and paired (H, T) ablation")
    parser.add_argument(
        "--out",
        "--json-out",
        dest="out",
        type=str,
        default=str(RESULTS_DIR / "xorsat_ablation.json"),
        help="Canonical JSON output path",
    )
    parser.add_argument("--require-clean", action="store_true")
    args = parser.parse_args()

    t_all = time.perf_counter()
    report = {
        "benchmark_1_subgv_c6": run_benchmark_1(time_limit=45.0),
        "benchmark_2_subgv_c12": run_benchmark_2(time_limit=60.0),
        "benchmark_3_paired_HT": run_benchmark_3(time_limit=30.0),
        "wall_clock_s": round(time.perf_counter() - t_all, 1),
    }
    print(f"Total Track 3B wall-clock time: {report['wall_clock_s']:.1f}s", flush=True)

    out_path = write_result(
        "xorsat_ablation",
        report,
        out_path=Path(args.out),
        require_clean=args.require_clean,
    )
    print(f"JSON report written to {out_path}")


if __name__ == "__main__":
    main()
