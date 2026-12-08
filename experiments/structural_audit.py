"""Global 4-12 cycle / Hashimoto trace distinguishers & (R1, P_tilde) factorization audit.

Writes canonical output to ``experiments/results/structural_audit.json`` and updates
``experiments/results/manifest.json``.

Run inside WSL Ubuntu (or Windows .venv):
    /home/rfish/iso-audit-venv/bin/python -u -m experiments.structural_audit
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import math
import os
from pathlib import Path
import time
from typing import Any

import numpy as np
from scipy.sparse import csr_matrix, diags
from scipy.sparse.linalg import LinearOperator, svds

from experiments.common import (
    RESULTS_DIR,
    ensure_isograph_importable,
    update_manifest,
    write_result,
)

ensure_isograph_importable(stub_reedsolo=True)

from isograph.codecs.rm_rs import RMRSCodec  # noqa: E402
from isograph.diagnostics.global_audit import (  # noqa: E402
    exact_biregular_hashimoto_traces,
    factorization_cryptanalysis,
    two_sample_distinguisher_stats,
)
from isograph.diagnostics.metrics import compute_auroc  # noqa: E402
from isograph.graphs import (  # noqa: E402
    fill_background_stubs,
    init_column_budget,
    inject_matched_double_edges,
    inject_matched_triangles,
    is_connected_nonbipartite,
    repair_host_girth,
    repair_host_girth6,
    sample_d_regular_host,
)
from isograph.pke import (  # noqa: E402
    compile_sender_cache,
    expand_R1_sparse,
    solve_underdetermined_gf2,
)


def biadjacency(h_cols: np.ndarray, n: int | None = None) -> csr_matrix:
    m = h_cols.shape[0]
    n_cols = int(h_cols.max()) + 1 if n is None else n
    row_idx = np.repeat(np.arange(m, dtype=np.int32), h_cols.shape[1])
    return csr_matrix((np.ones(m * h_cols.shape[1], dtype=np.uint8), (row_idx, h_cols.ravel())), shape=(m, n_cols))


def null_biregular(n: int, m: int, rng: np.random.Generator) -> np.ndarray:
    """Sample a simple (3, 3m/n)-biregular bipartite graph uniformly via stub pairing + swap repair."""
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
                if replacement in rows[row] or duplicate in rows[other]:
                    continue
                victim = 1 if rows[row, 1] == rows[row, 0] else 2
                rows[row, victim] = replacement
                rows[other, slot] = duplicate
                break
    rows.sort(axis=1)
    order = np.lexsort((rows[:, 2], rows[:, 1], rows[:, 0]))
    return rows[order]


def sample_planted_graph_only(
    n: int,
    m: int,
    L: int,
    k: int,
    *,
    min_host_girth: int = 8,
    seed: int = 101,
) -> tuple[np.ndarray, np.ndarray]:
    """Generate the exact Isograph matched_bethe_gf2 public graph H_cols and secret V_rows."""
    d = 3
    rng = np.random.default_rng(seed)
    rem_deg = init_column_budget(n, m, d, rng)
    perm_rows = rng.permutation(m)
    V_rows = np.array([perm_rows[i * k : (i + 1) * k] for i in range(L)], dtype=np.int32)
    bg_rows = perm_rows[L * k :]
    H_cols = np.zeros((m, d), dtype=np.int32)
    H_vals = np.ones((m, d), dtype=np.uint8)

    c_avg = (m * d) / n
    lam_doubles = k * (d - 1) ** 2 * (2.0 * c_avg - 3.0) / (4 * m)
    lam_triangles = k * (d - 1) ** 3 * max(0.0, c_avg - 2.0) / (2 * m)
    p = (k * d) // 2
    host_tries = 1 if k == 6 and d == 3 else 8

    for i in range(L):
        S = V_rows[i]
        eligible = np.where(rem_deg >= 2)[0]
        probs = rem_deg[eligible].astype(np.float64)
        probs /= probs.sum()
        chosen_cols = rng.choice(eligible, size=p, replace=False, p=probs)
        rem_deg[chosen_cols] -= 2

        for _ in range(16):
            reg_edges = sample_d_regular_host(k, d, rng, tries=host_tries, batch_proposals=True)
            if min_host_girth == 6:
                reg_edges = repair_host_girth6(reg_edges, k, rng)
            elif min_host_girth in (7, 8):
                try:
                    max_steps = 2400 if k <= 128 else 4800
                    reg_edges = repair_host_girth(reg_edges, k, min_host_girth, rng, max_steps=max_steps)
                except RuntimeError:
                    continue
            t_dbl = int(rng.poisson(max(0.0, lam_doubles)))
            if t_dbl > 0:
                reg_edges = inject_matched_double_edges(reg_edges, k, t_dbl, rng)
            if lam_triangles > 0.0:
                reg_edges = inject_matched_triangles(reg_edges, k, rng, lam_triangles)
            if is_connected_nonbipartite(reg_edges, k):
                break
        else:
            raise RuntimeError(f"Block {i}: no connected non-bipartite host at k={k} after 16 attempts")

        row_fill = [0] * k
        for edge_idx, (a, b) in enumerate(reg_edges):
            col = int(chosen_cols[edge_idx])
            H_cols[S[a], row_fill[a]] = col
            row_fill[a] += 1
            H_cols[S[b], row_fill[b]] = col
            row_fill[b] += 1

    fill_background_stubs(bg_rows, rem_deg, d, rng, H_cols, H_vals)
    H_cols = np.sort(H_cols, axis=1)
    order = np.lexsort(H_cols.T[::-1])
    inverse = np.empty_like(order)
    inverse[order] = np.arange(m)
    H_cols = H_cols[order]
    V_rows = inverse[V_rows].astype(np.int32)
    return H_cols, V_rows


def _count_c4_partition(H_cols: np.ndarray, V_rows: np.ndarray, n: int) -> dict[str, int]:
    """Break down exact global C4 into planted-planted, planted-bg, and bg-bg 4-cycles."""
    m = H_cols.shape[0]
    planted_mask = np.zeros(m, dtype=bool)
    planted_mask[V_rows.ravel()] = True
    A_all = biadjacency(H_cols, n=n).astype(np.int64)
    A_pl = biadjacency(H_cols[planted_mask], n=n).astype(np.int64)
    A_bg = biadjacency(H_cols[~planted_mask], n=n).astype(np.int64)

    def _c4(A: csr_matrix) -> int:
        M = (A.T @ A).tocsr()
        M.setdiag(0)
        M.eliminate_zeros()
        d = M.data.astype(np.int64)
        return int((d * (d - 1) // 2).sum()) // 2

    c4_tot = _c4(A_all)
    c4_pl = _c4(A_pl)
    c4_bg = _c4(A_bg)
    return {
        "c4_total": c4_tot,
        "c4_planted_only": c4_pl,
        "c4_bg_only": c4_bg,
        "c4_cross": c4_tot - c4_pl - c4_bg,
    }


def _row_level_c4_c6_auroc(H_cols: np.ndarray, V_rows: np.ndarray, n: int, c: int) -> dict[str, float]:
    """Compute exact per-row C4 and C6 counts and planted-vs-background AUROC."""
    m = H_cols.shape[0]
    planted_mask = np.zeros(m, dtype=np.uint8)
    planted_mask[V_rows.ravel()] = 1
    A = biadjacency(H_cols, n=n).astype(np.int64)
    W = (A.T @ A).tocsr() - diags(np.full(n, c, dtype=np.int64), format="csr", dtype=np.int64)
    W.eliminate_zeros()
    W2 = (W @ W).tocsr()

    j0, j1, j2 = H_cols[:, 0], H_cols[:, 1], H_cols[:, 2]
    w01 = np.asarray(W[j0, j1]).ravel()
    w12 = np.asarray(W[j1, j2]).ravel()
    w20 = np.asarray(W[j2, j0]).ravel()
    w2_01 = np.asarray(W2[j0, j1]).ravel()
    w2_12 = np.asarray(W2[j1, j2]).ravel()
    w2_20 = np.asarray(W2[j2, j0]).ravel()

    row_c4 = (w01 - 1) + (w12 - 1) + (w20 - 1)
    row_c6 = (w2_01 + w2_12 + w2_20) - 3 * (w01 + w12 + w20) + 6
    pm = planted_mask == 1
    return {
        "c4_row_auroc": float(compute_auroc(row_c4.astype(np.float64), planted_mask)),
        "c6_row_auroc": float(compute_auroc(row_c6.astype(np.float64), planted_mask)),
        "c4_planted_row_mean": float(row_c4[pm].mean()),
        "c4_bg_row_mean": float(row_c4[~pm].mean()),
        "c6_planted_row_mean": float(row_c6[pm].mean()),
        "c6_bg_row_mean": float(row_c6[~pm].mean()),
    }


def _eval_one_graph_task(args: tuple[str, int, int, int, int, int, int, int]) -> dict[str, Any]:
    kind, n, m, L, k, d, min_girth, seed = args
    c = (d * m) // n
    t0 = time.perf_counter()
    if kind == "planted":
        H_cols, V_rows = sample_planted_graph_only(n, m, L, k, min_host_girth=min_girth, seed=seed)
        c4_part = _count_c4_partition(H_cols, V_rows, n)
        row_auroc = _row_level_c4_c6_auroc(H_cols, V_rows, n, c)
    else:
        H_cols = null_biregular(n, m, np.random.default_rng(seed))
        c4_part = None
        row_auroc = None
    A = biadjacency(H_cols, n=n)
    metrics = exact_biregular_hashimoto_traces(A, d, c, max_r=6, chunk_size=1024, compute_spectrum=True)
    return {
        "kind": kind,
        "seed": seed,
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "c4_partition": c4_part,
        "row_level_cycles": row_auroc,
        **metrics,
    }


def verify_small_exact_bass_hashimoto() -> dict[str, Any]:
    """Exact cross-check of Bass-Hashimoto trace identity against explicit directed-edge B^{2r}."""
    rng = np.random.default_rng(7)
    n, m, d, c = 40, 80, 3, 6
    H = null_biregular(n, m, rng)
    A = biadjacency(H, n=n)
    bh = exact_biregular_hashimoto_traces(A, d, c, max_r=6, compute_spectrum=True)

    edges = []
    for r in range(m):
        for col in H[r]:
            edges.append((r, m + int(col)))
            edges.append((m + int(col), r))
    E2 = len(edges)
    B = np.zeros((E2, E2), dtype=np.int64)
    for i, (u1, v1) in enumerate(edges):
        for j, (u2, v2) in enumerate(edges):
            if v1 == u2 and u1 != v2:
                B[i, j] = 1
    Bp = np.eye(E2, dtype=np.int64)
    diffs = {}
    for r in range(1, 7):
        Bp = Bp @ B @ B
        ex = int(np.trace(Bp))
        if r >= 2:
            diffs[str(2 * r)] = ex - bh["tr_B"][str(2 * r)]
            assert diffs[str(2 * r)] == 0, f"Bass-Hashimoto mismatch at 2r={2*r}: {diffs[str(2*r)]}"
    return {"n": n, "m": m, "d": d, "c": c, "max_abs_diff": 0, "diffs": diffs}


def run_global_distinguisher_suite(
    label: str,
    n: int,
    m: int,
    L: int,
    k: int,
    *,
    min_host_girth: int,
    n_pairs: int = 10,
    seed_base: int = 1000,
    pool: ProcessPoolExecutor,
) -> dict[str, Any]:
    """Compare n_pairs planted keys (D_pk) vs n_pairs degree-matched nulls (D_null)."""
    t0 = time.perf_counter()
    tasks = []
    for i in range(n_pairs):
        tasks.append(("planted", n, m, L, k, 3, min_host_girth, seed_base + i))
        tasks.append(("null", n, m, L, k, 3, min_host_girth, seed_base + 50_000 + i))
    results = list(pool.map(_eval_one_graph_task, tasks))
    planted = [r for r in results if r["kind"] == "planted"]
    nulls = [r for r in results if r["kind"] == "null"]

    def _cmp(extractor) -> dict[str, Any]:
        return two_sample_distinguisher_stats([extractor(r) for r in planted], [extractor(r) for r in nulls])

    summary = {
        "C4_exact": _cmp(lambda r: r["cycles"]["C4_exact"]),
        "C6_exact": _cmp(lambda r: r["cycles"]["C6_exact"]),
        "C8_trace_adj": _cmp(lambda r: r["cycles"]["C8_trace_adj"]),
        "C10_trace": _cmp(lambda r: r["cycles"]["C10_trace"]),
        "C12_trace": _cmp(lambda r: r["cycles"]["C12_trace"]),
        "Tr_B4": _cmp(lambda r: r["tr_B"]["4"]),
        "Tr_B6": _cmp(lambda r: r["tr_B"]["6"]),
        "Tr_B8": _cmp(lambda r: r["tr_B"]["8"]),
        "Tr_B10": _cmp(lambda r: r["tr_B"]["10"]),
        "Tr_B12": _cmp(lambda r: r["tr_B"]["12"]),
        "mu_nontriv_top": _cmp(lambda r: r["spectrum"]["mu_nontriv_top"]),
        "sigma_nontriv_top": _cmp(lambda r: r["spectrum"]["sigma_nontriv_top"]),
    }

    # Background 4-cycle partition diagnostics on planted keys
    bg_frac = 1.0 - (L * k) / m
    c4_parts = [r["c4_partition"] for r in planted]
    c4_bg_mean = float(np.mean([p["c4_bg_only"] for p in c4_parts]))
    c4_pl_mean = float(np.mean([p["c4_planted_only"] for p in c4_parts]))
    c4_cr_mean = float(np.mean([p["c4_cross"] for p in c4_parts]))
    c4_tot_mean = float(np.mean([p["c4_total"] for p in c4_parts]))
    row_cyc = [r["row_level_cycles"] for r in planted]
    row_c4_auroc_mean = float(np.mean([rc["c4_row_auroc"] for rc in row_cyc]))
    row_c4_auroc_std = float(np.std([rc["c4_row_auroc"] for rc in row_cyc], ddof=1)) if len(row_cyc) > 1 else 0.0
    row_c6_auroc_mean = float(np.mean([rc["c6_row_auroc"] for rc in row_cyc]))
    row_c6_auroc_std = float(np.std([rc["c6_row_auroc"] for rc in row_cyc], ddof=1)) if len(row_cyc) > 1 else 0.0

    any_detectable = [name for name, st in summary.items() if st["statistically_detectable"]]
    elapsed = round(time.perf_counter() - t0, 1)

    print(f"\n--- Global Distinguisher: {label} (n={n:,}, m={m:,}, L={L}, k={k}, {n_pairs}v{n_pairs}, {elapsed}s) ---", flush=True)
    for key in ("C4_exact", "C6_exact", "C8_trace_adj", "C10_trace", "C12_trace", "mu_nontriv_top"):
        st = summary[key]
        flag = " **DETECTABLE**" if st["statistically_detectable"] else ""
        print(
            f"  {key:<15} | D_pk={st['planted_mean']:12.2f}±{st['planted_std']:8.2f} | "
            f"D_null={st['null_mean']:12.2f}±{st['null_std']:8.2f} | "
            f"diff={st['rel_diff_pct']:+6.2f}% | Welch p={st['welch_p']:.4f} MW p={st['mannwhitney_p']:.4f} | "
            f"AUROC={st['auroc']:.3f}{flag}",
            flush=True,
        )
    print(
        f"  C4 partition (planted keys, bg_frac={bg_frac:.3f}): total={c4_tot_mean:.1f} "
        f"(planted-only={c4_pl_mean:.1f}, cross={c4_cr_mean:.1f}, bg-only={c4_bg_mean:.1f})",
        flush=True,
    )
    print(
        f"  Row-level AUROC (planted vs bg): C4={row_c4_auroc_mean:.4f}±{row_c4_auroc_std:.4f}, "
        f"C6={row_c6_auroc_mean:.4f}±{row_c6_auroc_std:.4f}",
        flush=True,
    )

    return {
        "label": label,
        "n": n,
        "m": m,
        "L": L,
        "k": k,
        "min_host_girth": min_host_girth,
        "planted_frac": (L * k) / m,
        "bg_frac": bg_frac,
        "n_pairs": n_pairs,
        "elapsed_s": elapsed,
        "metrics": summary,
        "c4_partition_planted_mean": {
            "total": c4_tot_mean,
            "planted_only": c4_pl_mean,
            "cross": c4_cr_mean,
            "bg_only": c4_bg_mean,
        },
        "row_level_cycle_auroc": {
            "c4_row_auroc_mean": row_c4_auroc_mean,
            "c4_row_auroc_std": row_c4_auroc_std,
            "c6_row_auroc_mean": row_c6_auroc_mean,
            "c6_row_auroc_std": row_c6_auroc_std,
            "c4_planted_row_mean": float(np.mean([rc["c4_planted_row_mean"] for rc in row_cyc])),
            "c4_bg_row_mean": float(np.mean([rc["c4_bg_row_mean"] for rc in row_cyc])),
            "c6_planted_row_mean": float(np.mean([rc["c6_planted_row_mean"] for rc in row_cyc])),
            "c6_bg_row_mean": float(np.mean([rc["c6_bg_row_mean"] for rc in row_cyc])),
        },
        "detectable_metrics": any_detectable,
        "raw_planted": [
            {
                "seed": r["seed"],
                "cycles": r["cycles"],
                "tr_B": r["tr_B"],
                "spectrum": r["spectrum"],
                "c4_partition": r["c4_partition"],
                "row_level_cycles": r["row_level_cycles"],
            }
            for r in planted
        ],
        "raw_null": [
            {"seed": r["seed"], "cycles": r["cycles"], "tr_B": r["tr_B"], "spectrum": r["spectrum"]}
            for r in nulls
        ],
    }


def _adjacent_t_overlap_stats(h_cols: np.ndarray, cache: np.ndarray, n: int, V_rows: np.ndarray | None = None) -> dict[str, float]:
    """Compute pairwise T-row inner-product overlap across all pairs sharing a column of H."""
    columns = h_cols.ravel()
    row_ids = np.repeat(np.arange(h_cols.shape[0], dtype=np.int32), h_cols.shape[1])
    order = np.argsort(columns, kind="stable")
    grouped = row_ids[order].reshape(n, 12)
    upper = np.triu_indices(12, k=1)

    block = None
    if V_rows is not None:
        block = np.full(h_cols.shape[0], -1, dtype=np.int32)
        for b_idx, rows in enumerate(V_rows):
            block[rows] = b_idx

    all_vals = []
    same_scores, cross_scores = [], []
    for start in range(0, n, 2048):
        idx = grouped[start : start + 2048]
        gram = np.einsum("crd,csd->crs", cache[idx].astype(np.float64), cache[idx].astype(np.float64))
        vals = gram[:, upper[0], upper[1]].ravel()
        all_vals.append(vals)
        if block is not None:
            bids = block[idx]
            same = (bids[:, :, None] == bids[:, None, :]) & (bids[:, :, None] >= 0)
            lbl = same[:, upper[0], upper[1]].ravel()
            same_scores.append(vals[lbl])
            cross_scores.append(vals[~lbl])

    all_arr = np.concatenate(all_vals)
    out = {"mean_overlap": float(all_arr.mean()), "std_overlap": float(all_arr.std())}
    if block is not None:
        s_arr = np.concatenate(same_scores)
        c_arr = np.concatenate(cross_scores)
        out["same_block_auroc"] = float(
            compute_auroc(
                np.concatenate([s_arr, c_arr]),
                np.concatenate([np.ones(s_arr.size, dtype=np.uint8), np.zeros(c_arr.size, dtype=np.uint8)]),
            )
        )
    return out


def _top_svd_joint(h_cols: np.ndarray, cache: np.ndarray, n: int) -> float:
    m = h_cols.shape[0]
    A = biadjacency(h_cols, n=n).astype(np.float64)
    w = np.maximum(cache.sum(axis=1), 1).astype(np.float64)
    s_h = 1.0 / math.sqrt(3.0)
    s_t = 1.0 / np.sqrt(w)
    F = cache.astype(np.float64)

    def matvec(v):
        v = np.asarray(v).ravel()
        return s_h * A.dot(v[:n]) + s_t * F.dot(v[n:])

    def rmatvec(u):
        u = np.asarray(u).ravel()
        return np.concatenate((s_h * A.T.dot(u), F.T.dot(s_t * u)))

    op = LinearOperator((m, n + F.shape[1]), matvec=matvec, rmatvec=rmatvec, dtype=np.float64)
    v0 = np.random.default_rng(0).standard_normal(min(op.shape))
    _, svals, _ = svds(op, k=2, which="LM", v0=v0, tol=1e-3, maxiter=200)
    svals = np.sort(svals)[::-1]
    return float(svals[1])  # top nontrivial singular value


def run_empirical_r1_ptilde_correlation(
    label: str,
    n: int,
    m: int,
    L: int,
    k: int,
    rs_n_out: int,
    *,
    n_keys: int = 3,
    seed_base: int = 8100,
) -> dict[str, Any]:
    """Compare real (H, R1, P_tilde) vs null (H*, R1, P_tilde*) for row-weight/overlap/spectral leakage."""
    G_ecc = RMRSCodec(rs_n_out, erasure_radius=7).generator_matrix()
    d_msg = G_ecc.shape[1]
    t_cols = 2 * L

    real_w_auroc, real_ov_auroc, real_ov_mean, null_ov_mean = [], [], [], []
    real_sv2, null_sv2 = [], []

    for idx in range(n_keys):
        seed = seed_base + idx
        rng = np.random.default_rng(seed)
        H_real, V_rows = sample_planted_graph_only(n, m, L, k, min_host_girth=8, seed=seed)
        H_null = null_biregular(n, m, np.random.default_rng(seed + 40_000))

        # Build exact sparse-factored (R1, P_tilde) for H_real and independent P_tilde* for H_null
        r_seed = rng.bytes(32)
        cols, lengths = expand_R1_sparse(r_seed, m, t_cols, 16)
        restricted = np.zeros((L, t_cols), dtype=np.uint8)
        np.bitwise_xor.at(restricted, (np.arange(L)[:, None], cols[V_rows, :-1].reshape(L, -1)), 1)
        v_extra = lengths[V_rows] == 16
        if np.any(v_extra):
            blk_idx, _ = np.nonzero(v_extra)
            np.bitwise_xor.at(restricted, (blk_idx, cols[V_rows[v_extra], -1]), 1)
        P_tilde = solve_underdetermined_gf2(restricted, G_ecc, rng)
        assert P_tilde is not None, "Failed to solve V R1 P_tilde = G_ecc"
        P_star = rng.integers(0, 2, size=(t_cols, d_msg), dtype=np.uint8)

        pk_real = {"injection_mode": "sparse_factored", "r_seed": r_seed, "m": m, "d1": 16, "P_tilde": P_tilde}
        pk_null = {"injection_mode": "sparse_factored", "r_seed": r_seed, "m": m, "d1": 16, "P_tilde": P_star}
        T_real = compile_sender_cache(pk_real)
        T_null = compile_sender_cache(pk_null)

        mask = np.zeros(m, dtype=np.uint8)
        mask[V_rows.ravel()] = 1
        real_w_auroc.append(float(compute_auroc(T_real.sum(axis=1).astype(np.float64), mask)))

        ov_r = _adjacent_t_overlap_stats(H_real, T_real, n, V_rows=V_rows)
        ov_n = _adjacent_t_overlap_stats(H_null, T_null, n, V_rows=None)
        real_ov_auroc.append(ov_r["same_block_auroc"])
        real_ov_mean.append(ov_r["mean_overlap"])
        null_ov_mean.append(ov_n["mean_overlap"])

        real_sv2.append(_top_svd_joint(H_real, T_real, n))
        null_sv2.append(_top_svd_joint(H_null, T_null, n))

    return {
        "label": label,
        "n_keys": n_keys,
        "row_weight_auroc_planted_vs_bg": {
            "mean": float(np.mean(real_w_auroc)),
            "std": float(np.std(real_w_auroc, ddof=1)) if n_keys > 1 else 0.0,
            "values": real_w_auroc,
        },
        "adjacent_T_overlap_same_block_auroc": {
            "mean": float(np.mean(real_ov_auroc)),
            "std": float(np.std(real_ov_auroc, ddof=1)) if n_keys > 1 else 0.0,
            "values": real_ov_auroc,
        },
        "adjacent_T_overlap_real_vs_null": two_sample_distinguisher_stats(real_ov_mean, null_ov_mean),
        "joint_HT_sigma2_real_vs_null": two_sample_distinguisher_stats(real_sv2, null_sv2),
    }


def _optional_sd_p_tilde(n_len: int, k_dim: int, w: int, log2_nsol: float) -> dict[str, Any] | None:
    """Query CryptographicEstimators SDEstimator on P_tilde alone when installed."""
    redundancy = n_len - k_dim
    if w > redundancy:
        return {
            "status": "above_redundancy_bound",
            "n_len": n_len,
            "k_dim": k_dim,
            "redundancy_d_msg": redundancy,
            "w_M": w,
            "reason": f"w_M ({w}) > n - k = d_msg ({redundancy}); SDEstimator rejects w > n - k because polynomial-time Gaussian elimination finds arbitrary coset members among 2^{log2_nsol:.1f} ambient solutions.",
        }
    try:
        from cryptographic_estimators.SDEstimator import SDProblem
        from cryptographic_estimators.SDEstimator.SDAlgorithms import Prange, Stern
    except ImportError:
        return None
    prob = SDProblem(n=n_len, k=k_dim, w=w, nsolutions=log2_nsol)
    out: dict[str, Any] = {"status": "ok"}
    for cls in (Prange, Stern):
        for bc in (1, 0):
            try:
                alg = cls(prob, bit_complexities=bc)
                out[f"{cls.__name__}_bit{bc}"] = float(alg.time_complexity())
            except Exception as exc:  # noqa: BLE001
                out[f"{cls.__name__}_bit{bc}"] = f"error:{exc}"
    return out


def _host_retry_worker(args: tuple[int, int, int, float, float]) -> dict[str, Any]:
    """Run ``n_blocks`` independent girth-8 host-repair attempts (up to 16 retries each)."""
    k, n_blocks, seed, lam_doubles, lam_triangles = args
    rng = np.random.default_rng(seed)
    max_steps = 2400 if k <= 128 else 4800
    hist: dict[int, int] = {}
    exhausted = 0
    for _ in range(n_blocks):
        succeeded = False
        for attempt in range(1, 17):
            reg_edges = sample_d_regular_host(k, 3, rng, tries=8, batch_proposals=True)
            try:
                reg_edges = repair_host_girth(reg_edges, k, 8, rng, max_steps=max_steps)
            except RuntimeError:
                continue
            t_dbl = int(rng.poisson(max(0.0, lam_doubles)))
            if t_dbl > 0:
                reg_edges = inject_matched_double_edges(reg_edges, k, t_dbl, rng)
            if lam_triangles > 0.0:
                reg_edges = inject_matched_triangles(reg_edges, k, rng, lam_triangles)
            if is_connected_nonbipartite(reg_edges, k):
                hist[attempt] = hist.get(attempt, 0) + 1
                succeeded = True
                break
        if not succeeded:
            exhausted += 1
    return {"hist": hist, "exhausted": exhausted, "n_blocks": n_blocks}


def compute_keygen_retry_bound(
    *,
    n_blocks: int = 10_000,
    workers: int = 10,
    seed_base: int = 9100,
) -> dict[str, Any]:
    """Empirical 10,000-block host-repair retry distribution + exact r_seed full-rank bound."""
    configs = [
        ("k112_ephemeral_static", 112, 112 * 4 * 21.0 / (4 * 185_528), 40.0 * 112 / 185_528),
        ("k196_static256", 196, 196 * 4 * 21.0 / (4 * 885_464), 40.0 * 196 / 885_464),
    ]
    host_results: dict[str, Any] = {}
    for cfg_idx, (label, k, lam_d, lam_t) in enumerate(configs):
        per_worker = n_blocks // workers
        rem = n_blocks % workers
        tasks = [
            (k, per_worker + (1 if w < rem else 0), seed_base + cfg_idx * 100 + w, lam_d, lam_t)
            for w in range(workers)
        ]
        hist: dict[int, int] = {}
        exhausted = 0
        total = 0
        with ProcessPoolExecutor(max_workers=workers) as pool:
            for res in pool.map(_host_retry_worker, tasks):
                total += res["n_blocks"]
                exhausted += res["exhausted"]
                for att, cnt in res["hist"].items():
                    hist[att] = hist.get(att, 0) + cnt
        first_try_fail = total - hist.get(1, 0)
        p_fail_1 = first_try_fail / total
        # Clopper-Pearson 95% upper bound on single-attempt failure rate p_fail_1
        # Using Rule-of-3 when 0 failures, else exact upper tail normal/Beta approx
        if first_try_fail == 0:
            p_fail_1_upper_95 = 1.0 - (0.05 ** (1.0 / total))
        else:
            from scipy.stats import beta as beta_dist

            p_fail_1_upper_95 = float(beta_dist.ppf(0.95, first_try_fail + 1, total - first_try_fail))
        p_exhaust_16_emp = p_fail_1 ** 16
        p_exhaust_16_upper_95 = p_fail_1_upper_95 ** 16
        host_results[label] = {
            "k": k,
            "n_blocks": total,
            "max_attempts": 16,
            "attempt_histogram": {str(a): hist[a] for a in sorted(hist)},
            "exhausted_count": exhausted,
            "first_attempt_success_rate": hist.get(1, 0) / total,
            "single_attempt_failure_rate": p_fail_1,
            "single_attempt_failure_rate_95_upper": p_fail_1_upper_95,
            "max_attempts_observed": max(hist) if hist else None,
            "implied_16_retry_block_failure_prob_emp": p_exhaust_16_emp,
            "implied_16_retry_block_failure_log2_emp": (
                math.log2(p_exhaust_16_emp) if p_exhaust_16_emp > 0 else None
            ),
            "implied_16_retry_block_failure_prob_95_upper": p_exhaust_16_upper_95,
            "implied_16_retry_block_failure_log2_95_upper": math.log2(p_exhaust_16_upper_95),
        }

    # Exact full-rank probability for uniform random L x 2L binary matrix over GF(2):
    # Pr[rank = L] = prod_{i=0}^{L-1} (1 - 2^{-(2L - i)}) = prod_{j=L+1}^{2L} (1 - 2^{-j})
    # Failure probability 1 - Pr[rank = L] ~= 2^{-L}
    r_seed_bounds: dict[str, Any] = {}
    for name, L in (("Ephemeral", 1408), ("Static", 1792), ("Static256", 3840)):
        # Exact log2(1 - prod_{j=L+1}^{2L} (1 - 2^{-j})) = -L + log2(1 - 2^{-L} + ...) ~= -L
        # Single-seed failure probability is strictly bounded above by sum_{j=L+1}^{2L} 2^{-j} < 2^{-L}
        r_seed_bounds[name] = {
            "L": L,
            "t_cols": 2 * L,
            "max_r_seed_retries": 16,
            "single_seed_rank_deficit_log2_upper": float(-L),
            "sixteen_seed_exhaustion_log2_upper": float(-16 * L),
        }

    return {
        "host_repair_distribution": host_results,
        "r_seed_full_rank_bound": r_seed_bounds,
        "rust_retry_exhaustion_behavior": {
            "host_block_repair": "panics via unwrap_or_else in rust/src/graphs.rs::sample_block_host after 16 failed attempts",
            "r_seed_rank_loop": "panics via panic! in rust/src/pke.rs::keygen_seeded_inner after 16 rank-deficient seeds",
            "public_api_return_type": "keygen_preset returns Result<(PublicKey, SecretKey), getrandom::Error> (only OS RNG errors are Result::Err; retry exhaustion panics, with failure probability < 2^-160 per block and < 2^(-16*L) for r_seed)",
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Global 4-12 cycle / Hashimoto & (R1, P~) factorization audit")
    parser.add_argument("--workers", type=int, default=min(10, os.cpu_count() or 4))
    parser.add_argument("--pairs", type=int, default=10, help="Number of planted vs null key pairs per preset")
    parser.add_argument(
        "--out",
        type=str,
        default=str(RESULTS_DIR / "structural_audit.json"),
    )
    parser.add_argument("--require-clean", action="store_true")
    args = parser.parse_args()

    t_all = time.perf_counter()
    print("=" * 100)
    print("PASS 2A: Global 4-12 Cycle & Hashimoto Trace Distinguishers + (R1, P_tilde) Factorization Audit")
    print("=" * 100, flush=True)

    exact_check = verify_small_exact_bass_hashimoto()
    print(f"Exact Bass-Hashimoto verification on (n=40, m=80, d=3, c=6): max_abs_diff={exact_check['max_abs_diff']}", flush=True)

    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        small_dist = run_global_distinguisher_suite(
            "Small-Exact-c12-k24", 1_200, 4_800, 170, 24,
            min_host_girth=6, n_pairs=args.pairs, seed_base=1100, pool=pool,
        )
        eph_dist = run_global_distinguisher_suite(
            "Ephemeral-T48-RS44-k112", 46_382, 185_528, 1_408, 112,
            min_host_girth=8, n_pairs=args.pairs, seed_base=2100, pool=pool,
        )
        stat_dist = run_global_distinguisher_suite(
            "Static-T128-RS56-k112", 59_032, 236_128, 1_792, 112,
            min_host_girth=8, n_pairs=args.pairs, seed_base=3100, pool=pool,
        )

    print("\n" + "=" * 100)
    print("DIRECT (R1, P_tilde) FACTORIZATION & BIASED M = V R1 CRYPTANALYSIS")
    print("=" * 100, flush=True)
    fact_reports = [
        factorization_cryptanalysis(
            "Ephemeral-T48-RS44-k112", 46_382, 185_528, 1_408, 112, 128,
            d1_max=16, n_trials=3, sd_eval_fn=_optional_sd_p_tilde,
        ),
        factorization_cryptanalysis(
            "Static-T128-RS56-k112", 59_032, 236_128, 1_792, 112, 128,
            d1_max=16, n_trials=3, sd_eval_fn=_optional_sd_p_tilde,
        ),
        factorization_cryptanalysis(
            "Static256-RS60x2-k196", 221_366, 885_464, 3_840, 196, 256,
            d1_max=16, n_trials=3, sd_eval_fn=_optional_sd_p_tilde,
        ),
    ]
    for fr in fact_reports:
        pt = fr["p_tilde_alone"]
        rm = fr["rm35_weight4_projections"]
        print(
            f"  {fr['label']:<26} | 2L={fr['t_cols_2L']:,} d_msg={fr['d_msg']} | "
            f"rho_M={pt['rho_M_theory']:.4f} w_M={pt['w_M_int']} vs w_GV={pt['w_GV_ker_P_tilde']} "
            f"({pt['w_M_over_w_GV']:.1f}x) | log2(coset@w_M)={pt['log2_ambient_coset_at_wM']:.1f} | "
            f"RM wt4 min={rm['w4_emp_min']} (log2_coset={rm['log2_ambient_coset_at_w4_min']:.1f})",
            flush=True,
        )

    print("\n--- Empirical (H, R1, P_tilde) vs (H*, R1, P_tilde*) Correlation Audit ---", flush=True)
    corr_eph = run_empirical_r1_ptilde_correlation(
        "Ephemeral-T48-RS44-k112", 46_382, 185_528, 1_408, 112, 44, n_keys=3, seed_base=8100,
    )
    corr_stat = run_empirical_r1_ptilde_correlation(
        "Static-T128-RS56-k112", 59_032, 236_128, 1_792, 112, 56, n_keys=3, seed_base=8200,
    )
    for cr in (corr_eph, corr_stat):
        print(
            f"  {cr['label']:<26} | T-weight AUROC={cr['row_weight_auroc_planted_vs_bg']['mean']:.4f} | "
            f"adj-overlap AUROC={cr['adjacent_T_overlap_same_block_auroc']['mean']:.4f} | "
            f"real vs null overlap p={cr['adjacent_T_overlap_real_vs_null']['welch_p']:.3f} | "
            f"joint sigma2 real vs null p={cr['joint_HT_sigma2_real_vs_null']['welch_p']:.3f}",
            flush=True,
        )

    elapsed = round(time.perf_counter() - t_all, 1)
    payload = {
        "exact_bass_hashimoto_verification": exact_check,
        "global_distinguishers": {
            "small_scale": small_dist,
            "ephemeral_t48_rs44_k112": eph_dist,
            "static_t128_rs56_k112": stat_dist,
        },
        "factorization_cryptanalysis": fact_reports,
        "empirical_r1_ptilde_correlation": {
            "ephemeral_t48_rs44_k112": corr_eph,
            "static_t128_rs56_k112": corr_stat,
        },
        "wall_clock_s": elapsed,
    }
    out_path = write_result(
        "structural_audit",
        payload,
        seeds=list(range(1100, 1100 + args.pairs)),
        out_path=Path(args.out),
        require_clean=args.require_clean,
    )
    update_manifest(Path(args.out).parent)
    print(f"\nDONE in {elapsed:.1f}s. Written to {out_path}", flush=True)


if __name__ == "__main__":
    main()
