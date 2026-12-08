"""Active small-instance cryptanalysis audit for Isograph.

Suite 1: Exact small-n Kikuchi spectral audit (scipy.sparse.linalg)
  - Symmetric normalized balanced 4-clause Kikuchi operator K_ell^bal (ell = 2, 3)
  - Symmetric normalized 3-clause bipartite Kikuchi operator M_2^(3) (ell = 2)
  - Compares planted Isograph keys vs. degree-matched (3, c)-regular null controls
    and measures spectral outlier gaps + eigenvector localization AUROC.

Suite 2: Active XOR-SAT / CDCL key-recovery benchmarks (pycryptosat 5.18.1)
  - Experiment 2A: Scaling ladder vs. weight k (Planted Isograph vs. Unstructured
    Planted Even Cover vs. Degree-Matched Null) at c = 6 and c = 12.
  - Experiment 2B: Joint (H, T = R_1 P_tilde) vs. (H, T_dense) active solver ablation.

Run inside WSL Ubuntu with:
    /home/rfish/iso-audit-venv/bin/python /mnt/c/code/isograph/experiments/active_cryptanalysis_audit.py
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import math
from pathlib import Path
import sys
import time
from typing import Any

import numpy as np
import pycryptosat
from scipy.sparse import coo_matrix, csr_matrix, diags
from scipy.sparse.linalg import eigsh, svds
from scipy.stats import rankdata

# Load Isograph's exact graphs.py and pke.py without requiring optional reedsolo
# (only imported at module top-level by codecs/golay.py for payload encode/decode).
import importlib.util  # noqa: E402
import types  # noqa: E402

from experiments.common import REPO_ROOT, RESULTS_DIR, write_result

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
# Shared Graph & AUROC Helpers
# ---------------------------------------------------------------------------
def auroc_scores(scores: np.ndarray, labels: np.ndarray) -> float:
    """Exact Mann-Whitney AUROC for binary labels (1 = planted, 0 = background)."""
    pos = int(labels.sum())
    neg = int(labels.size - pos)
    if pos == 0 or neg == 0:
        return float("nan")
    ranks = rankdata(scores, method="average")
    rank_sum_pos = float(ranks[labels].sum())
    return (rank_sum_pos - pos * (pos + 1) / 2.0) / (pos * neg)


def kikuchi_d4_degree(points: int, clauses: int, ell: int) -> float:
    """Raw cross-row balanced 4-clause Kikuchi degree (2/3 of Check A 4-XOR)."""
    if points < 4 or ell < 2 or points - ell < 2:
        return 0.0
    return (
        clauses
        * 4.0
        * ell
        * (ell - 1)
        * (points - ell)
        * (points - ell - 1)
        / (points * (points - 1) * (points - 2) * (points - 3))
    )


def kikuchi_nc_branching(p_block: int, ell: int) -> float:
    """Non-commuting branching estimate beta_ell^bal(B) for ell >= 3."""
    if ell < 3 or p_block <= 4 or p_block <= ell:
        return 0.0
    return (12.0 * (ell - 2) / (p_block - 4)) * ((p_block - ell) / (p_block - 4)) ** 2


def extract_cross_swaps(H_cols: np.ndarray, n: int) -> tuple[np.ndarray, np.ndarray]:
    """Return deduplicated directed cross-row 4-clause swaps as packed pair arrays.

    Each entry (src[i], dst[i]) represents a directed swap (a, b) -> (x, y)
    with a < b, x < y, and {a, b} disjoint from {x, y}.
    """
    H = np.asarray(H_cols, dtype=np.int32)
    m = H.shape[0]
    inc: list[list[int]] = [[] for _ in range(n)]
    for r in range(m):
        a, b, c = int(H[r, 0]), int(H[r, 1]), int(H[r, 2])
        inc[a].append(r)
        inc[b].append(r)
        inc[c].append(r)

    src_list: list[int] = []
    dst_list: list[int] = []
    for v in range(n):
        rows = inc[v]
        ends = []
        for r in rows:
            a, b, c = int(H[r, 0]), int(H[r, 1]), int(H[r, 2])
            if a == v:
                ends.append((b, c))
            elif b == v:
                ends.append((a, c))
            else:
                ends.append((a, b))
        deg = len(ends)
        for i in range(deg):
            a, b = ends[i]
            for j in range(i + 1, deg):
                x, y = ends[j]
                if a == x or a == y or b == x or b == y:
                    continue
                for (l1, l2), (r1, r2) in (
                    ((a, x), (b, y)),
                    ((a, y), (b, x)),
                    ((b, x), (a, y)),
                    ((b, y), (a, x)),
                ):
                    if l1 > l2:
                        l1, l2 = l2, l1
                    if r1 > r2:
                        r1, r2 = r2, r1
                    src_list.append((l1 << 16) | l2)
                    dst_list.append((r1 << 16) | r2)

    if not src_list:
        return np.empty(0, dtype=np.int64), np.empty(0, dtype=np.int64)
    src = np.asarray(src_list, dtype=np.int64)
    dst = np.asarray(dst_list, dtype=np.int64)
    combined = (src << 32) | dst
    _, uniq_idx = np.unique(combined, return_index=True)
    return src[uniq_idx], dst[uniq_idx]


def pair_index(u: np.ndarray, v: np.ndarray, n: int) -> np.ndarray:
    """Combinatorial index for sorted pairs 0 <= u < v < n."""
    return u * n - (u * (u + 1)) // 2 + (v - u - 1)


def triple_index(a: np.ndarray, b: np.ndarray, c: np.ndarray, n: int) -> np.ndarray:
    """Lexicographic index for sorted triples 0 <= a < b < c < n."""
    # Number of triples with first element < a:
    # C(n, 3) - C(n - a, 3)
    c_n3 = (n * (n - 1) * (n - 2)) // 6
    na = n - a
    c_na3 = (na * (na - 1) * (na - 2)) // 6
    # Number of pairs in (a+1..n-1) with first element < b:
    rem = n - 1 - a
    d = b - a - 1
    c_rem2 = (rem * (rem - 1)) // 2
    rem_d = rem - d
    c_remd2 = (rem_d * (rem_d - 1)) // 2
    return (c_n3 - c_na3) + (c_rem2 - c_remd2) + (c - b - 1)


def build_k2_balanced(H_cols: np.ndarray, n: int) -> csr_matrix:
    """Exact sparse adjacency matrix K_2^bal on C(n, 2) vertices."""
    src, dst = extract_cross_swaps(H_cols, n)
    num_v = n * (n - 1) // 2
    if src.size == 0:
        return csr_matrix((num_v, num_v), dtype=np.float64)
    u1, v1 = src >> 16, src & 0xFFFF
    u2, v2 = dst >> 16, dst & 0xFFFF
    rows = pair_index(u1, v1, n)
    cols = pair_index(u2, v2, n)
    A = coo_matrix((np.ones(rows.size, dtype=np.float64), (rows, cols)), shape=(num_v, num_v)).tocsr()
    A.data[:] = 1.0
    # Ensure exact symmetry.
    A = A.maximum(A.T)
    return A


def build_k3_balanced(H_cols: np.ndarray, n: int) -> csr_matrix:
    """Exact sparse adjacency matrix K_3^bal on C(n, 3) vertices."""
    src, dst = extract_cross_swaps(H_cols, n)
    num_v = n * (n - 1) * (n - 2) // 6
    if src.size == 0:
        return csr_matrix((num_v, num_v), dtype=np.float64)

    a = (src >> 16).astype(np.int64)
    b = (src & 0xFFFF).astype(np.int64)
    x = (dst >> 16).astype(np.int64)
    y = (dst & 0xFFFF).astype(np.int64)

    all_z = np.arange(n, dtype=np.int64)
    # Broadcast (num_swaps, n) to filter z not in {a, b, x, y}.
    valid = (
        (all_z[None, :] != a[:, None])
        & (all_z[None, :] != b[:, None])
        & (all_z[None, :] != x[:, None])
        & (all_z[None, :] != y[:, None])
    )
    sw_idx, z_vals = np.nonzero(valid)
    a_e = a[sw_idx]
    b_e = b[sw_idx]
    x_e = x[sw_idx]
    y_e = y[sw_idx]

    s_tri = np.sort(np.stack((a_e, b_e, z_vals), axis=1), axis=1)
    t_tri = np.sort(np.stack((x_e, y_e, z_vals), axis=1), axis=1)
    rows = triple_index(s_tri[:, 0], s_tri[:, 1], s_tri[:, 2], n)
    cols = triple_index(t_tri[:, 0], t_tri[:, 1], t_tri[:, 2], n)

    A = coo_matrix((np.ones(rows.size, dtype=np.float64), (rows, cols)), shape=(num_v, num_v)).tocsr()
    A.data[:] = 1.0
    A = A.maximum(A.T)
    return A


def build_m2_bipartite(H_cols: np.ndarray, n: int) -> csr_matrix:
    """Exact bipartite 3-clause Kikuchi operator M_2^(3): C(n, 2) -> C(n, 3).

    Entry (S, T) = 1 iff S symmetric_diff T = e in H (with |S|=2, |T|=3).
    """
    H = np.asarray(H_cols, dtype=np.int64)
    m = H.shape[0]
    num_l = n * (n - 1) // 2
    num_r = n * (n - 1) * (n - 2) // 6

    all_w = np.arange(n, dtype=np.int64)
    rows_chunks = []
    cols_chunks = []
    for slot, (o1, o2) in ((0, (1, 2)), (1, (0, 2)), (2, (0, 1))):
        u = H[:, slot]
        p1 = H[:, o1]
        p2 = H[:, o2]
        valid = (
            (all_w[None, :] != u[:, None])
            & (all_w[None, :] != p1[:, None])
            & (all_w[None, :] != p2[:, None])
        )
        r_idx, w_vals = np.nonzero(valid)
        u_e = u[r_idx]
        p1_e = p1[r_idx]
        p2_e = p2[r_idx]

        s_lo = np.minimum(u_e, w_vals)
        s_hi = np.maximum(u_e, w_vals)
        t_tri = np.sort(np.stack((w_vals, p1_e, p2_e), axis=1), axis=1)
        rows_chunks.append(pair_index(s_lo, s_hi, n))
        cols_chunks.append(triple_index(t_tri[:, 0], t_tri[:, 1], t_tri[:, 2], n))

    rows = np.concatenate(rows_chunks)
    cols = np.concatenate(cols_chunks)
    M = coo_matrix((np.ones(rows.size, dtype=np.float64), (rows, cols)), shape=(num_l, num_r)).tocsr()
    M.data[:] = 1.0
    return M


def spectral_eval_symmetric(
    A: csr_matrix, planted_mask: np.ndarray | None, k_eigs: int = 4
) -> dict[str, Any]:
    """Evaluate D^{-1/2} A D^{-1/2} on non-isolated vertices."""
    deg = np.asarray(A.sum(axis=1)).ravel()
    active = np.flatnonzero(deg > 0)
    if active.size <= k_eigs + 2:
        return {"lam1": float("nan"), "lam2": float("nan"), "auroc_v2": float("nan"), "auroc_max": float("nan")}
    A_sub = A[active][:, active]
    d_sub = deg[active]
    inv_sqrt = diags(1.0 / np.sqrt(d_sub))
    A_norm = (inv_sqrt @ A_sub @ inv_sqrt).tocsr()

    vals, vecs = eigsh(A_norm, k=k_eigs, which="LA", tol=1e-4, maxiter=2000)
    order = np.argsort(vals)[::-1]
    vals = vals[order]
    vecs = vecs[:, order]

    auroc_v2 = float("nan")
    auroc_max = float("nan")
    if planted_mask is not None:
        labels = planted_mask[active]
        auroc_v2 = auroc_scores(vecs[:, 1] ** 2, labels)
        aurocs = [auroc_scores(vecs[:, j] ** 2, labels) for j in range(1, min(k_eigs, vecs.shape[1]))]
        valid_a = [a for a in aurocs if not math.isnan(a)]
        auroc_max = max(valid_a) if valid_a else float("nan")

    return {
        "lam1": float(vals[0]),
        "lam2": float(vals[1]),
        "auroc_v2": auroc_v2,
        "auroc_max": auroc_max,
        "emp_mean_deg": float(deg.mean()),
    }


def spectral_eval_bipartite(
    M: csr_matrix, planted_mask_l: np.ndarray | None, k_sv: int = 4
) -> dict[str, Any]:
    """Evaluate D_L^{-1/2} M D_R^{-1/2} via svds on active rows/cols."""
    dl = np.asarray(M.sum(axis=1)).ravel()
    dr = np.asarray(M.sum(axis=0)).ravel()
    act_l = np.flatnonzero(dl > 0)
    act_r = np.flatnonzero(dr > 0)
    if act_l.size <= k_sv + 2 or act_r.size <= k_sv + 2:
        return {"sig1": float("nan"), "sig2": float("nan"), "auroc_u2": float("nan"), "auroc_max": float("nan")}
    M_sub = M[act_l][:, act_r]
    inv_l = diags(1.0 / np.sqrt(dl[act_l]))
    inv_r = diags(1.0 / np.sqrt(dr[act_r]))
    M_norm = (inv_l @ M_sub @ inv_r).tocsr()

    u, s, _vt = svds(M_norm, k=k_sv, which="LM", tol=1e-4, maxiter=2000)
    order = np.argsort(s)[::-1]
    s = s[order]
    u = u[:, order]

    auroc_u2 = float("nan")
    auroc_max = float("nan")
    if planted_mask_l is not None:
        labels = planted_mask_l[act_l]
        auroc_u2 = auroc_scores(u[:, 1] ** 2, labels)
        aurocs = [auroc_scores(u[:, j] ** 2, labels) for j in range(1, min(k_sv, u.shape[1]))]
        valid_a = [a for a in aurocs if not math.isnan(a)]
        auroc_max = max(valid_a) if valid_a else float("nan")

    return {"sig1": float(s[0]), "sig2": float(s[1]), "auroc_u2": auroc_u2, "auroc_max": auroc_max}


def planted_subset_mask(H_cols: np.ndarray, V_rows: np.ndarray, n: int, ell: int) -> tuple[np.ndarray, list[np.ndarray]]:
    """Boolean mask of ell-subsets contained in at least one planted block support B."""
    num_v = n * (n - 1) // 2 if ell == 2 else n * (n - 1) * (n - 2) // 6
    mask = np.zeros(num_v, dtype=bool)
    supports: list[np.ndarray] = []
    for rows in V_rows:
        cols = np.unique(H_cols[rows].ravel())
        supports.append(cols)
        p = cols.size
        if ell == 2:
            ii, jj = np.triu_indices(p, k=1)
            mask[pair_index(cols[ii], cols[jj], n)] = True
        else:
            # ell == 3
            tri_list = []
            for i in range(p):
                for j in range(i + 1, p):
                    if j + 1 < p:
                        kk = np.arange(j + 1, p)
                        a = np.full(kk.size, cols[i], dtype=np.int64)
                        b = np.full(kk.size, cols[j], dtype=np.int64)
                        tri_list.append(triple_index(a, b, cols[kk].astype(np.int64), n))
            if tri_list:
                mask[np.concatenate(tri_list)] = True
    return mask, supports


def empirical_planted_deg_l2(A: csr_matrix, supports: list[np.ndarray], n: int) -> float:
    """Mean induced degree of pairs inside a planted block B in K_2^bal."""
    degs = []
    for cols in supports:
        ii, jj = np.triu_indices(cols.size, k=1)
        idx = pair_index(cols[ii], cols[jj], n)
        sub = A[idx][:, idx]
        degs.append(float(np.asarray(sub.sum(axis=1)).mean()))
    return float(np.mean(degs)) if degs else 0.0


def run_suite_1() -> dict[str, Any]:
    print("=" * 116)
    print("SUITE 1: Exact Small-n Kikuchi Spectral Audit (scipy.sparse.linalg)")
    print("=" * 116)
    t0 = time.perf_counter()

    # --- Level ell = 2 ---
    print("\n--- Suite 1A: Level ell = 2 (Balanced 4-clause K_2^bal & Bipartite M_2^(3), 3 seeds + 3 nulls/pt) ---")
    print(
        f"{'n':>4} {'c':>2} {'k':>2} {'L':>3} {'d2_pl(th/em)':>12} {'d2_bk':>6} "
        f"{'lam2_pl':>7} {'lam2_nu':>7} {'dlam2':>7} {'AUROC_v2':>8} {'AUROC_mx':>8} "
        f"{'sig2_pl':>7} {'sig2_nu':>7} {'M2_AUROC':>8}"
    )
    print("-" * 116)

    grid_l2: list[tuple[int, int, int]] = []
    for n in (72, 120, 180):
        for k in (8, 12, 16, 20):
            grid_l2.append((n, 12, k))
    for c in (6, 9, 12):
        for k in (8, 12, 16, 20):
            grid_l2.append((96, c, k))

    l2_results = []
    for n, c, k in grid_l2:
        m = (n * c) // 3
        p_block = 3 * k // 2
        if p_block > n // 2:
            continue
        min_bg = minimum_background_rows(n, m, 3)
        L = max(1, min(int(round(0.70 * m / k)), (m - min_bg) // k))
        girth = 6 if k >= 18 else 0

        d2_pl_th = kikuchi_d4_degree(p_block, p_block, 2)
        d2_bk_th = kikuchi_d4_degree(n, n * (c * (c - 1) // 2), 2)

        lam2_pls, lam2_nus, au_v2s, au_mxs, emp_ds = [], [], [], [], []
        sig2_pls, sig2_nus, m2_aus = [], [], []

        for s_idx in range(3):
            seed = 1000 + n * 17 + c * 31 + k * 7 + s_idx
            pk, sk = keygen_gf2(
                n, m, 3, k, L,
                mode="matched_bethe_gf2",
                min_host_girth=girth,
                seed=seed,
                compress_u=False,
            )
            pk_null, _ = keygen_gf2(
                n, m, 3, k, L,
                mode="null_control",
                seed=seed + 50_000,
                compress_u=False,
            )
            mask, supports = planted_subset_mask(pk["H_cols"], sk["V_rows"], n, 2)

            A_pl = build_k2_balanced(pk["H_cols"], n)
            A_nu = build_k2_balanced(pk_null["H_cols"], n)
            emp_ds.append(empirical_planted_deg_l2(A_pl, supports, n))
            ev_pl = spectral_eval_symmetric(A_pl, mask, k_eigs=4)
            ev_nu = spectral_eval_symmetric(A_nu, None, k_eigs=4)
            lam2_pls.append(ev_pl["lam2"])
            lam2_nus.append(ev_nu["lam2"])
            au_v2s.append(ev_pl["auroc_v2"])
            au_mxs.append(ev_pl["auroc_max"])

            M_pl = build_m2_bipartite(pk["H_cols"], n)
            M_nu = build_m2_bipartite(pk_null["H_cols"], n)
            sv_pl = spectral_eval_bipartite(M_pl, mask, k_sv=4)
            sv_nu = spectral_eval_bipartite(M_nu, None, k_sv=4)
            sig2_pls.append(sv_pl["sig2"])
            sig2_nus.append(sv_nu["sig2"])
            m2_aus.append(sv_pl["auroc_max"])

        row = {
            "n": n, "c": c, "k": k, "L": L,
            "d2_pl_th": d2_pl_th, "d2_pl_emp": float(np.mean(emp_ds)),
            "d2_bk_th": d2_bk_th,
            "lam2_pl": float(np.mean(lam2_pls)), "lam2_nu": float(np.mean(lam2_nus)),
            "dlam2": float(np.mean(lam2_pls) - np.mean(lam2_nus)),
            "auroc_v2": float(np.mean(au_v2s)), "auroc_max": float(np.mean(au_mxs)),
            "sig2_pl": float(np.mean(sig2_pls)), "sig2_nu": float(np.mean(sig2_nus)),
            "m2_auroc_max": float(np.mean(m2_aus)),
        }
        l2_results.append(row)
        print(
            f"{n:>4} {c:>2} {k:>2} {L:>3} {d2_pl_th:>5.2f}/{row['d2_pl_emp']:<6.2f} {d2_bk_th:>6.2f} "
            f"{row['lam2_pl']:>7.4f} {row['lam2_nu']:>7.4f} {row['dlam2']:>+7.4f} "
            f"{row['auroc_v2']:>8.4f} {row['auroc_max']:>8.4f} "
            f"{row['sig2_pl']:>7.4f} {row['sig2_nu']:>7.4f} {row['m2_auroc_max']:>8.4f}",
            flush=True,
        )

    # --- Level ell = 3 ---
    print("\n--- Suite 1B: Level ell = 3 (Balanced 4-clause K_3^bal, 3 seeds + 3 nulls/pt) ---")
    print(
        f"{'n':>4} {'c':>2} {'k':>2} {'L':>2} {'d3_pl':>7} {'d3_bk':>7} {'beta3':>7} "
        f"{'lam2_pl':>8} {'lam2_nu':>8} {'dlam2':>8} {'AUROC_v2':>9} {'AUROC_mx':>9}"
    )
    print("-" * 100)

    l3_results = []
    for n in (48, 60):
        for c in (6, 9, 12):
            m = (n * c) // 3
            for k in (8, 12, 16):
                p_block = 3 * k // 2
                if p_block > n // 2:
                    continue
                L = 2 if (2 * k + minimum_background_rows(n, m, 3) <= m) else 1
                d3_pl = kikuchi_d4_degree(p_block, p_block, 3)
                d3_bk = kikuchi_d4_degree(n, n * (c * (c - 1) // 2), 3)
                beta3 = kikuchi_nc_branching(p_block, 3)

                lam2_pls, lam2_nus, au_v2s, au_mxs = [], [], [], []
                for s_idx in range(3):
                    seed = 2000 + n * 19 + c * 29 + k * 11 + s_idx
                    pk, sk = keygen_gf2(
                        n, m, 3, k, L,
                        mode="matched_bethe_gf2",
                        min_host_girth=0,
                        seed=seed,
                        compress_u=False,
                    )
                    pk_null, _ = keygen_gf2(
                        n, m, 3, k, L,
                        mode="null_control",
                        seed=seed + 50_000,
                        compress_u=False,
                    )
                    mask, _ = planted_subset_mask(pk["H_cols"], sk["V_rows"], n, 3)
                    A_pl = build_k3_balanced(pk["H_cols"], n)
                    A_nu = build_k3_balanced(pk_null["H_cols"], n)
                    ev_pl = spectral_eval_symmetric(A_pl, mask, k_eigs=4)
                    ev_nu = spectral_eval_symmetric(A_nu, None, k_eigs=4)
                    lam2_pls.append(ev_pl["lam2"])
                    lam2_nus.append(ev_nu["lam2"])
                    au_v2s.append(ev_pl["auroc_v2"])
                    au_mxs.append(ev_pl["auroc_max"])

                row = {
                    "n": n, "c": c, "k": k, "L": L,
                    "d3_pl": d3_pl, "d3_bk": d3_bk, "beta3": beta3,
                    "lam2_pl": float(np.mean(lam2_pls)), "lam2_nu": float(np.mean(lam2_nus)),
                    "dlam2": float(np.mean(lam2_pls) - np.mean(lam2_nus)),
                    "auroc_v2": float(np.mean(au_v2s)), "auroc_max": float(np.mean(au_mxs)),
                }
                l3_results.append(row)
                print(
                    f"{n:>4} {c:>2} {k:>2} {L:>2} {d3_pl:>7.3f} {d3_bk:>7.3f} {beta3:>7.3f} "
                    f"{row['lam2_pl']:>8.4f} {row['lam2_nu']:>8.4f} {row['dlam2']:>+8.4f} "
                    f"{row['auroc_v2']:>9.4f} {row['auroc_max']:>9.4f}",
                    flush=True,
                )

    print(f"Suite 1 elapsed: {time.perf_counter() - t0:.1f}s", flush=True)
    return {"ell2": l2_results, "ell3": l3_results}


# ---------------------------------------------------------------------------
# Suite 2: Active XOR-SAT / CDCL Key-Recovery Benchmarks (pycryptosat)
# ---------------------------------------------------------------------------
def sample_unstructured_even_cover_graph(
    n: int, m: int, d: int, k: int, L: int, seed: int
) -> tuple[np.ndarray, np.ndarray]:
    """Sample a (3, c)-regular graph with L unstructured weight-k even covers.

    Each planted block pairs 3*k/2 degree-weighted columns (2 stubs each) into
    k random simple rows (no cubic-host girth/connectivity/non-bipartite guard).
    """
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
        for _ in range(32):
            rng.shuffle(stubs)
            block = stubs.reshape(k, d).copy()
            # Repair duplicate columns inside any row by swaps within the block.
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
            raise RuntimeError("Failed to form simple unstructured even cover block")

    fill_background_stubs(bg_rows, rem_deg, d, rng, H_cols, H_vals)
    return H_cols, V_rows


def _add_exact_weight_sinz(solver: pycryptosat.Solver, m: int, k: int) -> None:
    """Encode sum_{i=1..m} v_i == k using a bidirectional Sinz sequential counter."""
    # Variables 1..m are v_1..v_m.
    # Auxiliary register s(i, j) for i in 1..m, j in 1..k:
    # var id = m + (i - 1) * k + j
    def s(i: int, j: int) -> int:
        return m + (i - 1) * k + j

    # i = 1
    solver.add_clause([-1, s(1, 1)])
    solver.add_clause([-s(1, 1), 1])
    for j in range(2, k + 1):
        solver.add_clause([-s(1, j)])

    # i = 2..m
    for i in range(2, m + 1):
        # j = 1: s(i, 1) <=> v_i OR s(i-1, 1)
        solver.add_clause([-i, s(i, 1)])
        solver.add_clause([-s(i - 1, 1), s(i, 1)])
        solver.add_clause([-s(i, 1), i, s(i - 1, 1)])

        # j = 2..k: s(i, j) <=> s(i-1, j) OR (v_i AND s(i-1, j-1))
        for j in range(2, k + 1):
            s_cur = s(i, j)
            s_prev = s(i - 1, j)
            s_diag = s(i - 1, j - 1)
            solver.add_clause([-s_prev, s_cur])
            solver.add_clause([-i, -s_diag, s_cur])
            solver.add_clause([-s_cur, s_prev, i])
            solver.add_clause([-s_cur, s_prev, s_diag])

        # AtMost-k overflow prohibition: NOT (v_i AND s(i-1, k))
        solver.add_clause([-i, -s(i - 1, k)])

    # AtLeast-k assertion: s(m, k) == True
    solver.add_clause([s(m, k)])


def _solve_one_xorsat_task(task: dict[str, Any]) -> dict[str, Any]:
    """Worker function for parallel CryptoMiniSat XOR-SAT solves."""
    H_cols: np.ndarray = task["H_cols"]
    n: int = task["n"]
    k: int = task["k"]
    V_rows: np.ndarray | None = task["V_rows"]
    extra_xors: list[tuple[list[int], bool]] = task.get("extra_xors", [])
    time_limit: float = task["time_limit"]

    m = H_cols.shape[0]
    solver = pycryptosat.Solver(threads=1, time_limit=time_limit)

    # Column parity XOR constraints: sum_{j : u in H_j} v_j == 0 (mod 2)
    inc: list[list[int]] = [[] for _ in range(n)]
    for r in range(m):
        for col in H_cols[r]:
            inc[int(col)].append(r + 1)
    for u in range(n):
        if inc[u]:
            solver.add_xor_clause(inc[u], False)

    # Optional extra linear equations (for Experiment 2B: v T = g_0)
    for lits, rhs in extra_xors:
        if lits:
            solver.add_xor_clause(lits, bool(rhs))
        elif rhs:
            # 0 == 1 -> UNSAT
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
        if V_rows is not None:
            supp_set = frozenset(supp)
            for row_block in V_rows:
                if supp_set == frozenset(int(x) for x in row_block):
                    planted_hit = True
                    break
        return {"status": "SAT", "elapsed": elapsed, "planted_hit": planted_hit}
    if sat is False:
        return {"status": "UNSAT", "elapsed": elapsed, "planted_hit": False}
    return {"status": "TIMEOUT", "elapsed": elapsed, "planted_hit": False}


def _fit_exp_slope(ks: list[int], med_times: list[float]) -> float | None:
    """Fit slope of log2(time) vs k across solved rungs with med_time > 1e-4."""
    pts = [(k, math.log2(t)) for k, t in zip(ks, med_times) if t > 1e-4]
    if len(pts) < 2:
        return None
    xs = np.array([p[0] for p in pts], dtype=np.float64)
    ys = np.array([p[1] for p in pts], dtype=np.float64)
    slope, _intercept = np.polyfit(xs, ys, 1)
    return float(slope)


def run_suite_2a(time_limit: float = 15.0) -> dict[str, Any]:
    print("\n" + "=" * 116)
    print(f"SUITE 2A: CryptoMiniSat {pycryptosat.VERSION} Scaling Ladder (Exact Weight-k Even Cover, time_limit={time_limit:.1f}s)")
    print("=" * 116)
    opts = pycryptosat.get_option_names()
    gauss_opts = [o for o in opts if "gauss" in o.lower() or "xor" in o.lower()]
    print(f"Active pycryptosat version: {pycryptosat.VERSION}; native Gauss/XOR options available: {', '.join(gauss_opts)}")

    t0 = time.perf_counter()
    k_values = [6, 8, 10, 12, 14, 16, 18, 20]
    n_seeds = 5
    results: dict[str, Any] = {}

    ladders = [
        ("c=6 (m=2n, n=4k)", 6),
        ("c=12 (m=4n, n=max(24,3k))", 12),
    ]

    with ProcessPoolExecutor(max_workers=n_seeds) as pool:
        for ladder_name, c in ladders:
            print(f"\n--- Ladder: {ladder_name} ---")
            print(
                f"{'k':>2} {'n':>3} {'m':>3} {'L':>2} | "
                f"{'Planted Iso (sat/5, med, pl%)':<31} | "
                f"{'Unstruct EC (sat/5, med, pl%)':<31} | "
                f"{'Null Ctrl (sat/unsat/to, med)':<30}"
            )
            print("-" * 116)

            ladder_rows = []
            # Track whether a family already timed out 5/5 on the previous rung so we
            # can probe 1 seed on higher rungs instead of burning 5x15s repeatedly.
            exhausted = {"planted": False, "unstruct": False, "null": False}

            for k in k_values:
                n = 4 * k if c == 6 else max(24, 3 * k)
                m = (n * c) // 3
                min_bg = minimum_background_rows(n, m, 3)
                L = max(1, min(int(math.floor(0.70 * m / k)), (m - min_bg) // k))
                girth = 6 if k >= 18 else 0

                fam_stats: dict[str, dict[str, Any]] = {}
                for fam in ("planted", "unstruct", "null"):
                    seeds_to_run = 1 if exhausted[fam] else n_seeds
                    tasks = []
                    for s_idx in range(seeds_to_run):
                        seed = 5000 + c * 100 + k * 13 + s_idx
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
                                seed=seed + 70_000,
                                compress_u=False,
                            )
                            H_cols, V_rows = pk_nu["H_cols"], None
                        tasks.append({
                            "H_cols": H_cols, "n": n, "k": k, "V_rows": V_rows,
                            "time_limit": time_limit,
                        })

                    outs = list(pool.map(_solve_one_xorsat_task, tasks))
                    n_sat = sum(1 for o in outs if o["status"] == "SAT")
                    n_unsat = sum(1 for o in outs if o["status"] == "UNSAT")
                    n_to = sum(1 for o in outs if o["status"] == "TIMEOUT")
                    n_pl = sum(1 for o in outs if o["planted_hit"])
                    times = [o["elapsed"] for o in outs]
                    solved_times = [o["elapsed"] for o in outs if o["status"] in ("SAT", "UNSAT")]

                    if n_to == seeds_to_run:
                        exhausted[fam] = True

                    fam_stats[fam] = {
                        "trials": seeds_to_run,
                        "sat": n_sat,
                        "unsat": n_unsat,
                        "timeout": n_to,
                        "planted_hits": n_pl,
                        "median_s": float(np.median(times)),
                        "mean_s": float(np.mean(times)),
                        "solved_median_s": float(np.median(solved_times)) if solved_times else None,
                    }

                def fmt_pl(st: dict[str, Any]) -> str:
                    tag = f"{st['sat']}/{st['trials']}"
                    if st["timeout"] == st["trials"]:
                        return f"{tag} TIMEOUT (>{time_limit:.0f}s)"
                    pl_pct = (100.0 * st["planted_hits"] / st["sat"]) if st["sat"] else 0.0
                    return f"{tag} med={st['median_s']:5.3f}s pl={pl_pct:3.0f}%"

                def fmt_nu(st: dict[str, Any]) -> str:
                    tag = f"{st['sat']}/{st['unsat']}/{st['timeout']}"
                    if st["timeout"] == st["trials"]:
                        return f"{tag} TIMEOUT (>{time_limit:.0f}s)"
                    return f"{tag} med={st['median_s']:5.3f}s"

                print(
                    f"{k:>2} {n:>3} {m:>3} {L:>2} | "
                    f"{fmt_pl(fam_stats['planted']):<31} | "
                    f"{fmt_pl(fam_stats['unstruct']):<31} | "
                    f"{fmt_nu(fam_stats['null']):<30}",
                    flush=True,
                )
                ladder_rows.append({"k": k, "n": n, "m": m, "L": L, **fam_stats})

            # Fit exponential slopes log2(time) per unit of k across fully-solved rungs.
            slopes = {}
            for fam in ("planted", "unstruct", "null"):
                ks_s = [r["k"] for r in ladder_rows if r[fam]["timeout"] == 0 and r[fam]["trials"] == n_seeds]
                ts_s = [r[fam]["median_s"] for r in ladder_rows if r[fam]["timeout"] == 0 and r[fam]["trials"] == n_seeds]
                slopes[fam] = _fit_exp_slope(ks_s, ts_s)
            print(
                f"  -> Fitted log2(time)/k slopes ({ladder_name}): "
                f"Planted={slopes['planted']} | Unstruct={slopes['unstruct']} | Null={slopes['null']}",
                flush=True,
            )
            results[ladder_name] = {"rows": ladder_rows, "slopes_log2_per_k": slopes}

    print(f"Suite 2A elapsed: {time.perf_counter() - t0:.1f}s", flush=True)
    return results


def run_suite_2b(time_limit: float = 15.0) -> dict[str, Any]:
    print("\n" + "=" * 116)
    print(f"SUITE 2B: Joint (H, T = R_1 P_tilde) vs. (H, T_dense) Active Solver Ablation (d_msg=16, time_limit={time_limit:.1f}s)")
    print("=" * 116)
    t0 = time.perf_counter()
    k_values = [8, 10, 12, 14]
    d_msg = 16
    n_seeds = 5
    rows_out = []

    print(
        f"{'k':>2} {'n':>3} {'m':>3} {'L':>2} | "
        f"{'1. Graph only (H)':<28} | "
        f"{'2. H + Sparse T=R1*P~':<28} | "
        f"{'3. H + Dense T_ctrl':<28}"
    )
    print("-" * 116)

    with ProcessPoolExecutor(max_workers=n_seeds) as pool:
        for k in k_values:
            c = 12
            n = 3 * k
            m = 4 * n
            min_bg = minimum_background_rows(n, m, 3)
            L = max(1, min(int(math.floor(0.70 * m / k)), (m - min_bg) // k))
            t_cols = 2 * L

            # Build all 5 seeds' (H, T_sparse, T_dense, g0)
            seed_instances = []
            for s_idx in range(n_seeds):
                seed = 9000 + k * 37 + s_idx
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

                # Sparse-factored T = R1 * P_tilde with d1 = 6
                T_sparse = None
                for attempt in range(32):
                    r_seed = rng.bytes(32)
                    r1_sup = expand_R1_sparse(r_seed, m, t_cols, d1=6)
                    # Build V * R1 over GF(2)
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
                assert T_sparse is not None, "Failed to sample full-rank VR1"

                # Dense control T_dense uniform on {T : V T = G_small}
                T_dense = solve_underdetermined_gf2(V_mat, G_small, rng)
                assert T_dense is not None
                assert np.array_equal((V_mat.astype(int) @ T_dense.astype(int)) & 1, G_small)

                g0 = G_small[0]
                seed_instances.append((pk["H_cols"], V_rows, T_sparse, T_dense, g0))

            def make_extra_xors(T_mat: np.ndarray, g0: np.ndarray) -> list[tuple[list[int], bool]]:
                xors = []
                for col in range(d_msg):
                    lits = (np.flatnonzero(T_mat[:, col]) + 1).tolist()
                    xors.append((lits, bool(g0[col])))
                return xors

            mode_stats: dict[str, dict[str, Any]] = {}
            for mode in ("graph_only", "sparse_T", "dense_T"):
                tasks = []
                for H_cols, V_rows, T_sparse, T_dense, g0 in seed_instances:
                    if mode == "graph_only":
                        ex = []
                    elif mode == "sparse_T":
                        ex = make_extra_xors(T_sparse, g0)
                    else:
                        ex = make_extra_xors(T_dense, g0)
                    tasks.append({
                        "H_cols": H_cols, "n": n, "k": k, "V_rows": V_rows,
                        "extra_xors": ex, "time_limit": time_limit,
                    })
                outs = list(pool.map(_solve_one_xorsat_task, tasks))
                n_sat = sum(1 for o in outs if o["status"] == "SAT")
                n_to = sum(1 for o in outs if o["status"] == "TIMEOUT")
                n_pl = sum(1 for o in outs if o["planted_hit"])
                times = [o["elapsed"] for o in outs]
                mode_stats[mode] = {
                    "sat": n_sat, "timeout": n_to, "planted_hits": n_pl,
                    "median_s": float(np.median(times)), "mean_s": float(np.mean(times)),
                }

            def fmt_m(st: dict[str, Any]) -> str:
                if st["timeout"] == n_seeds:
                    return f"0/{n_seeds} TIMEOUT (>{time_limit:.0f}s)"
                return f"{st['sat']}/{n_seeds} med={st['median_s']:5.3f}s pl={st['planted_hits']}/{st['sat']}"

            print(
                f"{k:>2} {n:>3} {m:>3} {L:>2} | "
                f"{fmt_m(mode_stats['graph_only']):<28} | "
                f"{fmt_m(mode_stats['sparse_T']):<28} | "
                f"{fmt_m(mode_stats['dense_T']):<28}",
                flush=True,
            )
            rows_out.append({"k": k, "n": n, "m": m, "L": L, **mode_stats})

    print(f"Suite 2B elapsed: {time.perf_counter() - t0:.1f}s", flush=True)
    return {"rows": rows_out}


def main() -> None:
    parser = argparse.ArgumentParser(description="Active small-instance Kikuchi spectral audit")
    parser.add_argument("--time-limit", type=float, default=15.0, help="Per-solve SAT time limit (s)")
    parser.add_argument(
        "--out",
        "--json-out",
        dest="out",
        type=str,
        default=str(RESULTS_DIR / "kikuchi_audit.json"),
        help="Canonical JSON output path",
    )
    parser.add_argument("--require-clean", action="store_true")
    args = parser.parse_args()

    t_all = time.perf_counter()
    report = {
        "suite_1_kikuchi": run_suite_1(),
        "suite_2a_ladder": run_suite_2a(time_limit=args.time_limit),
        "suite_2b_joint_T": run_suite_2b(time_limit=args.time_limit),
        "wall_clock_s": round(time.perf_counter() - t_all, 1),
    }
    print(f"\nTotal active cryptanalysis audit wall-clock time: {report['wall_clock_s']:.1f}s")

    out_path = write_result(
        "kikuchi_audit",
        report,
        out_path=Path(args.out),
        require_clean=args.require_clean,
    )
    print(f"JSON report written to {out_path}")


if __name__ == "__main__":
    main()
