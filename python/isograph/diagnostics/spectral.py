"""Spectral geometry attacks: Laplacian Phi_K (SVD) and Hashimoto Non-Backtracking."""

import math
import numpy as np
from scipy.sparse import bmat, csr_matrix, diags, eye
from scipy.sparse.linalg import LinearOperator, eigs, svds

from .metrics import compute_auroc, ipr_ratio, max_eigvec_auroc, tail_precision


def normalized_spectral_edges(A: csr_matrix, planted_mask: np.ndarray, modes: int = 16) -> dict:
    """Compare labeled row energies at both nontrivial edges of the normalized walk."""
    row_degree = np.asarray(A.sum(axis=1), dtype=float).ravel()
    col_degree = np.asarray(A.sum(axis=0), dtype=float).ravel()
    if min(row_degree.min(), col_degree.min()) <= 0 or not 0 < modes < min(A.shape) - 1:
        raise ValueError("Expected positive degrees and enough dimensions for the requested modes")
    normalized = diags(row_degree**-0.5) @ A @ diags(col_degree**-0.5)
    start = np.random.default_rng(0).standard_normal(min(A.shape))
    results = {}
    for name, which in (("top", "LM"), ("bottom", "SM")):
        rows, sigma, _ = svds(normalized, k=modes + 1, which=which, v0=start, tol=1e-8)
        order = np.argsort(sigma)
        if which == "LM":
            order = order[::-1]
        keep = order[(sigma[order] > 1e-8) & (sigma[order] < 1 - 1e-8)][:modes]
        if keep.size != modes:
            raise ValueError("Insufficient nontrivial singular modes at the requested edge")
        energy = np.sum(rows[:, keep]**2, axis=1)
        results[name] = {
            "auroc": compute_auroc(energy, planted_mask),
            "singular_values": sigma[keep].tolist(),
            "lazy_walk_eigenvalues": ((1 - sigma[keep]) / 2).tolist(),
        }
    return results


def laplacian_phi_attack(
    A: csr_matrix,
    planted_mask: np.ndarray,
    first_vantage: np.ndarray,
    d: int,
    c_avg: float,
    k_emb: int = 16,
) -> dict:
    """Centered biadjacency SVD (Laplacian spectral embedding Phi_K)."""
    m, n = A.shape
    mean_val = d / n
    centered_op = LinearOperator(
        shape=(m, n),
        matvec=lambda v: A.dot(v) - mean_val * np.sum(v),
        rmatvec=lambda u: A.T.dot(u) - mean_val * np.sum(u),
        dtype=np.float64,
    )

    k_eff = min(k_emb, n - 2)
    U_k, s_k, _ = svds(centered_op, k=k_eff)
    order = np.argsort(s_k)[::-1]
    s_k = s_k[order]
    U_k = U_k[:, order]

    U_sq = U_k ** 2
    phi_energy = np.sum(U_sq, axis=1)
    return {
        "sigma_top": float(s_k[0]),
        "sigma_bulk": math.sqrt(max(1.0, d - 1.0)) + math.sqrt(max(1.0, c_avg - 1.0)),
        "phi_ipr_ratio": ipr_ratio(U_k[:, 0]),
        "auroc_phi_all": compute_auroc(phi_energy, planted_mask),
        "auroc_phi_single": max_eigvec_auroc(U_sq, first_vantage),
        "p01_phi": tail_precision(phi_energy, planted_mask),
    }


def joint_spectral_audit(
    A: csr_matrix, injection: np.ndarray, planted_mask: np.ndarray, k_eigs: int = 12,
) -> dict:
    """Audit centered [H | injection], scaling blocks to equal total squared energy."""
    m, n = A.shape
    graph_mean = np.asarray(A.mean(axis=0)).ravel()
    dense = injection.astype(np.float64)
    dense -= dense.mean(axis=0)
    graph_energy = float(A.multiply(A).sum()) - m * float(graph_mean @ graph_mean)
    dense_energy = float(np.vdot(dense, dense))
    if dense_energy:
        dense *= math.sqrt(graph_energy / dense_energy)

    def matvec(v: np.ndarray) -> np.ndarray:
        v = v.ravel()
        return A @ v[:n] - graph_mean @ v[:n] + dense @ v[n:]

    def rmatvec(u: np.ndarray) -> np.ndarray:
        u = u.ravel()
        return np.concatenate((A.T @ u - graph_mean * u.sum(), dense.T @ u))

    op = LinearOperator((m, n + dense.shape[1]), matvec=matvec, rmatvec=rmatvec, dtype=np.float64)
    k = min(k_eigs, min(op.shape) - 1)
    start = np.random.default_rng(0).standard_normal(min(op.shape))
    vectors, singular_values, _ = svds(op, k=k, v0=start)
    scores = np.sum(vectors**2, axis=1)
    return {
        "sigma_top": float(singular_values.max()),
        "auroc": compute_auroc(scores, planted_mask),
        "p01": tail_precision(scores, planted_mask),
    }


def _biregular_hashimoto_modes(A: csr_matrix, d: int, c: int, count: int) -> tuple[list, list]:
    """Map extreme singular triplets to non-backtracking modes on a biregular graph."""
    k = min(count + 1, min(A.shape) - 1)
    start = np.random.default_rng(0).standard_normal(min(A.shape))
    candidates = []
    for which in ("LM", "SM"):
        rows, singular, _ = svds(A, k=k, which=which, v0=start, tol=1e-7)
        for sigma, u in zip(singular, rows.T):
            if abs(u.sum()) / math.sqrt(len(u)) > 0.85 or sigma < 1e-10:
                continue
            # z = mu^2 solves (z + d - 1)(z + c - 1) = z sigma^2.
            linear = d + c - 2 - sigma**2
            product = (d - 1) * (c - 1)
            discriminant = linear**2 - 4 * product
            radius = (math.sqrt((abs(linear) + math.sqrt(discriminant)) / 2)
                      if discriminant > 0 else product**0.25)
            candidates.append((radius, float(sigma), u**2))

    # Inside the bulk, all moduli tie. Prefer larger singular values.
    candidates.sort(key=lambda item: (item[0], item[1]), reverse=True)
    kept = candidates[:count]
    return [item[0] for item in kept], [item[2] for item in kept]


def hashimoto_attack(
    A: csr_matrix,
    planted_mask: np.ndarray,
    first_vantage: np.ndarray,
    d: int,
    c_avg: float,
    k_eigs: int = 24,
    biregular_svd: bool = False,
    which: str = "LM",
) -> dict:
    """
    Non-backtracking (Hashimoto) spectral attack via the Ihara-Bass 2(m+n) block operator:
        K = [[0, D - I], [-I, A_bip]]
    Non-trivial eigenvectors' bottom m coordinates yield vertex-level non-backtracking modes.
    """
    m, n = A.shape
    if biregular_svd:
        if not (np.all(np.asarray(A.sum(axis=1)) == d) and np.all(np.asarray(A.sum(axis=0)) == c_avg)):
            raise ValueError("The singular-value Hashimoto audit requires a biregular graph")
        values, squared = _biregular_hashimoto_modes(A, d, int(c_avg), k_eigs)
        return _hashimoto_scores(values, squared, planted_mask, first_vantage, d, c_avg)

    N = m + n
    adj_bip = bmat([[None, A], [A.T, None]], format="csr")
    deg = np.asarray(adj_bip.sum(axis=1)).ravel()
    D_minus_I = diags(deg - 1.0, format="csr")
    neg_I = -eye(N, format="csr")
    K = bmat([[None, D_minus_I], [neg_I, adj_bip]], format="csr")

    k_req = min(k_eigs, 2 * N - 4)
    vals, vecs = eigs(K, k=k_req, which=which, tol=1e-4, maxiter=4000)
    order = np.argsort(np.abs(vals))[::-1]
    vals = vals[order]
    vecs = vecs[:, order]

    kept_vals = []
    kept_sq = []
    seen_sigs = set()

    for j in range(len(vals)):
        y_rows = vecs[N : N + m, j]
        norm_r = float(np.linalg.norm(y_rows))
        if norm_r < 1e-12:
            continue
        # Strip trivial bipartite Perron-Frobenius modes (+/- sqrt((d-1)(c-1)))
        uniform_corr = abs(np.sum(y_rows)) / (math.sqrt(m) * norm_r)
        if uniform_corr > 0.85:
            continue

        # Deduplicate (+/- mu, conjugate) quartets that share identical |y_rows|^2
        mu = vals[j]
        sig = (round(float(abs(mu)), 4), round(float(abs(mu.real)), 4))
        if sig in seen_sigs:
            continue
        seen_sigs.add(sig)

        unit_sq = (np.abs(y_rows) / norm_r) ** 2
        kept_vals.append(abs(mu))
        kept_sq.append(unit_sq)

    return _hashimoto_scores(kept_vals, kept_sq, planted_mask, first_vantage, d, c_avg)


def _hashimoto_scores(kept_vals, kept_sq, planted_mask, first_vantage, d, c_avg) -> dict:
    r_bulk = ((max(1.0, d - 1.0)) * (max(1.0, c_avg - 1.0))) ** 0.25
    if not kept_sq:
        return {
            "nb_top": 0.0,
            "nb_bulk": r_bulk,
            "nb_ipr_ratio": 1.0,
            "auroc_nb_all": 0.5,
            "auroc_nb_single": 0.5,
            "p01_nb": tail_precision(np.zeros_like(planted_mask), planted_mask),
            "nb_modes_kept": 0,
        }

    Y_sq = np.column_stack(kept_sq)
    nb_energy = np.sum(Y_sq, axis=1)
    return {
        "nb_top": float(kept_vals[0]),
        "nb_bulk": r_bulk,
        "nb_ipr_ratio": ipr_ratio(np.sqrt(Y_sq[:, 0])),
        "auroc_nb_all": compute_auroc(nb_energy, planted_mask),
        "auroc_nb_single": max_eigvec_auroc(Y_sq, first_vantage),
        "p01_nb": tail_precision(nb_energy, planted_mask),
        "nb_modes_kept": len(kept_sq),
    }
