"""Combinatorial motif detectors: degree spread, 4-cycles, 2-step Q, exact simple 6-cycles."""

import numpy as np
from scipy.sparse import csr_matrix

from .metrics import compute_auroc, nonzero_tail, tail_precision


def _exact_simple_6cycles_per_row(
    A: csr_matrix, M: csr_matrix, Q: csr_matrix, *, diag_m3: np.ndarray | None = None,
) -> np.ndarray:
    """
    Exact count of simple 6-cycles passing through each row vertex in bipartite graph A.
    Uses M = A A^T - diag(A A^T) and Q = max(0, M - 1):
        c6(i) = 1/2 * [ (M^3)_ii - T1(i) - 2*(P (deg_c - 3))_i - (A s)_i ]
    where P = A * (Q A), s_c = sum_i P_{ic}, T1(i) = sum_{c in N(i)} (deg_c - 1)(deg_c - 2).
    """
    if diag_m3 is None:
        M2 = (M @ M).tocsr()
        diag_m3 = np.asarray(M.multiply(M2).sum(axis=1)).ravel()

    deg_c = np.asarray(A.sum(axis=0)).ravel()
    t1 = A.dot((deg_c - 1.0) * (deg_c - 2.0))

    P = A.multiply((Q @ A).tocsr())
    s_c = np.asarray(P.sum(axis=0)).ravel()
    t2 = 2.0 * P.dot(deg_c - 3.0) + A.dot(s_c)

    c6 = 0.5 * (diag_m3 - t1 - t2)
    assert c6.min() >= -1e-5, f"6-cycle identity bug: min={c6.min()}"
    return np.rint(np.maximum(0.0, c6))


def motif_counts(A: csr_matrix) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Return per-row 4-cycle, excess-overlap, and simple 6-cycle scores."""

    M = (A @ A.T).tocsr()
    M.setdiag(0)
    M.eliminate_zeros()

    # Exact simple 4-cycles per row: sum_{j != i} M_ij (M_ij - 1) / 2
    M_c4 = M.copy()
    M_c4.data = M_c4.data * (M_c4.data - 1.0) * 0.5
    c4_counts = np.asarray(M_c4.sum(axis=1)).ravel()

    # 2-step excess overlap Q = max(0, M - 1)
    Q = M.copy()
    Q.data -= 1.0
    Q.eliminate_zeros()
    q_scores = np.asarray(Q.sum(axis=1)).ravel() if Q.nnz > 0 else np.zeros(A.shape[0])

    # Exact simple 6-cycles per row
    c6_counts = _exact_simple_6cycles_per_row(A, M, Q)

    return c4_counts, q_scores, c6_counts


def motif_attack(
    A: csr_matrix, planted_mask: np.ndarray, *, counts: tuple[np.ndarray, np.ndarray, np.ndarray] | None = None,
) -> dict:
    """Run degree, 4-cycle, 2-step excess overlap (Q), and exact simple 6-cycle detectors."""
    col_degs = np.asarray(A.sum(axis=0)).ravel()
    deg_spread = int(col_degs.max() - col_degs.min())
    c4_counts, q_scores, c6_counts = motif_counts(A) if counts is None else counts
    is_planted = planted_mask == 1
    return {
        "deg_spread": deg_spread,
        **nonzero_tail(c4_counts, planted_mask, "c4"),
        **nonzero_tail(c6_counts, planted_mask, "c6"),
        "p01_c4": tail_precision(c4_counts, planted_mask),
        "p01_c6": tail_precision(c6_counts, planted_mask),
        "auroc_c4": compute_auroc(c4_counts, planted_mask),
        "auroc_q": compute_auroc(q_scores, planted_mask),
        "auroc_c6": compute_auroc(c6_counts, planted_mask),
        "c4_mean_planted": float(c4_counts[is_planted].mean()),
        "c4_mean_bg": float(c4_counts[~is_planted].mean()),
        "c6_mean_planted": float(c6_counts[is_planted].mean()),
        "c6_mean_bg": float(c6_counts[~is_planted].mean()),
    }
