"""Red Team v3 attacks: Order-2 Kikuchi operator and 8-cycle residual detector."""

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import LinearOperator, eigsh

from .metrics import compute_auroc, max_eigvec_auroc, tail_precision


def kikuchi_order2_attack(
    A: csr_matrix,
    planted_mask: np.ndarray,
    first_vantage: np.ndarray,
    k_eigs: int = 16,
) -> dict:
    """
    Order-2 row Kikuchi / non-backtracking Gram operator and squared-excess K2 operator.
    """
    m = A.shape[0]
    W = (A @ A.T).tocsr()
    W.setdiag(0)
    W.eliminate_zeros()

    w_bar = float(W.sum()) / (m * (m - 1))
    k_eff = min(k_eigs, m - 2)

    # Squared-excess operator K2 = (W - E[W]) o (W - E[W]) with zero diagonal, centered
    W_sq = W.power(2)
    k2_sum = float(W_sq.sum()) - 2.0 * w_bar * float(W.sum()) + (w_bar**2) * m * (m - 1)
    k2_bar = k2_sum / (m * (m - 1))

    def _k2_matvec(v: np.ndarray) -> np.ndarray:
        s = np.sum(v)
        raw = W_sq.dot(v) - 2.0 * w_bar * W.dot(v) + (w_bar**2) * (s - v)
        return raw - k2_bar * (s - v)

    K2_c = LinearOperator(shape=(m, m), matvec=_k2_matvec, dtype=np.float64)
    vals, vecs = eigsh(K2_c, k=k_eff, which="LA")
    order = np.argsort(vals)[::-1]
    vals = vals[order]
    vecs = vecs[:, order]

    V_sq = vecs**2
    energy = np.sum(V_sq, axis=1)
    return {
        "kik2_top": float(vals[0]),
        "auroc_kik2_all": compute_auroc(energy, planted_mask),
        "auroc_kik2_single": max_eigvec_auroc(V_sq, first_vantage),
        "p01_kik2": tail_precision(energy, planted_mask),
    }


def cycle8_approx_attack(
    A: csr_matrix,
    planted_mask: np.ndarray,
    c4_counts: np.ndarray | None = None,
    c6_counts: np.ndarray | None = None,
    *, diag_m4: np.ndarray | None = None,
) -> dict:
    """Score row-projection closed walks after regressing out 4- and 6-cycles."""
    if diag_m4 is None:
        M = (A @ A.T).tocsr()
        M.setdiag(0)
        M.eliminate_zeros()
        M2 = (M @ M).tocsr()
        diag_m4 = np.asarray(M2.multiply(M2).sum(axis=1)).ravel()

    cols = [np.ones(len(diag_m4), dtype=np.float64)]
    if c4_counts is not None:
        cols.append(c4_counts.astype(np.float64))
    if c6_counts is not None:
        cols.append(c6_counts.astype(np.float64))
    X = np.column_stack(cols)
    beta, _, _, _ = np.linalg.lstsq(X, diag_m4, rcond=None)
    resid = diag_m4 - X @ beta

    is_planted = planted_mask == 1
    return {
        "auroc_c8_raw": compute_auroc(diag_m4, planted_mask),
        "auroc_c8_resid": compute_auroc(resid, planted_mask),
        "p01_c8_resid": tail_precision(resid, planted_mask),
        "c8_mean_planted": float(diag_m4[is_planted].mean()),
        "c8_mean_bg": float(diag_m4[~is_planted].mean()),
    }
