"""Shared statistical scoring helpers for Red Team distinguishers."""

import numpy as np


def compute_auroc(scores: np.ndarray, labels: np.ndarray) -> float:
    """Exact rank-based Mann-Whitney U AUROC (0.50 = blind, 0.0 or 1.0 = total break)."""
    order = np.argsort(scores, kind="mergesort")
    sorted_scores = scores[order]
    ranks = np.empty(len(scores), dtype=np.float64)
    n_total = len(scores)
    i = 0
    while i < n_total:
        j = i + 1
        while j < n_total and sorted_scores[j] == sorted_scores[i]:
            j += 1
        ranks[order[i:j]] = 0.5 * (i + j - 1) + 1.0
        i = j

    n_pos = int(np.sum(labels == 1))
    n_neg = int(np.sum(labels == 0))
    u = np.sum(ranks[labels == 1]) - n_pos * (n_pos + 1) / 2.0
    return float(u / (n_pos * n_neg))


def folded_auroc(auroc: float) -> float:
    """Effective distinguisher AUROC after accounting for inverted (bleach-stain) leaks."""
    return max(auroc, 1.0 - auroc)


def tail_precision(scores: np.ndarray, labels: np.ndarray, frac: float = 0.01) -> float:
    """Precision among the highest scores, breaking ties by original row order."""
    scores = np.asarray(scores, dtype=np.float64)
    labels = np.asarray(labels)
    if scores.ndim != 1 or scores.shape != labels.shape or not scores.size or not 0 < frac <= 1:
        raise ValueError("Expected nonempty, aligned vectors and a fraction in (0, 1]")
    count = max(1, int(scores.size * frac))
    order = np.argsort(-scores, kind="mergesort")
    return float(np.mean(labels[order[:count]] == 1))


def nonzero_tail(scores: np.ndarray, labels: np.ndarray, name: str) -> dict:
    """Measure precision and coverage of a positive-count beacon."""
    selected = scores > 0
    count = int(selected.sum())
    return {
        f"nonzero_precision_{name}": float(np.mean(labels[selected] == 1)) if count else None,
        f"nonzero_count_{name}": count,
    }


def max_eigvec_auroc(eig_sq_cols: np.ndarray, labels: np.ndarray) -> float:
    """Best single-mode localization AUROC across columns of squared eigenvector energies."""
    if eig_sq_cols.shape[1] == 0:
        return 0.5
    return max(compute_auroc(eig_sq_cols[:, j], labels) for j in range(eig_sq_cols.shape[1]))


def ipr_ratio(vec: np.ndarray) -> float:
    """Inverse Participation Ratio normalized by delocalized Gaussian baseline (3/m)."""
    norm = np.linalg.norm(vec)
    if norm < 1e-12:
        return 1.0
    unit = vec / norm
    m = len(unit)
    return float(np.sum(np.abs(unit) ** 4) / (3.0 / m))
