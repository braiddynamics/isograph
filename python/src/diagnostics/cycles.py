"""Aggregate short simple-cycle diagnostics for a labeled bipartite graph."""

import numpy as np
from scipy.sparse import csr_matrix

from .metrics import compute_auroc


def _neighbors(matrix: csr_matrix) -> np.ndarray:
    counts = np.diff(matrix.indptr)
    width = int(counts.max(initial=0))
    table = np.full((matrix.shape[0], width), -1, dtype=np.int32)
    valid = np.arange(width)[None, :] < counts[:, None]
    table[valid] = matrix.indices
    return table


def _half_paths(starts, forbidden_columns, row_neighbors, col_neighbors):
    """Enumerate simple alternating paths of length two through four."""
    paths = starts[:, None]
    owners = np.arange(len(starts), dtype=np.int32)
    for length in range(1, 5):
        table = row_neighbors if length % 2 else col_neighbors
        nxt = table[paths[:, -1]]
        allowed = nxt >= 0
        for earlier in range(length % 2, length, 2):
            allowed &= nxt != paths[:, earlier, None]
        if length % 2 and forbidden_columns is not None:
            allowed &= nxt != forbidden_columns[owners, None]
        parent, slot = np.nonzero(allowed)
        paths = np.column_stack((paths[parent], nxt[parent, slot]))
        owners = owners[parent]
        if length >= 2:
            yield paths, owners


def _join_halves(left, right, right_owner, closing_cols, pair_indices, num_pairs):
    """Count joined paths that meet only at the midpoint and avoid the closing column."""
    order = np.argsort(left[:, -1])
    ends = left[order, -1]
    low = np.searchsorted(ends, right[:, -1], side="left")
    high = np.searchsorted(ends, right[:, -1], side="right")
    count = high - low
    matched = np.flatnonzero(count)
    right_indices = np.repeat(matched, count[matched])
    offsets = np.cumsum(count[matched]) - count[matched]
    relative = np.arange(right_indices.size) - np.repeat(offsets, count[matched])
    left_paths = left[order[low[right_indices] + relative]]
    right_paths = right[right_indices]
    owners = right_owner[right_indices]
    keep = np.all(left_paths[:, 1::2] != closing_cols[owners, None], axis=1)
    for i in range(left_paths.shape[1] - 1):
        for j in range(i % 2, right_paths.shape[1] - 1, 2):
            keep &= left_paths[:, i] != right_paths[:, j]
    return np.bincount(pair_indices[owners[keep]], minlength=num_pairs)


def _anchor_counts(anchor, row_neighbors, col_neighbors):
    columns = row_neighbors[anchor]
    columns = columns[columns >= 0]
    adjacent = col_neighbors[columns]
    valid = (adjacent >= 0) & (adjacent != anchor)
    end_rows = adjacent[valid]
    closing_cols = np.broadcast_to(columns[:, None], adjacent.shape)[valid]
    neighbors, pair_indices = np.unique(end_rows, return_inverse=True)
    left_paths = _half_paths(np.array([anchor], dtype=np.int32), None, row_neighbors, col_neighbors)
    right_paths = _half_paths(end_rows, closing_cols, row_neighbors, col_neighbors)
    counts = np.column_stack([
        _join_halves(left, right, owner, closing_cols, pair_indices, len(neighbors))
        for (left, _), (right, owner) in zip(left_paths, right_paths)
    ])
    return neighbors, counts


def nb_1hop_cycle_attack(
    A: csr_matrix, V_rows: np.ndarray, sample_anchors: int = 400, rng: np.random.Generator | None = None,
) -> dict:
    """Evaluate exact simple 6/8/10-cycle scores against known block labels.

    Each neighbor pair is counted once. Counts include all possible closing
    columns shared by that pair. The audit returns aggregate metrics.
    """
    A = A.tocsr()
    if not A.has_canonical_format:
        A = A.copy()
        A.sum_duplicates()
    if not np.all(A.data == 1) or V_rows.ndim != 2 or not V_rows.size or sample_anchors < 1:
        raise ValueError("Expected a binary biadjacency, nonempty blocks, and a positive sample size")
    flat = V_rows.ravel()
    if np.any((flat < 0) | (flat >= A.shape[0])) or np.unique(flat).size != flat.size:
        raise ValueError("Expected disjoint in-range block rows")
    rng = np.random.default_rng(10) if rng is None else rng
    row_neighbors, col_neighbors = _neighbors(A), _neighbors(A.T.tocsr())
    block = np.full(A.shape[0], -1, dtype=int)
    block[flat] = np.repeat(np.arange(len(V_rows)), V_rows.shape[1])
    anchors = rng.choice(flat, size=min(sample_anchors, flat.size), replace=False)
    all_counts, all_labels, top3, baseline = [], [], [], []
    for u in anchors:
        neighbors, counts = _anchor_counts(int(u), row_neighbors, col_neighbors)
        if not neighbors.size:
            continue
        labels = block[neighbors] == block[u]
        all_counts.append(counts)
        all_labels.append(labels)
        features = (counts[:, 1], counts[:, 2], counts[:, 1] + counts[:, 2])
        ties = rng.random((len(features), len(labels)))
        top3.append([labels[np.lexsort((noise, -score))[:3]].mean()
                     for score, noise in zip(features, ties)])
        baseline.append(labels.mean())
    if not all_counts:
        raise ValueError("No sampled anchors have a row neighbor")
    counts, labels = np.concatenate(all_counts), np.concatenate(all_labels)
    positive = int(labels.sum())
    result = {"anchors": len(top3), "pairs": int(labels.size), "positive_pairs": positive,
              "top3_baseline": float(np.mean(baseline))}
    for i, length in enumerate((6, 8, 10)):
        scores = counts[:, i]
        result[f"auroc_nb{length}"] = compute_auroc(scores, labels) if 0 < positive < labels.size else None
        result[f"nb{length}_mean_pos"] = float(scores[labels].mean()) if positive else None
        result[f"nb{length}_mean_bg"] = float(scores[~labels].mean()) if positive < labels.size else None
    positive_tail = counts[:, 1] >= 1
    result["nb8_pos_tail_prec"] = float(labels[positive_tail].mean()) if positive_tail.any() else None
    for name, precision in zip(("nb8", "nb10", "comb"), np.mean(top3, axis=0)):
        result[f"top3_prec_{name}"] = float(precision)
    return result
