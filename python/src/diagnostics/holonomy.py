"""Flat-holonomy red team attack detecting planted 4-cycles and 6-cycles over GF(256)*."""

from collections import defaultdict
import numpy as np

from ..archive.gf256 import GF_LOG
from .metrics import compute_auroc, nonzero_tail, tail_precision


def holonomy_attack(
    H_cols: np.ndarray,
    H_vals: np.ndarray,
    n: int,
    planted_mask: np.ndarray,
) -> dict:
    """Count exact flat 4-cycle and 6-cycle holonomies per row and score via AUROC."""
    m, d = H_cols.shape
    col_rows = [[] for _ in range(n)]
    row_cols = [[] for _ in range(m)]

    for r in range(m):
        for idx in range(d):
            c = int(H_cols[r, idx])
            lw = int(GF_LOG[int(H_vals[r, idx])])
            col_rows[c].append((r, lw))
            row_cols[r].append((c, lw))

    hol4_counts = np.zeros(m, dtype=np.float64)
    for i in range(m):
        buckets = defaultdict(int)
        for c1, lw_i1 in row_cols[i]:
            for j, lw_j1 in col_rows[c1]:
                if j == i:
                    continue
                ratio = (lw_i1 - lw_j1) % 255
                buckets[(j, ratio)] += 1
        hol4_counts[i] = sum(
            cnt * (cnt - 1) // 2 for cnt in buckets.values() if cnt >= 2
        )

    hol6_counts = np.zeros(m, dtype=np.float64)
    for i in range(m):
        buckets = defaultdict(list)
        for c1, lw_i1 in row_cols[i]:
            for j, lw_j1 in col_rows[c1]:
                if j == i:
                    continue
                diff_ij = lw_i1 - lw_j1
                for c2, lw_j2 in row_cols[j]:
                    if c2 == c1:
                        continue
                    phase = (diff_ij + lw_j2) % 255
                    buckets[(c2, phase)].append((c1, j))

        total = 0
        for entries in buckets.values():
            if len(entries) < 2:
                continue
            for a in range(len(entries)):
                c1, j = entries[a]
                for b in range(a + 1, len(entries)):
                    c3, r = entries[b]
                    if c1 != c3 and j != r:
                        total += 1
        hol6_counts[i] = total

    is_planted = planted_mask == 1
    return {
        **nonzero_tail(hol4_counts, planted_mask, "hol4"),
        **nonzero_tail(hol6_counts, planted_mask, "hol6"),
        "p01_hol4": tail_precision(hol4_counts, planted_mask),
        "p01_hol6": tail_precision(hol6_counts, planted_mask),
        "auroc_hol4": compute_auroc(hol4_counts, planted_mask),
        "auroc_hol6": compute_auroc(hol6_counts, planted_mask),
        "auroc_hol_comb": compute_auroc(hol4_counts + hol6_counts, planted_mask),
        "hol4_mean_planted": float(hol4_counts[is_planted].mean()),
        "hol4_mean_bg": float(hol4_counts[~is_planted].mean()),
        "hol6_mean_planted": float(hol6_counts[is_planted].mean()),
        "hol6_mean_bg": float(hol6_counts[~is_planted].mean()),
    }
