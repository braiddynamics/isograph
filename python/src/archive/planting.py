"""Planted vantage-point topologies for combinatorial expanders over GF(256)."""

import math
import numpy as np

from .gf256 import gf_inv, gf_left_kernel_vector, gf_mul_scalar
from ..graphs import (
    fill_background_stubs,
    init_column_budget,
    inject_matched_double_edges,
    sample_bipartite_3regular_bethe,
    sample_d_regular_host,
)


def _plant_even_cover_block(
    S: np.ndarray,
    d: int,
    rem_deg: np.ndarray,
    H_cols: np.ndarray,
    H_vals: np.ndarray,
    rng: np.random.Generator,
    target_doubles: int = 0,
) -> np.ndarray:
    """Plant a (d, 2)-even-cover block on rows S, returning full-support kernel vector v."""
    k = len(S)
    p = (k * d) // 2
    eligible = np.where(rem_deg >= 2)[0]
    if len(eligible) < p:
        raise ValueError("Insufficient column degree budget for even_cover.")

    probs = rem_deg[eligible].astype(np.float64)
    probs /= probs.sum()
    chosen_cols = rng.choice(eligible, size=p, replace=False, p=probs)
    rem_deg[chosen_cols] -= 2

    reg_edges = sample_d_regular_host(k, d, rng)
    if target_doubles > 0:
        reg_edges = inject_matched_double_edges(reg_edges, k, target_doubles, rng)

    v_vec = rng.integers(1, 256, size=k, dtype=np.uint8)
    row_fill = [0] * k
    for edge_idx, (a, b) in enumerate(reg_edges):
        col = int(chosen_cols[edge_idx])
        w_a = int(rng.integers(1, 256))
        w_b = gf_mul_scalar(gf_mul_scalar(w_a, int(v_vec[a])), gf_inv(int(v_vec[b])))

        H_cols[S[a], row_fill[a]] = col
        H_vals[S[a], row_fill[a]] = w_a
        row_fill[a] += 1

        H_cols[S[b], row_fill[b]] = col
        H_vals[S[b], row_fill[b]] = w_b
        row_fill[b] += 1

    return v_vec


def _plant_bethe_triple_block(
    S: np.ndarray,
    rem_deg: np.ndarray,
    H_cols: np.ndarray,
    H_vals: np.ndarray,
    rng: np.random.Generator,
    target_c4: int = 0,
) -> np.ndarray:
    """Plant a (3, 3)-regular Bethe triple-cover block on rows S."""
    k = len(S)
    eligible = np.where(rem_deg >= 3)[0]
    if len(eligible) < k:
        raise ValueError("Insufficient column degree budget for bethe_triple.")

    probs = rem_deg[eligible].astype(np.float64)
    probs /= probs.sum()
    chosen_cols = rng.choice(eligible, size=k, replace=False, p=probs)
    rem_deg[chosen_cols] -= 3

    edges = sample_bipartite_3regular_bethe(k, target_c4=target_c4, rng=rng)
    col_to_rows: list[list[int]] = [[] for _ in range(k)]
    for u_loc, c_loc in edges:
        col_to_rows[c_loc].append(u_loc)

    v_vec = rng.integers(1, 256, size=k, dtype=np.uint8)
    row_fill = [0] * k
    for c_loc in range(k):
        a, b, r = col_to_rows[c_loc]
        col = int(chosen_cols[c_loc])
        while True:
            w_a = int(rng.integers(1, 256))
            w_b = int(rng.integers(1, 256))
            s = gf_mul_scalar(int(v_vec[a]), w_a) ^ gf_mul_scalar(int(v_vec[b]), w_b)
            if s != 0:
                break
        w_r = gf_mul_scalar(s, gf_inv(int(v_vec[r])))

        for loc_row, w_val in ((a, w_a), (b, w_b), (r, w_r)):
            H_cols[S[loc_row], row_fill[loc_row]] = col
            H_vals[S[loc_row], row_fill[loc_row]] = w_val
            row_fill[loc_row] += 1

    return v_vec


def _plant_shrinking_block(
    S: np.ndarray,
    d: int,
    rem_deg: np.ndarray,
    H_cols: np.ndarray,
    H_vals: np.ndarray,
    rng: np.random.Generator,
) -> np.ndarray:
    """Plant a naive shrinking set (|Gamma(S)| = k - 1) on rows S."""
    k = len(S)
    p = k - 1
    min_needed = math.ceil((k * d) / p) + 1
    eligible = np.where(rem_deg >= min_needed)[0]
    if len(eligible) < p:
        raise ValueError("Insufficient column degree budget for shrinking mode.")

    probs = rem_deg[eligible].astype(np.float64)
    probs /= probs.sum()
    chosen_cols = rng.choice(eligible, size=p, replace=False, p=probs)

    while True:
        sub_cols = np.array([rng.choice(p, size=d, replace=False) for _ in range(k)], dtype=np.int32)
        counts = np.bincount(sub_cols.ravel(), minlength=p)
        if np.any(counts > rem_deg[chosen_cols]):
            continue
        sub_vals = rng.integers(1, 256, size=(k, d), dtype=np.uint8)
        M_dense = np.zeros((k, p), dtype=np.uint8)
        for r in range(k):
            M_dense[r, sub_cols[r]] = sub_vals[r]
        v_vec = gf_left_kernel_vector(M_dense)
        if v_vec is not None:
            rem_deg[chosen_cols] -= counts
            for r in range(k):
                H_cols[S[r]] = chosen_cols[sub_cols[r]]
                H_vals[S[r]] = sub_vals[r]
            return v_vec


def plant_graph(
    n: int,
    m: int,
    d: int,
    k: int,
    L: int,
    mode: str,
    rng: np.random.Generator,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray | None]:
    """
    Construct balanced bipartite expander H with L planted vantage points.
    Modes:
      - 'null_control'       : Pure unplanted expander (fake V_rows for baseline scoring).
      - 'shrinking'          : Naive shrinking set (|Gamma(S)| = k - 1).
      - 'even_cover'         : Simple high-girth (d, 2)-even-cover (|Gamma(S)| = kd/2).
      - 'matched_even_cover' : (d, 2)-even-cover with Poisson-matched double-edges.
    """
    assert L * k < m, "Need room for background rows."
    rem_deg = init_column_budget(n, m, d, rng)
    perm_rows = rng.permutation(m)
    V_rows = np.array([perm_rows[i * k : (i + 1) * k] for i in range(L)], dtype=np.int32)

    H_cols = np.zeros((m, d), dtype=np.int32)
    H_vals = np.zeros((m, d), dtype=np.uint8)

    if mode == "null_control":
        fill_background_stubs(perm_rows, rem_deg, d, rng, H_cols, H_vals)
        V_vals = None
    else:
        bg_rows = perm_rows[L * k :]
        V_vals = np.zeros((L, k), dtype=np.uint8)
        c_avg = (m * d) / n
        lam_doubles = 0.5 * k * (d * (d - 1) / 2.0) * (2.0 * c_avg - 3.0) / m

        for i in range(L):
            S = V_rows[i]
            if mode == "shrinking":
                V_vals[i] = _plant_shrinking_block(S, d, rem_deg, H_cols, H_vals, rng)
            elif mode == "even_cover":
                V_vals[i] = _plant_even_cover_block(S, d, rem_deg, H_cols, H_vals, rng, target_doubles=0)
            elif mode == "matched_even_cover":
                t_dbl = int(rng.poisson(max(0.0, lam_doubles)))
                V_vals[i] = _plant_even_cover_block(S, d, rem_deg, H_cols, H_vals, rng, target_doubles=t_dbl)
            elif mode == "bethe_triple":
                assert d == 3, "bethe_triple requires d == 3."
                V_vals[i] = _plant_bethe_triple_block(S, rem_deg, H_cols, H_vals, rng, target_c4=0)
            elif mode == "matched_bethe_triple":
                assert d == 3, "matched_bethe_triple requires d == 3."
                lam_c4 = 6.0 * k * (c_avg - 2.0) / m
                t_c4 = int(rng.poisson(max(0.0, lam_c4)))
                V_vals[i] = _plant_bethe_triple_block(S, rem_deg, H_cols, H_vals, rng, target_c4=t_c4)
            else:
                raise ValueError(f"Unknown planting mode: {mode}")

        fill_background_stubs(bg_rows, rem_deg, d, rng, H_cols, H_vals)

    order = np.argsort(H_cols, axis=1)
    H_cols = np.take_along_axis(H_cols, order, axis=1)
    H_vals = np.take_along_axis(H_vals, order, axis=1)
    return H_cols, H_vals, V_rows, V_vals