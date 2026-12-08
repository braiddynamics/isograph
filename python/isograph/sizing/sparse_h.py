"""Sparse-H-aware ISD linear-algebra cost model for row-3 H + dense T."""

from __future__ import annotations

from functools import cache
import math
from typing import Any

from .dumer import _log_comb


def _m4ri_vec_ops(n_len: int, k_dim: int, r: int) -> float:
    """Exact M4RI vector-operation count matching CryptographicEstimators 2.1.1."""
    try:
        from cryptographic_estimators.SDEstimator.sd_helper import _gaussian_elimination_complexity

        return float(_gaussian_elimination_complexity(n_len, k_dim, r))
    except ImportError:
        pass
    # Identical closed form from CryptographicEstimators sd_helper._gaussian_elimination_complexity
    if r != 0:
        return (
            (n_len - k_dim) ** 2
            + 2 ** r * (n_len - k_dim)
            + int(n_len - k_dim - r) * (n_len - k_dim) * n_len / r
        )
    return float((n_len - k_dim) ** 2)


@cache
def _optimal_m4ri_r(n_len: int, k_dim: int) -> int:
    best_r, best_cost = 0, math.inf
    for r in range(n_len - k_dim):
        if r >= best_cost:
            break
        cost = math.log2(_m4ri_vec_ops(n_len, k_dim, r))
        if cost < best_cost:
            best_r, best_cost = r, cost
    return best_r


def sparse_h_isd_estimate(
    n: int,
    m: int,
    d_msg: int,
    w_ct: int,
    *,
    ct_bit1: float | None = None,
    ct_bit0: float | None = None,
    ct_prange_bit1: float | None = None,
    ct_prange_bit0: float | None = None,
) -> dict[str, Any]:
    """Quantify per-iteration LA reduction from row-3 sparsity of H plus dense T.

    Compares three sparse-H linear-algebra models against dense M4RI (bit=1 / bit=0),
    textbook dense GE (K^3 / log2 K), and amortized single-column swaps (16 * m):
      1. Standard sparse Wiedemann on K x K (K = n + d_msg): 3 * K^2
      2. Optimistic sparse-H (row-3 on n cols) + dense T elimination: 3 * n^2 + n * d_msg^2 + d_msg^3
      3. Full Schur-complement (d_msg + 1)-RHS Wiedemann on H_I + dense d_msg^3 solve:
         3 * (d_msg + 1) * n^2 + d_msg^3
    """
    dim_ct = n + d_msg
    if not (0 < dim_ct < m and 0 <= w_ct <= m - dim_ct and d_msg >= 0):
        raise ValueError("Expected 0 < n + d_msg < m and 0 <= w_ct <= m - (n + d_msg)")

    prange_hit = _log_comb(m, w_ct) - _log_comb(m - dim_ct, w_ct)

    r_opt = _optimal_m4ri_r(m, dim_ct)
    m4ri_vec_ops = _m4ri_vec_ops(m, dim_ct, r_opt)
    log2_m4ri_vecops = math.log2(m4ri_vec_ops)
    log2_m4ri_bitops = log2_m4ri_vecops + math.log2(m)
    log2_dense_textbook = math.log2((dim_ct ** 3) / math.log2(dim_ct))

    log2_sparse_wied_std = math.log2(3.0 * (dim_ct ** 2))
    sparse_h_opt_ops = 3.0 * (n ** 2) + n * (d_msg ** 2) + (d_msg ** 3)
    log2_sparse_h_opt = math.log2(sparse_h_opt_ops)
    sparse_h_schur_ops = 3.0 * (d_msg + 1) * (n ** 2) + (d_msg ** 3)
    log2_sparse_h_schur = math.log2(sparse_h_schur_ops)
    log2_amortized_swap = math.log2(16.0 * m)

    la_reduction_opt_vs_m4ri_bit1 = log2_m4ri_bitops - log2_sparse_h_opt
    la_reduction_schur_vs_m4ri_bit1 = log2_m4ri_bitops - log2_sparse_h_schur
    la_reduction_opt_vs_dense = log2_dense_textbook - log2_sparse_h_opt
    sparse_vs_amortized_gap = log2_sparse_h_opt - log2_amortized_swap

    fixed_sparse_ge = prange_hit + log2_sparse_wied_std
    fixed_sparse_h_opt_ge = prange_hit + log2_sparse_h_opt
    fixed_sparse_h_schur_ge = prange_hit + log2_sparse_h_schur
    fixed_dense_ge = prange_hit + log2_dense_textbook

    result: dict[str, Any] = {
        "dim_ct": dim_ct,
        "prange_hit_bits": prange_hit,
        "m4ri_r_opt": r_opt,
        "log2_m4ri_vecops_per_iter": log2_m4ri_vecops,
        "log2_m4ri_bitops_per_iter": log2_m4ri_bitops,
        "log2_dense_textbook_per_iter": log2_dense_textbook,
        "log2_sparse_wied_std_per_iter": log2_sparse_wied_std,
        "log2_sparse_h_opt_per_iter": log2_sparse_h_opt,
        "log2_sparse_h_schur_per_iter": log2_sparse_h_schur,
        "log2_amortized_swap_per_iter": log2_amortized_swap,
        "la_reduction_opt_vs_m4ri_bit1_bits": la_reduction_opt_vs_m4ri_bit1,
        "la_reduction_schur_vs_m4ri_bit1_bits": la_reduction_schur_vs_m4ri_bit1,
        "la_reduction_opt_vs_dense_bits": la_reduction_opt_vs_dense,
        "sparse_h_opt_minus_amortized_swap_bits": sparse_vs_amortized_gap,
        "fixed_sparse_ge_std": fixed_sparse_ge,
        "fixed_sparse_h_opt_ge": fixed_sparse_h_opt_ge,
        "fixed_sparse_h_schur_ge": fixed_sparse_h_schur_ge,
        "fixed_dense_ge": fixed_dense_ge,
    }
    if ct_prange_bit1 is not None:
        result["sdest_prange_bit1"] = ct_prange_bit1
    if ct_prange_bit0 is not None:
        result["sdest_prange_bit0"] = ct_prange_bit0
    if ct_bit1 is not None:
        result["sdest_best_bit1"] = ct_bit1
        result["sparse_h_opt_ge_minus_sdest_bit1"] = fixed_sparse_h_opt_ge - ct_bit1
    if ct_bit0 is not None:
        result["sdest_best_bit0"] = ct_bit0
        result["sparse_h_opt_ge_minus_sdest_bit0"] = fixed_sparse_h_opt_ge - ct_bit0
    if ct_bit1 is not None and ct_bit0 is not None:
        result["bit1_minus_bit0_gap"] = ct_bit1 - ct_bit0
    return result
