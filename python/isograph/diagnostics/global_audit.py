"""Global full-graph cycle/Hashimoto trace distinguishers and (R1, P~) factorization analysis."""

from __future__ import annotations

import math
from typing import Any

import numpy as np
from scipy import stats
from scipy.sparse import csr_matrix, diags
from scipy.sparse.linalg import svds

from ..sizing.dumer import _log_comb
from .metrics import compute_auroc


def _bass_hashimoto_w_polys(d: int, c: int, max_r: int = 6) -> list[list[int]]:
    """Return integer polynomial coefficients of Q_r(c + w) in powers of w for r = 0..max_r.

    For a (d, c)-biregular bipartite graph with biadjacency A (m x n, m >= n) and
    W = A^T A - c I_n, the eigenvalues of B^2 are:
      - 1 with multiplicity |E| - m - n,
      - -(d - 1) with multiplicity m - n,
      - roots z_+, z_- of z^2 - (c + w_i - d - c + 2) z + (d - 1)(c - 1) = 0
        for each eigenvalue w_i of W.
    Thus s_0(w) = 2, s_1(w) = w - (d - 2), and
    s_r(w) = (w - (d - 2)) s_{r-1}(w) - (d - 1)(c - 1) s_{r-2}(w).
    """
    a = d - 2
    b = (d - 1) * (c - 1)
    polys: list[list[int]] = [[2], [-a, 1]]
    for r in range(2, max_r + 1):
        p1, p2 = polys[-1], polys[-2]
        cur = [0] * (r + 1)
        for deg, coeff in enumerate(p1):
            cur[deg] -= a * coeff
            cur[deg + 1] += coeff
        for deg, coeff in enumerate(p2):
            cur[deg] -= b * coeff
        polys.append(cur)
    return polys


def exact_biregular_hashimoto_traces(
    A: csr_matrix,
    d: int,
    c: int,
    *,
    max_r: int = 6,
    chunk_size: int = 1024,
    compute_spectrum: bool = True,
) -> dict[str, Any]:
    """Compute bit-exact integer Tr(B^{2r}) for 2r = 4..2*max_r and Hashimoto spectral radius.

    Uses the Bass-Hashimoto determinant identity on W = A^T A - c I_n with chunked
    exact int64 sparse products so Tr(W^2..W^6) have zero Monte Carlo or rounding error.
    """
    m, n = A.shape
    if d * m != c * n:
        raise ValueError(f"Expected biregular dimensions d*m == c*n, got {d}*{m} != {c}*{n}")
    A_int = A.astype(np.int64, copy=False)
    M = (A_int.T @ A_int).tocsr()
    W = M - diags(np.full(n, c, dtype=np.int64), format="csr", dtype=np.int64)
    W.eliminate_zeros()

    W2 = (W @ W).tocsr()
    trW: list[int] = [n, 0]
    trW.append(int((W.data.astype(np.int64) ** 2).sum()))
    if max_r >= 3:
        trW.append(int(W2.multiply(W).sum()))
    if max_r >= 4:
        trW.append(int((W2.data.astype(np.int64) ** 2).sum()))
    if max_r >= 5:
        tr5 = 0
        tr6 = 0
        for i in range(0, n, chunk_size):
            j = min(n, i + chunk_size)
            blk = (W2[i:j] @ W).tocsr()
            tr5 += int(blk.multiply(W2[i:j]).sum())
            if max_r >= 6:
                tr6 += int((blk.data.astype(np.int64) ** 2).sum())
        trW.append(tr5)
        if max_r >= 6:
            trW.append(tr6)

    polys = _bass_hashimoto_w_polys(d, c, max_r=max_r)
    num_edges = d * m
    traces: dict[int, int] = {}
    for r in range(1, max_r + 1):
        tr_qr = sum(coeff * trW[deg] for deg, coeff in enumerate(polys[r]))
        traces[2 * r] = 2 * ((num_edges - m - n) + (m - n) * (-(d - 1)) ** r + tr_qr)

    # Exact C4 and C6 for any simple bipartite graph; C8 subtracts repeated 4-cycles (exact up to O(1/n));
    # C10, C12 are trace-normalized closed non-backtracking walk counts Tr(B^{2r}) / (4r).
    c4 = traces[4] // 8
    c6 = traces[6] // 12 if max_r >= 3 else None
    c8 = (traces[8] - 8 * c4) / 16.0 if max_r >= 4 else None
    c10 = traces[10] / 20.0 if max_r >= 5 else None
    c12 = traces[12] / 24.0 if max_r >= 6 else None

    spec_info: dict[str, float] = {}
    if compute_spectrum:
        A_flt = A.astype(np.float64)
        start = np.random.default_rng(0).standard_normal(min(m, n))
        # Use deflated centered matvec (removes trivial Perron-Frobenius sqrt(d*c)) or k=2 with bounded maxiter
        _, singular, _ = svds(A_flt, k=2, which="LM", v0=start, tol=1e-3, maxiter=100)
        singular = np.sort(singular)[::-1]
        pf_sigma = math.sqrt(d * c)
        nontriv = [float(s) for s in singular if abs(s - pf_sigma) > 1e-2]
        sigma_2 = nontriv[0] if nontriv else float(singular[-1])
        # Map sigma_2 to Hashimoto eigenvalue modulus via (z + d - 1)(z + c - 1) = z * sigma^2
        linear = d + c - 2 - sigma_2 ** 2
        prod = (d - 1) * (c - 1)
        disc = linear ** 2 - 4 * prod
        mu_nontriv = (
            math.sqrt((abs(linear) + math.sqrt(disc)) / 2.0)
            if disc > 0
            else prod ** 0.25
        )
        spec_info = {
            "sigma_pf": float(singular[0]),
            "sigma_nontriv_top": sigma_2,
            "sigma_bulk_edge": math.sqrt(d - 1) + math.sqrt(c - 1),
            "mu_pf": math.sqrt(prod),
            "mu_nontriv_top": mu_nontriv,
            "mu_bulk_edge": prod ** 0.25,
        }

    return {
        "n": n,
        "m": m,
        "d": d,
        "c": c,
        "tr_B": {str(k): int(v) for k, v in traces.items() if k >= 4},
        "cycles": {
            "C4_exact": int(c4),
            "C6_exact": int(c6) if c6 is not None else None,
            "C8_trace_adj": float(c8) if c8 is not None else None,
            "C10_trace": float(c10) if c10 is not None else None,
            "C12_trace": float(c12) if c12 is not None else None,
        },
        "spectrum": spec_info,
    }


def two_sample_distinguisher_stats(
    planted_vals: list[float] | np.ndarray,
    null_vals: list[float] | np.ndarray,
) -> dict[str, Any]:
    """Compare whole-graph statistics between D_pk (planted) and D_null (degree-matched null)."""
    p = np.asarray(planted_vals, dtype=np.float64)
    u = np.asarray(null_vals, dtype=np.float64)
    p_mean, p_std = float(p.mean()), float(p.std(ddof=1)) if p.size > 1 else 0.0
    u_mean, u_std = float(u.mean()), float(u.std(ddof=1)) if u.size > 1 else 0.0
    rel_diff_pct = 100.0 * (p_mean - u_mean) / u_mean if u_mean != 0.0 else 0.0

    if p_std == 0.0 and u_std == 0.0:
        welch_p = 1.0 if p_mean == u_mean else 0.0
    else:
        welch_p = float(stats.ttest_ind(p, u, equal_var=False).pvalue)
    mw_p = float(stats.mannwhitneyu(p, u, alternative="two-sided").pvalue)

    scores = np.concatenate([p, u])
    labels = np.concatenate([np.ones(p.size, dtype=np.uint8), np.zeros(u.size, dtype=np.uint8)])
    auroc = float(compute_auroc(scores, labels))
    auroc_abs = max(auroc, 1.0 - auroc)
    detectable = bool(min(welch_p, mw_p) < 0.01 or auroc_abs > 0.70)

    return {
        "n_planted": int(p.size),
        "n_null": int(u.size),
        "planted_mean": p_mean,
        "planted_std": p_std,
        "null_mean": u_mean,
        "null_std": u_std,
        "rel_diff_pct": rel_diff_pct,
        "welch_p": welch_p,
        "mannwhitney_p": mw_p,
        "auroc": auroc,
        "auroc_sym": auroc_abs,
        "statistically_detectable": detectable,
    }


def _log2_sum_list(vals: list[float]) -> float:
    finite = [x for x in vals if math.isfinite(x)]
    if not finite:
        return -math.inf
    mx = max(finite)
    return mx + math.log2(math.fsum(2.0 ** (x - mx) for x in finite))


def gilbert_varshamov_weight(length: int, parity_bits: int) -> int:
    """Largest integer w such that sum_{j=0..w} C(length, j) <= 2^{parity_bits}."""
    log_terms: list[float] = []
    w_gv = 0
    for w in range(length // 2 + 1):
        log_terms.append(_log_comb(length, w))
        if _log2_sum_list(log_terms) <= float(parity_bits):
            w_gv = w
        else:
            break
    return w_gv


def _gf2_rank_packed(M_bits: np.ndarray) -> int:
    rows, cols = M_bits.shape
    pad = (-cols) % 64
    M_pad = np.pad(M_bits, ((0, 0), (0, pad))) if pad else M_bits
    words = np.packbits(M_pad, axis=1, bitorder="little").view("<u8").copy()
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        w_idx = c >> 6
        bit = np.uint64(1) << np.uint64(c & 63)
        hits = np.flatnonzero((words[r:, w_idx] & bit) != 0)
        if hits.size == 0:
            continue
        piv = r + int(hits[0])
        if piv != r:
            words[[r, piv]] = words[[piv, r]]
        if hits.size > 1:
            words[r + hits[1:]] ^= words[r]
        r += 1
    return r


def _rm35_weight4_supports() -> np.ndarray:
    flats = set()
    for a in range(32):
        for b in range(a + 1, 32):
            for c in range(b + 1, 32):
                d = a ^ b ^ c
                if d > c:
                    flats.add((a, b, c, d))
    return np.array(sorted(flats), dtype=np.int32)


def _sample_M_var_parity(L: int, k: int, d1_max: int, rng: np.random.Generator) -> np.ndarray:
    t = 2 * L
    M = np.zeros((L, t), dtype=np.uint8)
    for b in range(L):
        cols = rng.integers(0, t, size=(k, d1_max), dtype=np.int32)
        for i in range(k):
            if np.unique(cols[i]).size < d1_max:
                cols[i] = rng.choice(t, size=d1_max, replace=False)
        coins = rng.integers(0, 2, size=k, dtype=np.uint8)
        np.bitwise_xor.at(M[b], cols[:, : d1_max - 1].ravel(), 1)
        extra_cols = cols[coins == 1, d1_max - 1]
        if extra_cols.size:
            np.bitwise_xor.at(M[b], extra_cols, 1)
    return M


def factorization_cryptanalysis(
    label: str,
    n: int,
    m: int,
    L: int,
    k: int,
    d_msg: int,
    *,
    d1_max: int = 16,
    n_trials: int = 3,
    sd_eval_fn=None,
) -> dict[str, Any]:
    """Direct cryptanalysis of the (R1, P_tilde) factorization and biased M = V R1."""
    t_cols = 2 * L
    d1_bar = d1_max - 0.5
    rho_M = 0.5 * (1.0 - (1.0 - d1_bar / L) ** k)
    w_M_exact = rho_M * t_cols
    w_M = round(w_M_exact)
    w_gv = gilbert_varshamov_weight(t_cols, d_msg)

    # Ambient coset flooding at weight == w_M and weight <= w_M
    log2_coset_at_wM = _log_comb(t_cols, w_M) - d_msg
    log2_coset_le_wM = _log2_sum_list([_log_comb(t_cols, j) for j in range(w_M + 1)]) - d_msg

    # Optional SDEstimator check on P_tilde alone: SD(2L, 2L - d_msg, w_M)
    # Note: because w_M >> w_gv, there are 2^{log2_coset_at_wM} solutions (exponential flooding),
    # so finding ANY weight-w_M solution is trivial (poly-time via random info-set) and yields
    # an ambient non-secret vector with probability 1 - 2^{-log2_coset_at_wM}.
    sd_p_tilde = None
    if sd_eval_fn is not None:
        sd_p_tilde = sd_eval_fn(t_cols, t_cols - d_msg, w_M, log2_coset_at_wM)

    # RM(3,5) weight-4 parity projections u^T M in ker^L(P_tilde)
    p_4_theory = 0.5 * (1.0 - (1.0 - d1_bar / L) ** (4 * k))
    w_4_theory = t_cols * p_4_theory
    rm_checks = _rm35_weight4_supports()
    densities, odd_fracs, uM_weights = [], [], []
    one_not_in_ker = 0
    full_rank_count = 0
    for trial in range(n_trials):
        rng = np.random.default_rng(77_000 + L + k + trial)
        M = _sample_M_var_parity(L, k, d1_max, rng)
        rw = M.sum(axis=1)
        densities.append(float(rw.mean() / t_cols))
        odd_fracs.append(float(np.mean((rw & 1) == 1)))
        if np.any((rw & 1) == 1):
            one_not_in_ker += 1
        if _gf2_rank_packed(M) == L:
            full_rank_count += 1
        for blk in range(min(4, L // 32)):
            M_blk = M[blk * 32 : (blk + 1) * 32]
            uM = np.bitwise_xor.reduce(M_blk[rm_checks], axis=1)
            uM_weights.append(uM.sum(axis=1))
    all_ws = np.concatenate(uM_weights)
    min_w4 = int(all_ws.min())
    log2_uM_coset_min = _log_comb(t_cols, min_w4) - d_msg
    log2_uM_coset_mean = _log_comb(t_cols, round(w_4_theory)) - d_msg

    return {
        "label": label,
        "n": n,
        "m": m,
        "L": L,
        "t_cols_2L": t_cols,
        "k": k,
        "d_msg": d_msg,
        "d1_pair": f"{{{d1_max - 1},{d1_max}}}",
        "p_tilde_alone": {
            "rho_M_theory": rho_M,
            "rho_M_emp": float(np.mean(densities)),
            "w_M_expected": w_M_exact,
            "w_M_int": w_M,
            "w_GV_ker_P_tilde": w_gv,
            "w_M_over_w_GV": w_M_exact / max(w_gv, 1),
            "log2_ambient_coset_at_wM": log2_coset_at_wM,
            "log2_ambient_coset_le_wM": log2_coset_le_wM,
            "information_theoretically_flooded": bool(w_M > w_gv and log2_coset_at_wM > 128.0),
            "sdestimator_note": (
                "Because w_M >> w_GV, ambient coset has 2^{log2_ambient_coset_at_wM} solutions; "
                "finding a weight-w_M coset member recovers a random non-secret vector with probability "
                "1 - 2^{-log2_ambient_coset_at_wM}."
            ),
            "sdest_p_tilde": sd_p_tilde,
        },
        "joint_H_R1_P_tilde": {
            "v_unknowns": m,
            "h_equations": n,
            "r1_intermediate_unknowns_m_b": t_cols,
            "r1_intermediate_equations": t_cols,
            "p_tilde_equations": d_msg,
            "net_equation_gain_from_factorization": 0,
            "effective_system_after_eliminating_m_b": f"{n + d_msg} linear equations in {m} unknowns (identical to v^T H = 0, v^T T = g_b)",
            "m_b_hamming_weight_fraction": rho_M,
        },
        "rm35_weight4_projections": {
            "odd_row_frac_M": float(np.mean(odd_fracs)),
            "one_not_in_ker_M": f"{one_not_in_ker}/{n_trials}",
            "full_rank_M": f"{full_rank_count}/{n_trials}",
            "p4_theory": p_4_theory,
            "w4_theory": w_4_theory,
            "w4_emp_mean": float(all_ws.mean()),
            "w4_emp_min": min_w4,
            "w4_over_w_GV": w_4_theory / max(w_gv, 1),
            "log2_ambient_coset_at_w4_mean": log2_uM_coset_mean,
            "log2_ambient_coset_at_w4_min": log2_uM_coset_min,
        },
    }
