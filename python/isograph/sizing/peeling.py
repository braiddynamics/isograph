"""Analytical sizing proxies for sparse duals with cubic rows."""

from functools import cache
import math

from .dumer import _log2_sum, _log_comb, dumer_isd_bitops

Q_GRID = tuple(i / 100 for i in range(30, 91))


@cache
def _core_fractions(c: float, q: float) -> tuple[float, float]:
    x = 1.0
    for _ in range(10_000):
        p = (q * x)**2
        next_x = -math.expm1((c - 1) * math.log1p(-p))
        if next_x < 1e-6:
            return 0.0, 0.0
        if abs(x - next_x) < 1e-10:
            x = next_x
            break
        x = next_x
    else:
        raise ValueError(f"2-core fixed point did not converge at c={c}, q={q}")
    p = (q * x)**2
    row_fraction = (q * x)**3
    col_fraction = q * (1 - (1 - p)**c - c * p * (1 - p)**(c - 1))
    return row_fraction, col_fraction


def peeling_isd_bitops(
    n: int,
    m: int,
    d: int,
    k: int,
    L: int,
    extra_eqs: int = 0,
    q_grid=Q_GRID,
    *,
    mode: str | None = None,
) -> dict:
    """Estimate a puncture-averaged work factor with separated Mode A / Mode B accounting.

    - Mode A (multi-target union): survival gain +log2(L) across all L blocks,
      residual dual kernel dim(ker) = m_core - n_core (no block-specific -d_msg).
    - Mode B (single-target block b): single-block survival P_1(q) (no +log2(L)),
      residual dual kernel dim(ker) = m_core - n_core - extra_eqs enforcing v^T T = g_b.
    """
    touched = 3 * k // 2
    if d != 3 or not (0 < k <= m and k % 2 == 0 and 0 < touched <= n and L > 0 and extra_eqs >= 0):
        raise ValueError("Expected cubic rows, a feasible even cover and nonnegative extra equation count")
    if mode is None:
        resolved_mode = "B" if extra_eqs > 0 else "A"
    elif mode in ("A", "B"):
        resolved_mode = mode
        if resolved_mode == "A" and extra_eqs > 0:
            raise ValueError("Mode A (multi-target union) cannot subtract block-specific extra_eqs")
    else:
        raise ValueError("Expected peeling mode in {'A', 'B', None}")

    q_grid = tuple(q_grid)
    if not q_grid or any(not 0 < q < 1 for q in q_grid):
        raise ValueError("Expected nonempty kept-column fractions in (0, 1)")
    c = d * m / n
    if c <= 1:
        raise ValueError("Expected average column degree greater than one")
    base = _log_comb(n, touched)
    peel_cost = math.log2(3 * m)
    rows = []
    for q in q_grid:
        if math.floor(q * n) < touched:
            continue
        row_fraction, col_fraction = _core_fractions(c, q)
        core_m = max(k, round(m * row_fraction))
        core_n = max(touched, round(n * col_fraction))
        if resolved_mode == "A":
            dim = core_m - core_n
            hit = min(0.0, math.log2(L) + _log_comb(math.floor(q * n), touched) - base)
            extra_cols = 0
        else:
            dim = core_m - core_n - extra_eqs
            hit = min(0.0, _log_comb(math.floor(q * n), touched) - base)
            extra_cols = extra_eqs
        algebra = math.log2(max(core_m, 1) * max(min(core_m, core_n + extra_cols), 1))
        if dim <= 0 or core_m <= k:
            inner = algebra
        else:
            inner = dumer_isd_bitops(core_m, dim, k, gauss_model="amortized")["log2_bitops"]
            if dim <= 64:
                inner = min(inner, algebra)
        rows.append({
            "mode": resolved_mode,
            "q": q,
            "q_star": q,
            "m_peeled": core_m,
            "n_peeled": core_n,
            "dim_ker": dim,
            "outer_hit_bits": -hit,
            "inner_bitops": inner,
            "log2_bitops": _log2_sum(peel_cost, inner) - hit,
        })
    if not rows:
        raise ValueError("No kept-column fraction can contain the planted block")
    return min(rows, key=lambda row: row["log2_bitops"])


def peeling_modes_bitops(
    n: int,
    m: int,
    d: int,
    k: int,
    L: int,
    d_msg: int,
    *,
    q_grid=Q_GRID,
) -> dict:
    """Evaluate both Mode A (multi-target union) and Mode B (single-target block) under internal Dumer."""
    mode_a = peeling_isd_bitops(n, m, d, k, L, extra_eqs=0, q_grid=q_grid, mode="A")
    mode_b = peeling_isd_bitops(n, m, d, k, L, extra_eqs=d_msg, q_grid=q_grid, mode="B")
    return {
        "mode_A_multi_target": mode_a,
        "mode_B_single_target": mode_b,
        "min_log2_bitops": min(mode_a["log2_bitops"], mode_b["log2_bitops"]),
    }


def kikuchi_nc_work(n: int, c: int, k: int) -> dict:
    """Evaluate the proposed planted threshold and state count, with a c=12 bulk proxy."""
    if n <= 4 or c < 2 or k < 4 or k % 2 or n < 3 * k // 2:
        raise ValueError("Expected feasible cubic cover dimensions")
    denominator = 3 * k // 2 - 4
    ell = max(4, 3 + denominator // 18)
    return {
        "ell_star": ell, "branching_planted": 18 * (ell - 2) / denominator,
        "branching_bulk": 1578 * (ell - 2) / (n - 4) if c == 12 else None,
        "log2_states": math.log2(2 * math.comb(c, 2) * n) + _log_comb(n - 4, ell - 2),
    }
