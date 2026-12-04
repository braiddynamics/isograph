"""Analytical sizing proxies for sparse duals with cubic rows."""

from functools import cache
import math

from .dumer_isd import _log2_sum, _log_comb, dumer_isd_bitops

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


def peeling_isd_bitops(n: int, m: int, d: int, k: int, L: int, extra_eqs: int = 0, q_grid=Q_GRID) -> dict:
    """Estimate a puncture-averaged work factor with an optimistic residual solve."""
    touched = 3 * k // 2
    if d != 3 or not (0 < k <= m and k % 2 == 0 and 0 < touched <= n and L > 0 and extra_eqs >= 0):
        raise ValueError("Expected cubic rows, a feasible even cover and nonnegative extra equation count")
    q_grid = tuple(q_grid)
    if not q_grid or any(not 0 < q < 1 for q in q_grid):
        raise ValueError("Expected nonempty kept-column fractions in (0, 1)")
    c = d * m / n
    if c <= 1:
        raise ValueError("Expected average column degree greater than one")
    base = _log_comb(n, touched)
    rows = []
    for q in q_grid:
        if math.floor(q * n) < touched:
            continue
        row_fraction, col_fraction = _core_fractions(c, q)
        core_m = max(k, round(m * row_fraction))
        core_n = max(touched, round(n * col_fraction))
        dim = core_m - core_n - extra_eqs
        hit = min(0.0, math.log2(L) + _log_comb(math.floor(q * n), touched) - base)
        algebra = math.log2(core_m * min(core_m, core_n + extra_eqs))
        if dim <= 0 or core_m <= k:
            inner = algebra
        else:
            inner = dumer_isd_bitops(core_m, dim, k, gauss_model="amortized")["log2_bitops"]
            if dim <= 64:
                inner = min(inner, algebra)
        rows.append({
            "q": q, "m_peeled": core_m, "n_peeled": core_n, "dim_ker": dim, "outer_hit_bits": -hit,
            "log2_bitops": _log2_sum(math.log2(3 * m), inner) - hit,
        })
    if not rows:
        raise ValueError("No kept-column fraction can contain the planted block")
    return min(rows, key=lambda row: row["log2_bitops"])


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
