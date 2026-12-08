"""Finite-length Dumer/Stern-style work estimates for binary decoding."""

import math

from scipy.stats import binom


def _log_comb(n: int, k: int) -> float:
    if not 0 <= k <= n:
        return -math.inf
    if k == 0 or k == n:
        return 0.0
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2)


def _log2_sum(*terms: float) -> float:
    top = max(terms)
    return top + math.log2(sum(2.0 ** (term - top) for term in terms))


def dumer_isd_bitops(
    m: int, k_dim: int, w: int, num_targets: int = 1, doom_sqrt: bool = True,
    gauss_model: str = "amortized", *, list_model: str | None = None,
) -> dict:
    """Optimize a bounded list search with exact combinatorial hit probabilities.

    The naive model charges k_dim * (m - k_dim) per iteration. The amortized
    model charges 16 * m as a proxy for maintaining an information set across
    nearby iterations. The prefix model charges two ell-bit key updates per
    list item and m per expected full candidate check. The full model charges
    m per item too. This keeps the combinatorial hit model fixed.
    """
    if not (0 < k_dim < m and 0 <= w <= m and num_targets >= 1):
        raise ValueError("Expected 0 < k_dim < m, 0 <= w <= m and at least one target")

    total = _log_comb(m, w)
    if gauss_model not in ("amortized", "naive"):
        raise ValueError("Unknown elimination model")
    if list_model is None:
        list_model = "prefix" if gauss_model == "amortized" else "full"
    if list_model not in ("prefix", "full"):
        raise ValueError("Unknown list cost model")
    gauss = math.log2(16 * m if gauss_model == "amortized" else k_dim * (m - k_dim))
    log_targets = math.log2(num_targets)
    target_gain = log_targets / 2 if doom_sqrt else log_targets
    best = None
    linear_best = math.inf
    for p in range(min(6, w // 2 + 1)):
        outside_weight = w - 2 * p
        max_ell = m - k_dim - outside_weight
        min_ell = max(0, 2 * p - k_dim)
        if max_ell < min_ell:
            continue
        center = round(_log_comb(max(k_dim // 2, p), p))
        center = max(min_ell, min(max_ell, center))
        for ell in range(max(min_ell, center - 8), min(max_ell, center + 8) + 1):
            s1 = (k_dim + ell) // 2
            s2 = k_dim + ell - s1
            left, right = _log_comb(s1, p), _log_comb(s2, p)
            hit = min(0.0, left + right + _log_comb(m - k_dim - ell, outside_weight) - total)
            hit_eff = min(0.0, hit + target_gain)
            hit_linear = min(0.0, hit + log_targets)
            item_width = max(1, 2 * ell) if list_model == "prefix" else m
            lists = _log2_sum(math.log2(item_width) + _log2_sum(left, right),
                              math.log2(m) + left + right - ell)
            iteration = _log2_sum(gauss, lists)
            cost = iteration - hit_eff
            linear_best = min(linear_best, iteration - hit_linear)
            if best is None or cost < best["log2_bitops"]:
                best = {
                    "log2_bitops": cost, "p": p, "ell": ell,
                    "log2_iteration_bitops": iteration, "log2_hit": hit,
                    "log2_hit_effective": hit_eff, "log2_hit_linear_at_optimum": hit_linear,
                }
    if best is None:
        raise ValueError("No feasible split in the bounded Dumer search")
    return {**best, "log2_bitops_linear_targets": linear_best, "num_targets": num_targets,
            "doom_sqrt": doom_sqrt, "gauss_model": gauss_model, "list_model": list_model,
            "m": m, "k_dim": k_dim, "w": w}


def calibrate_dumer_isd(gauss_model: str = "amortized") -> list[dict]:
    """Check the task's reference parameter tuples and work-factor intervals."""
    cases = (
        ("Classic McEliece 348864", 3488, 2720, 64, 1, 135, 165),
        ("BIKE-L1 key", 24646, 12323, 142, 12323, 130, 160),
        ("BIKE-L1 message", 24646, 12323, 134, 1, 130, 160),
    )
    results = []
    for label, m, k_dim, w, targets, lo, hi in cases:
        row = dumer_isd_bitops(m, k_dim, w, num_targets=targets, gauss_model=gauss_model)
        if gauss_model == "amortized":
            lo, hi = 135, 148
        assert lo <= row["log2_bitops"] <= hi, f"{label} outside calibration range: {row}"
        results.append({"case": label, "expected_range": [lo, hi], **row})
    return results


def bsc_sphere_packing_failure(length: int, payload_bits: int, p: float) -> float:
    """Lower-bound average error using the most likely BSC error vectors."""
    if not (0 < payload_bits <= length and 0 <= p <= 0.5):
        raise ValueError("Invalid BSC block size, payload, or probability")
    budget = 1 << (length - payload_bits)
    shell = 1
    for weight in range(length + 1):
        if shell > budget:
            omitted = (shell - budget) / shell
            return float(binom.sf(weight, length, p) + omitted * binom.pmf(weight, length, p))
        budget -= shell
        shell = shell * (length - weight) // (weight + 1)
    raise AssertionError("Invalid sphere-counting budget")


def gallager_exponent(rate: float, p: float) -> float:
    """Optimize the IID random-coding exponent over Gallager's rho in [0, 1]."""
    def value(rho: float) -> float:
        power = 1 / (1 + rho)
        return rho * (1 - rate) - (1 + rho) * math.log2(p**power + (1 - p)**power)

    lo, hi = 0.0, 1.0
    for _ in range(50):
        a, b = (2 * lo + hi) / 3, (lo + 2 * hi) / 3
        if value(a) < value(b):
            lo = a
        else:
            hi = b
    return max(value(0), value(1), value((lo + hi) / 2))


def gallager_max_ber(L: int, k_payload: int, dfr_bits: int) -> float:
    """Largest BER certified by the IID random-coding exponent, an achievability bound."""
    if not (0 < k_payload < L and 0 < dfr_bits <= L - k_payload):
        raise ValueError("Invalid BSC block size, payload, or failure exponent")
    lo, hi = 0.0, 0.5
    for _ in range(50):
        mid = (lo + hi) / 2
        if L * gallager_exponent(k_payload / L, mid) >= dfr_bits:
            lo = mid
        else:
            hi = mid
    return lo
