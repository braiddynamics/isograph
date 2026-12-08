"""Compare seed-packed binary matrix layouts at a common marginal BER."""

import math

from .baselines import evaluate_128bit_feasibility


def overlap_ber(length: int, first_weight: int, second_weight: int) -> float:
    """Probability that two independent uniform fixed-weight supports intersect oddly."""
    if not 0 <= first_weight <= length or not 0 <= second_weight <= length:
        raise ValueError("Both weights must fit the common support length")
    lo = max(0, first_weight + second_weight - length)
    hi = min(first_weight, second_weight)
    odd = sum(
        math.comb(first_weight, j) * math.comb(length - first_weight, second_weight - j)
        for j in range(lo + (lo % 2 == 0), hi + 1, 2)
    )
    return odd / math.comb(length, second_weight)


def _projected_ber(n: int, weight: int, two_overlaps: bool) -> float:
    # B = A S + E, C1 = R^T A + E1 and C2 = R^T B + M.
    # A is (2n)-by-n, so C2 - C1 S carries R^T E + E1 S.
    first = overlap_ber(2 * n, weight, weight)
    if two_overlaps:
        second = overlap_ber(n, weight, weight)
        return first + second - 2 * first * second
    return first


def _minimum_n(ber: float, weight: int, two_overlaps: bool) -> int:
    # The comparison is in the sparse-support regime.
    lo = 2 * weight - 1
    hi = lo + 1
    while _projected_ber(hi, weight, two_overlaps) > ber:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if _projected_ber(mid, weight, two_overlaps) <= ber:
            hi = mid
        else:
            lo = mid
    return hi


def dual_lpn_dimensions(ber: float, encoded_bits: int, weight: int, *, two_overlaps: bool = True) -> dict:
    """Derive exact Dual-LPN dimensions and Square/Asymmetric byte footprints for a target BER and weight."""
    n = _minimum_n(ber, weight, two_overlaps)
    m_samples = 2 * n
    actual_ber = _projected_ber(n, weight, two_overlaps)
    side = math.isqrt(encoded_bits - 1) + 1
    asym_a, asym_b = (encoded_bits + 3) // 4, 4

    def _pack(a: int, b: int) -> dict:
        pk_bytes = 32 + (m_samples * a + 7) // 8
        ct_bytes = (n * b + a * b + 7) // 8
        return {
            "a": a,
            "b": b,
            "padding_bits": a * b - encoded_bits,
            "pk_bytes": pk_bytes,
            "pk_kib": pk_bytes / 1024.0,
            "ct_bytes": ct_bytes,
            "ct_kib": ct_bytes / 1024.0,
            "pk_plus_ct_bytes": pk_bytes + ct_bytes,
            "pk_plus_ct_kib": (pk_bytes + ct_bytes) / 1024.0,
        }

    return {
        "overlaps": 2 if two_overlaps else 1,
        "n": n,
        "m_samples": m_samples,
        "weight": weight,
        "noise_rate_E": weight / m_samples,
        "noise_rate_E1": (weight / n) if two_overlaps else 0.0,
        "encoded_bits": encoded_bits,
        "target_projected_ber": ber,
        "actual_projected_ber": actual_ber,
        "square": _pack(side, side),
        "asymmetric": _pack(asym_a, asym_b),
    }


def compare_dual_lpn() -> tuple[dict, list[dict]]:
    """Match the RS(64,16) Isograph model by marginal BER, with a weight-151 proxy."""
    candidates = [row for row in evaluate_128bit_feasibility()
                  if row["n_out"] == 64 and row["dfr_bits_target"] == 40 and row["below_even_cover_scale"]]
    isograph = min(candidates, key=lambda row: row["pk_bytes"])
    ber, L = isograph["projected_ber"], isograph["L"]
    weight = math.ceil(isograph["target_sec"] / 0.85)
    side = math.isqrt(L - 1) + 1
    layouts = (("Vector", L, 1), ("Square", side, side), ("Asymmetric", (L + 3) // 4, 4))
    result = []
    for two_overlaps in (False, True):
        n = _minimum_n(ber, weight, two_overlaps)
        for label, a, b in layouts:
            # Pack seed || B, and C1 || C2. B is (2n)-by-a; C1 is b-by-n; C2 is b-by-a.
            pk_bytes = 32 + (2 * n * a + 7) // 8
            ct_bytes = (n * b + a * b + 7) // 8
            result.append({
                "layout": label, "overlaps": 2 if two_overlaps else 1, "n": n, "samples": 2 * n,
                "a": a, "b": b, "encoded_bits": L, "padding_bits": a * b - L,
                "weight": weight, "target_marginal_ber": ber, "marginal_ber": _projected_ber(n, weight, two_overlaps),
                "pk_bytes": pk_bytes, "ct_bytes": ct_bytes,
            })
    return isograph, result
