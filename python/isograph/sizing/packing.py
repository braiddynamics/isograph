"""Bit-packed layout sizes and projected binary noise."""

import math


def packed_sizes(n: int, m: int, d: int, L: int, compressed: bool) -> dict:
    """Count bytes in a bit-packed layout, excluding dimensions and framing."""
    graph = (m * d * (n - 1).bit_length() + 7) // 8
    injection = (L * L + 7) // 8 + 32 if compressed else (m * L + 7) // 8
    return {
        "h_bytes": graph,
        "u_bytes": injection,
        "pk_bytes": graph + injection,
        "ct_bytes": (m + 7) // 8,
    }


def projected_ber(k: int, noise_rate: float) -> float:
    return (1.0 - (1.0 - 2.0 * noise_rate)**k) / 2.0


def elias_fano_packed_sizes(n: int, m: int, d: int, L: int) -> dict:
    """Size a sorted multiset of combinadic row indices with a padded EF upper stream."""
    if not (1 <= d <= n and m > 0 and L > 0):
        raise ValueError("Expected 1 <= d <= n, positive row count and positive message length")
    flat = packed_sizes(n, m, d, L, compressed=True)
    universe = math.comb(n, d)
    # Exact ceil(log2(U / m)), with no rounding ambiguity at a power of two.
    low_bits = ((universe - 1) // m).bit_length()
    ef_bytes = (m * (low_bits + 2) + 7) // 8 + 16
    return {
        "h_flat_bytes": flat["h_bytes"], "h_ef_bytes": ef_bytes,
        "u_bytes": flat["u_bytes"], "pk_flat_bytes": flat["pk_bytes"],
        "pk_ef_bytes": ef_bytes + flat["u_bytes"], "ct_bytes": flat["ct_bytes"],
        "shake_encrypt_mib": m * L / (8 * 1024**2),
    }
