"""Analytical Information Set Decoding (ISD) security estimates."""

import math


def isd_audit(
    n: int, m: int, k: int, L: int, noise_rate: float, *, payload_rank: int | None = None,
) -> dict:
    """Report trial-count proxies using a ciphertext dimension of at most n + payload_rank."""
    if payload_rank is None:
        payload_rank = L
    if not 0 <= payload_rank <= L:
        raise ValueError("Encoded payload rank must be between zero and L")
    # Prange ISD for finding a weight-k vector in ker(H^T)
    p_prange = k * (1.0 - n / m) * ((n / m) ** (k - 1))
    key_prange_bits = -math.log2(max(p_prange, 1e-300))

    # Meet-in-the-middle (Stern/BJMM) square-root ballpark on low-weight duals
    key_stern_est_bits = 0.5 * k * math.log2(m / n)

    # Ciphertext ISD to solve c = Hx + UM + e without private key
    ct_dimension = n + payload_rank
    ct_isd_bits = -ct_dimension * math.log2(max(1.0 - noise_rate, 1e-12))

    fullpk_ratio = (n + L) / m
    if not 0 < fullpk_ratio < 1:
        raise ValueError("Full public-key dimension proxy n + L must be below m")
    key_prange_fullpk_bits = (
        -math.log2(k * (1.0 - fullpk_ratio)) - (k - 1) * math.log2(fullpk_ratio)
    )
    key_stern_fullpk_bits = -0.5 * k * math.log2(fullpk_ratio)

    # An information set of ct_dimension rows misses all t fixed error positions
    # with probability C(m - ct_dimension, t) / C(m, t), before checking rank.
    t = round(m * noise_rate)
    ct_prange_exact_bits = None
    if t <= m - ct_dimension:
        ct_prange_exact_bits = -math.fsum(math.log2(1 - ct_dimension / (m - i)) for i in range(t))
    ct_prange_low_weight_bits = -m * noise_rate * math.log2(1.0 - ct_dimension / m)

    return {
        "key_prange_bits": key_prange_bits,
        "key_stern_est_bits": key_stern_est_bits,
        "ct_isd_bits": ct_isd_bits,
        "key_prange_fullpk_bits": key_prange_fullpk_bits,
        "key_stern_fullpk_bits": key_stern_fullpk_bits,
        "ct_fixed_weight": t,
        "ct_payload_rank": payload_rank,
        "ct_dimension_proxy": ct_dimension,
        "ct_prange_exact_bits": ct_prange_exact_bits,
        "ct_prange_low_weight_bits": ct_prange_low_weight_bits,
        "ct_bjmm_est_bits": 0.85 * ct_prange_low_weight_bits,
    }
