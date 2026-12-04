"""Historical GF(2) ISD estimates and Golay–RS feasibility models."""

import math

import numpy as np

from ..codecs.golay import INNER_BITS, golay_ml_decode_bits, golay_symbol_error_rate
from .packing import packed_sizes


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


def _rs_dfr(n_out: int, payload_bytes: int, symbol_error: float) -> float:
    radius = (n_out - payload_bytes) // 2
    return math.fsum(
        math.comb(n_out, j) * symbol_error**j * (1 - symbol_error)**(n_out - j)
        for j in range(radius + 1, n_out + 1)
    )


def _max_projected_ber(n_out: int, payload_bytes: int, dfr_bits: int) -> float:
    lo, hi = 0.0, 0.5
    for _ in range(52):
        mid = (lo + hi) / 2
        if _rs_dfr(n_out, payload_bytes, golay_symbol_error_rate(mid)) <= 2.0**-dfr_bits:
            lo = mid
        else:
            hi = mid
    return lo


def golay_monte_carlo(blocks: int = 100_000) -> list[dict]:
    """Cross-check exact inner symbol error at ordinary, measurable probabilities."""
    rng = np.random.default_rng(406)
    uniform = rng.random((blocks, INNER_BITS))
    results = []
    for p in (0.04, 0.06, 0.08, 0.10, 0.12, 0.14):
        decoded = golay_ml_decode_bits(uniform < p)
        errors = blocks - decoded.count(0)
        results.append({
            "projected_ber": p,
            "blocks": blocks,
            "errors": errors,
            "sample_symbol_error": errors / blocks,
            "exact_symbol_error": golay_symbol_error_rate(p),
        })
    return results


def evaluate_128bit_feasibility(payload_bytes: int = 16, target_sec: float = 128) -> list[dict]:
    """Sweep sizes that meet the coding and heuristic trial-count targets."""
    if not 0 < payload_bytes < 32 or not math.isfinite(target_sec) or target_sec <= 0:
        raise ValueError("Expected 1–31 payload bytes and a finite positive trial-count target")
    results = []
    for n_out in (32, 48, 64):
        L = INNER_BITS * n_out
        for dfr_bits in (40, 64):
            p = _max_projected_ber(n_out, payload_bytes, dfr_bits)
            symbol_error = golay_symbol_error_rate(p)
            for ratio in (3, 4, 6):
                def size_trial(n: int) -> tuple[int, float, dict]:
                    m = ratio * n
                    # A cubic host needs an even number of vertices.
                    k = max(4, 2 * math.ceil(target_sec / math.log2(m / (n + L))))
                    eta = -0.5 * math.expm1(math.log1p(-2 * p) / k)
                    return k, eta, isd_audit(n, m, k, L, eta, payload_rank=8 * payload_bytes)

                def meets_targets(n: int) -> bool:
                    k, _, audit = size_trial(n)
                    return L * k < ratio * n and audit["ct_bjmm_est_bits"] >= target_sec

                lo = L // (ratio - 1)
                hi = lo + 1
                while not meets_targets(hi):
                    hi *= 2
                while lo + 1 < hi:
                    mid = (lo + hi) // 2
                    if meets_targets(mid):
                        hi = mid
                    else:
                        lo = mid

                n, m = hi, ratio * hi
                k, eta, audit = size_trial(n)
                even_cover = (math.e / 27) * n / ratio**2
                compressed = packed_sizes(n, m, 3, L, compressed=True)
                dense = packed_sizes(n, m, 3, L, compressed=False)
                results.append({
                    "r": ratio, "n": n, "m": m, "k": k, "L": L, "n_out": n_out,
                    "payload_bytes": payload_bytes, "target_sec": target_sec,
                    "projected_ber": p, "noise_rate": eta, "symbol_error": symbol_error,
                    "dfr_bits_target": dfr_bits, "dfr_model": _rs_dfr(n_out, payload_bytes, symbol_error),
                    "background_rows": m - L * k,
                    "unplanted_even_cover_scale": even_cover,
                    "below_even_cover_scale": k < even_cover,
                    **audit,
                    **compressed,
                    "u_dense_bytes": dense["u_bytes"],
                })
    return results
