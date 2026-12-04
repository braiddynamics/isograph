"""Size hypothetical GF(2) parameters under the lab's coding and ISD models."""

import math

import numpy as np

from ..coding_gf2 import INNER_BITS, golay_ml_decode_bits, golay_symbol_error_rate
from .isd import isd_audit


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
