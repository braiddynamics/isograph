"""Compare seed-packed binary matrix layouts at a common marginal BER."""

import math

from ..diagnostics.telemetry import create_run_id, default_log_path, log_experiment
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


def main() -> None:
    isograph, comparison = compare_dual_lpn()
    run_id = create_run_id()
    log_path = default_log_path()
    print(f"RS(64,16) + Golay(20,8,8) | {isograph['L']} bits | matched marginal BER {isograph['projected_ber']:.6f}")
    print("Dual-LPN uses a fixed weight proxy. Matrix noise correlations and concrete security are outside this model.")
    print(f"{'Layout':<14}{'Overlaps':>9}{'n':>9}{'PK MiB':>10}{'CT KiB':>10}")
    print(f"{'Isograph':<14}{'–':>9}{isograph['n']:>9}{isograph['pk_bytes']/1024**2:>10.3f}{isograph['ct_bytes']/1024:>10.3f}")
    for row in comparison:
        print(f"{row['layout']:<14}{row['overlaps']:>9}{row['n']:>9}"
              f"{row['pk_bytes']/1024**2:>10.3f}{row['ct_bytes']/1024:>10.3f}")
    log_experiment({"run_id": run_id, "regime": "Linear sizing comparison", "isograph": isograph,
                    "dual_lpn": comparison}, log_path)
    print(f"\nTelemetry logged to {log_path} (run_id={run_id})")


if __name__ == "__main__":
    main()
