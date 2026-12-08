"""Probe syndrome decoding on random LDPC checks and compare modeled footprints."""

import math

import numpy as np

from ..graphs import minimum_background_rows, sample_degree_matched_biadjacency
from .dumer import calibrate_dumer_isd, dumer_isd_bitops
from .packing import packed_sizes


def _decode_syndrome_batch(
    check_variables: np.ndarray, variable_edges: np.ndarray, errors: np.ndarray,
    eta: float, max_iter: int,
) -> np.ndarray:
    """Return residual weights using damped, normalized min-sum syndrome BP."""
    check_count, check_degree = check_variables.shape
    edge_variables = check_variables.ravel()
    channel = math.log((1.0 - eta) / eta)
    target = np.bitwise_xor.reduce(errors[:, check_variables], axis=2)
    residual = errors.sum(axis=1)
    active = np.flatnonzero(target.any(axis=1))
    messages = np.zeros((len(active), len(edge_variables)), dtype=np.float32)
    for _ in range(max_iter):
        if not active.size:
            break
        posterior = channel + messages[:, variable_edges].sum(axis=2)
        incoming = np.clip(posterior[:, edge_variables] - messages, -40, 40)
        incoming = incoming.reshape(-1, check_count, check_degree)
        negative = incoming < 0
        abs_incoming = np.abs(incoming)
        minima = np.partition(abs_incoming, 1, axis=2)[..., :2]
        first = np.argmin(abs_incoming, axis=2)
        magnitudes = np.broadcast_to(minima[..., :1], incoming.shape).copy()
        np.put_along_axis(magnitudes, first[..., None], minima[..., 1:2], axis=2)
        sign = np.bitwise_xor.reduce(negative, axis=2) ^ target[active]
        outgoing = (magnitudes * np.where(negative ^ sign[..., None], -0.75, 0.75)).reshape(messages.shape)
        messages = 0.25 * messages + 0.75 * outgoing.astype(np.float32)
        decoded = channel + messages[:, variable_edges].sum(axis=2) < 0
        residual[active] = np.count_nonzero(decoded != errors[active], axis=1)
        estimated = np.bitwise_xor.reduce(decoded[:, check_variables], axis=2)
        remaining = np.any(estimated != target[active], axis=1)
        active, messages = active[remaining], messages[remaining]
    return residual


def simulate_ldpc_bp_threshold(
    m: int, gamma: int, k: int, eta_grid: list[float], trials: int = 20,
    max_iter: int = 40, seed: int = 42,
) -> dict:
    """Measure exact error recovery and residual BER for one regular check graph."""
    if (m <= 0 or gamma <= 0 or k < 2 or (m * gamma) % k or trials <= 0 or max_iter <= 0
            or not eta_grid or any(not 0 <= eta < 0.5 for eta in eta_grid)):
        raise ValueError("Invalid regular BP dimensions, trials, or noise grid")
    rng = np.random.default_rng(seed)
    r = m * gamma // k
    V = sample_degree_matched_biadjacency(np.full(r, k), np.full(m, gamma), rng)
    check_variables = V.indices.reshape(r, k)
    variable_edges = np.argsort(V.indices, kind="stable").reshape(m, gamma)
    uniforms = rng.random((trials, m))
    samples = []
    for eta in sorted(set(eta_grid)):
        errors = uniforms < eta
        residual = _decode_syndrome_batch(check_variables, variable_edges, errors, eta, max_iter) if eta else errors.sum(axis=1)
        successes = int(np.count_nonzero(residual == 0))
        samples.append({"eta": eta, "successes": successes,
                        "success_rate": successes / trials, "residual_ber": float(residual.mean() / m)})
    return {"m": m, "r": r, "gamma": gamma, "k": k, "trials": trials, "max_iter": max_iter, "seed": seed,
            "eta_90": max((row["eta"] for row in samples if row["success_rate"] >= 0.9), default=None),
            "samples": samples}


def _smallest_feasible(evaluate, maximum: int = 2_000_000) -> dict | None:
    """Find the first passing dimension in the model's increasing-work regime."""
    lo, hi = 0, 1
    while hi < maximum and evaluate(hi) is None:
        lo, hi = hi, min(maximum, 2 * hi)
    best = evaluate(hi)
    if best is None:
        return None
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        result = evaluate(mid)
        if result is None:
            lo = mid
        else:
            hi, best = mid, result
    return best


def _linear_candidate(
    label: str, p_error: float, L: int, ratio: int, target: float, *, gauss_model: str = "naive",
) -> dict | None:
    def evaluate(n: int) -> dict | None:
        m = ratio * n
        if n + L >= m:
            return None
        even_cover = math.e / 27 * n / ratio**2
        background_min = minimum_background_rows(n, m, 3)
        k_limit = min(256, (m - background_min) // L, math.ceil(even_cover) - 1)
        lo, hi = 1, k_limit // 2
        def key_cost(half_k: int) -> dict:
            return dumer_isd_bitops(m, m - n - L, 2 * half_k, num_targets=L, gauss_model=gauss_model)
        if hi <= lo or key_cost(hi)["log2_bitops"] < target:
            return None
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if key_cost(mid)["log2_bitops"] < target:
                lo = mid
            else:
                hi = mid
        k = 2 * hi
        eta = -0.5 * math.expm1(math.log1p(-2 * p_error) / k)
        ct = dumer_isd_bitops(m, n + 128, round(m * eta), gauss_model=gauss_model)
        if ct["log2_bitops"] < target:
            return None
        return {"scheme": label, "m": m, "n": n, "L": L, "k": k, "eta": eta, "projected_ber": p_error,
                "ratio": ratio, "column_degree": 3 * ratio, "minimum_background_rows": background_min,
                "even_cover_scale": even_cover, "background_rows": m - L * k,
                "key_isd": key_cost(hi), "ct_isd": ct, **packed_sizes(n, m, 3, L, compressed=True)}
    return _smallest_feasible(evaluate)


def _subdual_candidate(probe: dict, target: float) -> dict:
    gamma, k = probe["gamma"], probe["k"]
    eta = 0.8 * (probe["eta_90"] or 0.0)
    label = f"Random LDPC proxy gamma={gamma}"
    step = math.lcm(4, k // math.gcd(k, gamma))

    def evaluate(units: int) -> dict | None:
        m = units * step
        n, r = m // 4, m * gamma // k
        if n < k or r >= m - n:
            return None
        key = dumer_isd_bitops(m, m - n, k, num_targets=r, gauss_model="naive")
        ct = dumer_isd_bitops(m, n, round(m * eta), gauss_model="naive")
        if min(key["log2_bitops"], ct["log2_bitops"]) < target:
            return None
        return {"scheme": label, "m": m, "n": n, "r": r, "k": k, "gamma": gamma, "eta": eta,
                "key_isd": key, "ct_isd": ct, "dense_pk_bytes": (n * (m - n) + 7) // 8,
                "ct_bytes": (m + 7) // 8, "pk_bytes": (m * 4 * (n - 1).bit_length() + 7) // 8}
    result = _smallest_feasible(evaluate) if eta else None
    return result or {"scheme": label, "gamma": gamma, "k": k, "eta": eta, "status": "no modeled point"}


def evaluate_frontier(probes: list[dict], target: float = 128) -> list[dict]:
    results = []
    for label, p_error, L in (("Linear Golay-RS", 0.090, 1280), ("Linear high-noise code*", 0.19, 1024)):
        options = [_linear_candidate(label, p_error, L, ratio, target) for ratio in (3, 4, 6)]
        results.append(min((row for row in options if row is not None), key=lambda row: row["pk_bytes"],
                           default={"scheme": label, "status": "no modeled point"}))
    results.extend(_subdual_candidate(row, target) for row in probes if row["gamma"] >= 6)
    results.extend((
        {"scheme": "Classic McEliece 348864", "pk_bytes": 261120, "ct_bytes": 96, "status": "reference"},
        {"scheme": "BIKE-L1", "pk_bytes": 1541, "ct_bytes": 1573, "status": "reference"},
    ))
    return results
