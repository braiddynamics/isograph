"""Check correctness and graph diagnostics for a small mod-257 triple-cover."""

from itertools import combinations, product
import math

import numpy as np
from scipy.sparse import csr_matrix

from isograph.diagnostics.motifs import motif_attack
from isograph.diagnostics.spectral import hashimoto_attack, normalized_spectral_edges
from isograph.graphs import (
    build_biadjacency, fill_background_stubs, init_column_budget, sample_bipartite_3regular_bethe,
)
from isograph.diagnostics.telemetry import create_run_id, default_log_path, log_experiment

Q = 257
SIGNAL = Q // 2
SEED = 1602


def _sample_graph(n, m, k, blocks, rng):
    budget = init_column_budget(n, m, 3, rng)
    rows = rng.permutation(m)
    supports = rows[:k * blocks].reshape(blocks, k)
    signs = rng.choice([-1, 1], size=supports.shape)
    columns = np.empty((m, 3), dtype=np.int32)
    weights = np.empty((m, 3), dtype=np.int64)
    cycle_target = k * (3 * m // n - 1) / m
    for support, sign in zip(supports, signs):
        eligible = np.flatnonzero(budget >= 3)
        chosen = rng.choice(eligible, size=k, replace=False, p=budget[eligible] / budget[eligible].sum())
        budget[chosen] -= 3
        # The existing sampler tunes four-cycles. It has no girth-eight guarantee.
        edges = sample_bipartite_3regular_bethe(k, int(rng.poisson(cycle_target)), rng)
        row_slots = np.zeros(k, dtype=int)
        by_column = [[] for _ in range(k)]
        for row, col in edges:
            slot = row_slots[row]
            columns[support[row], slot] = chosen[col]
            by_column[col].append((row, slot))
            row_slots[row] += 1
        for entries in by_column:
            (a, i), (b, j), (c, h) = entries
            while True:
                x, y = rng.integers(1, Q, size=2)
                z = int((-sign[a] * x - sign[b] * y) * sign[c] % Q)
                if z:
                    break
            weights[support[a], i] = x
            weights[support[b], j] = y
            weights[support[c], h] = z
    background = rows[k * blocks:]
    scratch = np.empty((m, 3), dtype=np.uint8)
    fill_background_stubs(background, budget, 3, rng, columns, scratch)
    weights[background] = rng.integers(1, Q, size=(len(background), 3))
    return columns, weights, supports, signs


def _weighted_matrix(columns, weights, n):
    m, d = columns.shape
    return csr_matrix((weights.ravel(), (np.repeat(np.arange(m), d), columns.ravel())), shape=(m, n))


def _verify_construction(H, supports, signs):
    if np.any(H.getnnz(axis=1) != 3) or np.any(H.getnnz(axis=0) != 3 * H.shape[0] // H.shape[1]):
        raise AssertionError("Weighted public graph failed the degree checks")
    binary_support = H.copy()
    binary_support.data.fill(1)
    residuals = []
    for rows, sign in zip(supports, signs):
        block = binary_support[rows]
        degrees = block.getnnz(axis=0)
        if np.count_nonzero(degrees) != len(rows) or np.any(degrees[degrees != 0] != 3):
            raise AssertionError("A labeled block was not a triple-cover")
        if not np.any(sign @ block):
            raise AssertionError("The signed block unexpectedly canceled on its binary support")
        residuals.append(sign @ H[rows])
    residuals = np.stack(residuals)
    modular_zero = np.all(residuals % Q == 0)
    integer_zero = np.count_nonzero(np.all(residuals == 0, axis=1))
    if not modular_zero or integer_zero:
        raise AssertionError("Expected modular orthogonality and nonzero integer residual on every block")
    return {"modular_zero": bool(modular_zero), "integer_zero_blocks": int(integer_zero),
            "binary_support_signed_zero_blocks": 0,
            "integer_residual_max": int(np.max(np.abs(residuals)))}


def _decode(values):
    def distance(center):
        shifted = (values - center) % Q
        return np.minimum(shifted, Q - shifted)

    return distance(SIGNAL) < distance(0)


def _exact_ber(k):
    mass = np.ones(1)
    for _ in range(k):
        mass = np.convolve(mass, np.full(3, 1 / 3))
    samples = np.arange(-k, k + 1)
    return float((mass @ _decode(samples) + mass @ ~_decode(samples + SIGNAL)) / 2)


def _noise_trial(k, rng, trials=500):
    n, m, blocks = 300, 2400, 4
    cols, weights, supports, signs = _sample_graph(n, m, k, blocks, rng)
    H = _weighted_matrix(cols, weights, n)
    verified = _verify_construction(H, supports, signs)
    U = rng.integers(0, Q, size=(m, blocks))
    identity = np.eye(blocks, dtype=np.int64)
    for i, (rows, sign) in enumerate(zip(supports, signs)):
        U[rows[0]] = (U[rows[0]] + sign[0] * (identity[i] - sign @ U[rows])) % Q
    assert np.array_equal(np.einsum("bk,bkj->bj", signs, U[supports]) % Q, identity)
    message = rng.integers(0, 2, size=(blocks, trials))
    masks = rng.integers(0, Q, size=(n, trials))
    noise = rng.integers(-1, 2, size=(m, trials))
    noiseless = (H @ masks + SIGNAL * (U @ message)) % Q
    assert np.array_equal(_decode(np.einsum("bk,bkt->bt", signs, noiseless[supports])), message)
    ciphertext = (noiseless + noise) % Q
    recovered = _decode(np.einsum("bk,bkt->bt", signs, ciphertext[supports]))
    projected = signs[0] @ noise[supports[0]]
    errors = int(np.count_nonzero(recovered[0] != message[0]))
    return {"k": k, "trials": trials, "errors": errors, "empirical_ber": errors / trials,
            "observed_sd": float(np.std(projected)), "predicted_sd": math.sqrt(2 * k / 3),
            "exact_ber": _exact_ber(k), "gaussian_ber": math.erfc((Q / 4) / math.sqrt(4 * k / 3)),
            **verified}


def _host_flat_counts(cols, weights):
    """Count flat products inside a known labeled host, aggregated by cycle length."""
    row_weights = [dict(zip(map(int, c), map(int, w))) for c, w in zip(cols, weights)]
    overlaps = {(i, j): sorted(left.keys() & right.keys())
                for (i, left), (j, right) in combinations(enumerate(row_weights), 2)}
    result = np.zeros((2, 2), dtype=np.int64)
    for (i, j), common in overlaps.items():
        for a, b in combinations(common, 2):
            flat = (row_weights[i][a] * row_weights[j][b] - row_weights[j][a] * row_weights[i][b]) % Q == 0
            result[0] += (1, flat)
    for i, j, h in combinations(range(len(cols)), 3):
        for a, b, c in product(overlaps[i, j], overlaps[j, h], overlaps[i, h]):
            if len({a, b, c}) != 3:
                continue
            forward = row_weights[i][a] * row_weights[j][b] * row_weights[h][c]
            backward = row_weights[j][a] * row_weights[h][b] * row_weights[i][c]
            result[1] += (1, (forward - backward) % Q == 0)
    return result


def _audit(ratio, rng):
    n, k, blocks = 300, 24, 16
    m = ratio * n
    cols, weights, supports, signs = _sample_graph(n, m, k, blocks, rng)
    verified = _verify_construction(_weighted_matrix(cols, weights, n), supports, signs)
    mask = np.zeros(m, dtype=bool)
    mask[supports] = True
    first = np.zeros(m, dtype=bool)
    first[supports[0]] = True
    null_cols = np.empty_like(cols)
    fill_background_stubs(np.arange(m), np.full(n, 3 * ratio), 3, rng, null_cols,
                          np.empty_like(weights, dtype=np.uint8))
    rows = []
    for mode, columns in (("planted", cols), ("degree-matched null", null_cols)):
        graph = build_biadjacency(columns, n)
        rows.append({"ratio": ratio, "mode": mode, "n": n, "m": m, "k": k, "L": blocks,
                     "spectrum": normalized_spectral_edges(graph, mask),
                     "hashimoto": hashimoto_attack(graph, mask, first, 3, 3 * ratio, biregular_svd=True),
                     "motifs": motif_attack(graph, mask)})
    results = {"structure": rows, "orthogonality": verified}
    independent = rng.integers(1, Q, size=weights.shape)
    for label, values in (("constrained", weights), ("independent weights on same hosts", independent)):
        counts = sum(_host_flat_counts(cols[rows], values[rows]) for rows in supports)
        results[label] = counts.tolist()
    return results


def _footprints():
    # Frozen Task 15 binary RM-RS winners; FrodoKEM sizes from the salted variant's 2023 annex.
    binary = ((618.39, 12.24), (2739.09, 51.20), (11945.21, 209.63))
    frodo = ((1, 9616, 9752), (5, 21520, 21696), None)
    rows = []
    for payload, (pk, ct), reference in zip((128, 256, 512), binary, frodo):
        # Pure storage illustration at r=12, k=24, 50% planting, and one bit per block.
        n, m = 4 * payload, 48 * payload
        graph_bits = 3 * m * ((n - 1).bit_length() + (Q - 1).bit_length())
        injection_bits = (Q - 1).bit_length() * m * payload
        rows.append({"payload": payload, "n": n, "m": m, "bethe_graph_pk_bytes": (graph_bits + 7) // 8,
                     "bethe_dense_pk_bytes": (graph_bits + injection_bits + 7) // 8,
                     "bethe_ct_bytes": (9 * m + 7) // 8, "binary_work_target": payload,
                     "binary_pk_kib": pk, "binary_ct_kib": ct, "frodo": reference})
    return rows


def main():
    run_id = create_run_id()
    rng = np.random.default_rng(SEED)
    print(f"Run {run_id} | mod-{Q} triple-cover toy correctness probe")
    print("k    observed SD   sqrt(2k/3)   errors/trials    exact BER       Gaussian tail")
    for k in (24, 48, 96):
        row = _noise_trial(k, rng)
        print(f"{k:<4} {row['observed_sd']:11.4f} {row['predicted_sd']:12.4f} "
              f"{row['errors']:7}/{row['trials']:<8} {row['exact_ber']:12.4e} {row['gaussian_ber']:18.4e}")
        log_experiment({"run_id": run_id, "regime": "Bethe mod-257 noise", "seed": SEED, **row})
    print("\nGraph diagnostics on support; AUROC uses known labels")
    print("m/n  mode                     LM     SM   Hashimoto    C4     C6")
    for ratio in (8, 12, 16):
        results = _audit(ratio, rng)
        for row in results["structure"]:
            print(f"{ratio:3}  {row['mode']:19} {row['spectrum']['top']['auroc']:7.3f} "
                  f"{row['spectrum']['bottom']['auroc']:6.3f} {row['hashimoto']['auroc_nb_all']:10.3f} "
                  f"{row['motifs']['auroc_c4']:6.3f} {row['motifs']['auroc_c6']:6.3f}")
        for label in ("constrained", "independent weights on same hosts"):
            (total4, flat4), (total6, flat6) = results[label]
            print(f"     {label}: flat C4 {flat4}/{total4}, flat C6 {flat6}/{total6}")
        print("     All labeled blocks cancel modulo 257; none cancel over the integers on either matrix.")
        log_experiment({"run_id": run_id, "regime": "Bethe mod-257 graph diagnostics", "seed": SEED,
                        "ratio": ratio, **results})
    print("\nStorage illustration in KiB; Bethe rows are payload-scaled toy layouts.")
    print("Sparse-LWE security and a scaling exponent remain unestimated.")
    print("payload   Bethe graph PK / dense PK / CT       Binary modeled PK / CT        FrodoKEM PK / CT")
    rows = _footprints()
    for row in rows:
        frodo = row["frodo"]
        reference = f"{frodo[1]/1024:.2f} / {frodo[2]/1024:.2f} (Cat {frodo[0]})" if frodo else "-"
        print(f"{row['payload']:7} {row['bethe_graph_pk_bytes']/1024:12.2f} / "
              f"{row['bethe_dense_pk_bytes']/1024:8.2f} / {row['bethe_ct_bytes']/1024:6.2f} "
              f"{row['binary_pk_kib']:16.2f} / {row['binary_ct_kib']:6.2f}        {reference}")
    log_experiment({"run_id": run_id, "regime": "Bethe mod-257 storage illustration", "rows": rows})
    print(f"Telemetry logged to {default_log_path()}")


if __name__ == "__main__":
    main()
