"""Measure period-two host incidence and labeled spectral separation in Isograph."""

import numpy as np
from scipy.stats import beta

from isograph.diagnostics.spectral import normalized_spectral_edges
from isograph.graphs import (
    build_biadjacency, labeled_host, repair_host_girth6, sample_bipartite_3regular_bethe, sample_d_regular_host,
)
from isograph.pke import keygen_gf2
from isograph.diagnostics.telemetry import create_run_id, default_log_path, log_experiment


def _host_signs(edges, k):
    """Two-color an already labeled host, returning None on an odd cycle."""
    neighbors = [[] for _ in range(k)]
    for left, right in edges:
        neighbors[left].append(right)
        neighbors[right].append(left)
    signs = np.zeros(k, dtype=np.int64)
    for start in range(k):
        if signs[start]:
            continue
        signs[start] = 1
        pending = [start]
        for row in pending:
            for other in neighbors[row]:
                if signs[other] == signs[row]:
                    return None
                if signs[other] == 0:
                    signs[other] = -signs[row]
                    pending.append(other)
    return signs


def _host_summary(hosts, k):
    minimum = []
    bipartite = 0
    for edges in hosts:
        adjacency = np.zeros((k, k))
        left, right = np.asarray(edges).T
        np.add.at(adjacency, (left, right), 1)
        np.add.at(adjacency, (right, left), 1)
        smallest = float(np.linalg.eigvalsh(adjacency)[0])
        is_bipartite = _host_signs(edges, k) is not None
        if is_bipartite and not np.isclose(smallest, -3):
            raise AssertionError("Bipartite cubic host lacked the period-two eigenvalue")
        bipartite += is_bipartite
        minimum.append(smallest)
    count = len(minimum)
    return {
        "count": count, "bipartite": bipartite,
        "bipartite_rate_upper95": float(beta.ppf(0.95, bipartite + 1, count - bipartite))
        if bipartite < count else 1.0,
        "lambda_min": min(minimum), "lambda_median": float(np.median(minimum)), "lambda_max": max(minimum),
        "lambda_below_minus_2_9": sum(value < -2.9 for value in minimum),
    }


def _realized_host_summary(columns, supports):
    hosts = []
    signed_cancellations = 0
    for rows in supports:
        block = columns[rows]
        edges = labeled_host(block)
        hosts.append(edges)
        signs = _host_signs(edges, len(rows))
        if signs is not None:
            _, local = np.unique(block, return_inverse=True)
            residual = np.bincount(local.ravel(), weights=np.repeat(signs, block.shape[1]))
            if np.any(residual):
                raise AssertionError("The labeled bipartite block did not cancel over the reals")
            signed_cancellations += 1
    return {**_host_summary(hosts, supports.shape[1]), "verified_signed_cancellations": signed_cancellations}


def main():
    run_id, seed = create_run_id(), 1601
    rng = np.random.default_rng(seed)
    k = 64
    hosts = (repair_host_girth6(sample_d_regular_host(k, 3, rng, batch_proposals=True), k, rng)
             for _ in range(1280))
    census = _host_summary(hosts, k)
    log_experiment({"run_id": run_id, "regime": "Period-two g6 host census", "seed": seed, "k": k, **census})
    print(f"Run {run_id} | g6 repaired host census before motif matching")
    print(f"Bipartite {census['bipartite']}/{census['count']}; one-sided 95% rate upper "
          f"{census['bipartite_rate_upper95']:.4%}")
    print(f"Smallest adjacency eigenvalue min/median/max: "
          f"{census['lambda_min']:.5f} / {census['lambda_median']:.5f} / {census['lambda_max']:.5f}; "
          f"below -2.90: {census['lambda_below_minus_2_9']}")
    print("\nLabeled positive controls and normalized spectral edge comparison")
    print("n     m     k   L   sample           bipartite   LM AUROC  SM AUROC     min sigma")
    for n, m, k, blocks in ((600, 2400, 24, 40), (1200, 4800, 32, 60)):
        edges = [(left, right + k // 2) for left, right in sample_bipartite_3regular_bethe(k // 2, 0, rng)]
        signs = _host_signs(edges, k)
        if signs is None or any(signs[left] + signs[right] for left, right in edges):
            raise AssertionError("The labeled bipartite positive control failed signed cancellation")
        print(f"{n:<5} {m:<5} {k:2} {blocks:3} bipartite        signed real cancellation verified")
        log_experiment({"run_id": run_id, "regime": "Labeled bipartite positive control", "n": n,
                        "m": m, "k": k, "L": blocks, "signed_cancellation": True})
        for mode in ("matched_bethe_gf2", "null_control"):
            public, secret = keygen_gf2(n, m, 3, k, blocks, mode=mode, min_host_girth=6,
                                       seed=seed, batch_host_sampling=True)
            mask = np.zeros(m, dtype=bool)
            mask[secret["V_rows"]] = True
            columns = public["H_cols"]
            spectrum = normalized_spectral_edges(build_biadjacency(columns, n), mask)
            realized = None
            if mode != "null_control":
                realized = _realized_host_summary(columns, secret["V_rows"])
            label = "-" if realized is None else f"{realized['bipartite']}/{blocks}"
            top, bottom = spectrum["top"], spectrum["bottom"]
            print(f"{n:<5} {m:<5} {k:2} {blocks:3} {mode:16} {label:>9}   "
                  f"{top['auroc']:8.3f}  {bottom['auroc']:8.3f}   {min(bottom['singular_values']):11.5f}")
            log_experiment({"run_id": run_id, "regime": "Period-two normalized walk spectrum", "seed": seed,
                            "n": n, "m": m, "k": k, "L": blocks, "mode": mode,
                            "realized_hosts": realized, "spectrum": spectrum})
            if realized is not None:
                print(f"      Verified signed cancellations on realized blocks: "
                      f"{realized['verified_signed_cancellations']}/{blocks}")
    print(f"Telemetry logged to {default_log_path()}")


if __name__ == "__main__":
    main()
