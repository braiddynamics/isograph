"""Compare proposed sizing proxies and verify a sparse-injection research key."""

from functools import cache
import math
from time import perf_counter

import numpy as np

from isograph.sizing.frontier import _smallest_feasible
from isograph.sizing.dumer import dumer_isd_bitops
from isograph.diagnostics.cycles import nb_1hop_cycle_attack
from isograph.sizing.peeling import kikuchi_nc_work, peeling_isd_bitops
from isograph.sizing.packing import elias_fano_packed_sizes, projected_ber
from isograph.diagnostics.spectral import normalized_spectral_edges
from isograph.codecs.rm_rs import RMRSCodec, ber_at_dfr
from isograph.graphs import (
    build_biadjacency, inject_matched_double_edges, is_connected_nonbipartite,
    labeled_host, minimum_background_rows, repair_host_girth, sample_d_regular_host,
)
from isograph.pke import (
    HARDENED_DIMENSIONS, HARDENED_HOST_GIRTH, HARDENED_NOISE_RATE, _expand_R1_with_sizes,
    compile_sender_cache, decrypt_gf2, encrypt_gf2, keygen_hardened_gf2,
)
from isograph.diagnostics.telemetry import create_run_id, default_log_path, log_experiment

TARGET = 128
N_MAX = 150_000
K_MAX = 160
D1 = 6
SEED = 101


@cache
def _key_models(n, m, k, length):
    key = dumer_isd_bitops(m, m - n - 128, k, length, gauss_model="amortized")["log2_bitops"]
    if key < TARGET:
        return key, None
    return key, peeling_isd_bitops(n, m, 3, k, length, extra_eqs=128)


def _packed(n, m, length):
    flat = elias_fano_packed_sizes(n, m, 3, length)
    factor = 32 + 2 * length * 128 // 8
    return {"pk_flat_bytes": flat["h_flat_bytes"] + factor, "pk_ef_bytes": flat["h_ef_bytes"] + factor,
            "ct_bytes": flat["ct_bytes"], "shake_min_bytes": 2 * m * D1}


def size_candidate(c, codec, dfr_bits):
    """Find the smallest row count on a bounded, increasing-work search."""
    length = codec.block_bits
    step = 3 // math.gcd(c, 3)
    best = None
    p = ber_at_dfr(codec, dfr_bits)
    for k in range(4, K_MAX + 1, 2):
        ceiling = min(N_MAX, (3 * (best["m"] - 1)) // c) if best else N_MAX
        if ceiling < 3 * k // 2 or ceiling * c // 3 < length * k + 3:
            continue
        if kikuchi_nc_work(ceiling, c, k)["log2_states"] < TARGET:
            continue
        eta = -0.5 * math.expm1(math.log1p(-2 * p) / k) * (1 - 1e-9)

        def evaluate(units):
            n = units * step
            m = n * c // 3
            if (length * k > m - minimum_background_rows(n, m, 3)
                    or k >= math.e * n / (27 * (c / 3)**2)):
                return None
            kikuchi = kikuchi_nc_work(n, c, k)
            if kikuchi["log2_states"] < TARGET:
                return None
            ct = dumer_isd_bitops(m, n + 128, round(eta * m), gauss_model="amortized")["log2_bitops"]
            if ct < TARGET:
                return None
            key, peeling = _key_models(n, m, k, length)
            if peeling is None or peeling["log2_bitops"] < TARGET:
                return None
            return {"n": n, "m": m, "k": k, "L": length, "c": c, "n_out": codec.n_out,
                    "target_dfr_bits": dfr_bits, "dfr": codec.failure_probability(projected_ber(k, eta)),
                    "eta": eta, "key_bits": key, "ct_bits": ct, "peeling": peeling, "kikuchi": kikuchi,
                    "planted_fraction": length * k / m, **_packed(n, m, length)}

        candidate = _smallest_feasible(evaluate, ceiling // step)
        if candidate is not None:
            best = candidate
    return best


def _host_cycles(edges, k, maximum=8):
    """Count simple cycles once per undirected cycle, plus parallel-edge pairs."""
    neighbors = [set() for _ in range(k)]
    counts = dict.fromkeys(range(2, maximum + 1), 0)
    for u, v in edges:
        counts[2] += v in neighbors[u]
        neighbors[u].add(v)
        neighbors[v].add(u)
    for start in range(k):
        pending = [(start,)]
        while pending:
            path = pending.pop()
            for end in neighbors[path[-1]]:
                if end == start and len(path) >= 3 and path[1] < path[-1]:
                    counts[len(path)] += 1
                elif end > start and end not in path and len(path) < maximum:
                    pending.append((*path, end))
    return counts


def _pilot(params, girth):
    rng = np.random.default_rng([SEED, girth])
    n, m, k = (params[key] for key in ("n", "m", "k"))
    totals = [{length: 0 for length in range(2, 9)} for _ in range(2)]
    compliant = [0, 0]
    seconds = 0.0
    trials = 12
    for _ in range(trials):
        start = perf_counter()
        edges = repair_host_girth(sample_d_regular_host(k, 3, rng, batch_proposals=True), k, girth, rng)
        matched = inject_matched_double_edges(edges, k, int(rng.poisson(k * (6 * m / n - 3) / m)), rng)
        seconds += perf_counter() - start
        for i, host in enumerate((edges, matched)):
            cycles = _host_cycles(host, k)
            compliant[i] += not any(cycles[length] for length in range(2, girth))
            for length, count in cycles.items():
                totals[i][length] += count
    c = params["c"]
    # Direct planted cycles only. The random biregular Poisson variance is a proxy.
    trace_z = {2 * length: totals[1][length] / trials * params["L"]
               / math.sqrt((2 * (c - 1))**length / (2 * length)) for length in (6, 7, 8)}
    return {"girth": girth, "hosts": trials, "pre_passes": compliant[0], "post_passes": compliant[1],
            "pre_cycles": totals[0], "post_cycles": totals[1], "direct_trace_z_proxy": trace_z,
            "sample_seconds": seconds, "extrapolated_host_seconds": seconds / trials * params["L"]}


def _live():
    _, m, _, k, length = HARDENED_DIMENSIONS
    codec = RMRSCodec(40, 7)
    start = perf_counter()
    pk, sk = keygen_hardened_gf2(seed=SEED)
    key_seconds = perf_counter() - start
    _, shake_consumed, shake_generated = _expand_R1_with_sizes(pk["r_seed"], m, 2 * length, pk["d1"])
    start = perf_counter()
    sender_cache = compile_sender_cache(pk)
    cache_seconds = perf_counter() - start
    assert not np.any(np.lexsort(pk["H_cols"].T[::-1]) != np.arange(m))
    assert np.array_equal(np.bitwise_xor.reduce(sender_cache[sk["V_rows"]], axis=1), codec.generator_matrix())
    for rows in sk["V_rows"]:
        cols = pk["H_cols"][rows]
        assert not np.any(np.bincount(cols.ravel()) & 1)
        assert is_connected_nonbipartite(labeled_host(cols), k)
    rng = np.random.default_rng(SEED)
    cold, cached, decoded = [], [], []
    for trial in range(21):
        payload = rng.bytes(16)
        seed = int(rng.integers(2**32))
        eta = 0 if trial == 0 else HARDENED_NOISE_RATE
        start = perf_counter()
        first = encrypt_gf2(payload, pk, codec.nsym, eta, np.random.default_rng(seed), codec=codec)
        cold.append(perf_counter() - start)
        start = perf_counter()
        second = encrypt_gf2(payload, pk, codec.nsym, eta, np.random.default_rng(seed),
                             codec=codec, sender_cache=sender_cache)
        cached.append(perf_counter() - start)
        assert np.array_equal(first, second)
        start = perf_counter()
        assert decrypt_gf2(first, sk, codec.nsym, codec=codec)[0] == payload
        decoded.append(perf_counter() - start)
    graph = build_biadjacency(pk["H_cols"], pk["n"])
    mask = np.zeros(m, dtype=bool)
    mask[sk["V_rows"]] = True
    cycles = nb_1hop_cycle_attack(graph, sk["V_rows"], sample_anchors=80, rng=rng)
    spectral = normalized_spectral_edges(graph, mask)
    post_cycles = dict.fromkeys(range(2, 9), 0)
    post_passes = 0
    for rows in sk["V_rows"][:32]:
        counts = _host_cycles(labeled_host(pk["H_cols"][rows]), k)
        post_passes += all(counts[cycle] == 0 for cycle in range(2, HARDENED_HOST_GIRTH))
        for length, count in counts.items():
            post_cycles[length] += count
    return {"key_seconds": key_seconds, "cache_seconds": cache_seconds,
            "shake_consumed_bytes": shake_consumed, "shake_generated_bytes": shake_generated,
            "cached_shake_generated_bytes": 0, "sender_cache_bytes": sender_cache.nbytes,
            "connected_nonbipartite_blocks": len(sk["V_rows"]),
            "cold_median_seconds": float(np.median(cold)), "cached_median_seconds": float(np.median(cached)),
            "decrypt_median_seconds": float(np.median(decoded)), "round_trips": len(cold),
            "post_sample_hosts": 32, "post_sample_passes": post_passes,
            "post_sample_cycles": post_cycles, "cycles": cycles, "spectral": spectral}


def main():
    run_id = create_run_id()
    print(f"Run {run_id} | sparse-factored frontier | analytical proxies and correctness", flush=True)
    print("\nPart 1 | Previous baseline, analytical 2-core model")
    baseline = []
    for extra in (0, 128, 1280):
        optimal = peeling_isd_bitops(28230, 112920, 3, 64, 1280, extra)
        print(f"extra={extra:4}: best q={optimal['q']:.2f}, estimated log2 work={optimal['log2_bitops']:.2f}")
        for q in (0.47, 0.50, 0.56, 0.60):
            row = peeling_isd_bitops(28230, 112920, 3, 64, 1280, extra, q_grid=(q,))
            baseline.append({"extra_eqs": extra, **row})
            print(f"  q={q:.2f} core={row['m_peeled']}/{row['n_peeled']} work={row['log2_bitops']:.2f}")
    log_experiment({"run_id": run_id, "regime": "Analytical peeling baseline", "rows": baseline})

    print("\nPart 2 | Bounded model search (Kikuchi state count is a sizing filter)")
    print("DFR   c  RS       n        m    k    L    Key   Peel   States    CTw   plant%   flat PK     EF PK      CT  SHAKE min")
    candidates = []
    for bits in (40, 64):
        for c in (10, 12):
            for n_out in (40, 48, 56):
                row = size_candidate(c, RMRSCodec(n_out, 7), bits)
                if row is None:
                    print(f"{bits:3} {c:3} {n_out:3} no candidate in bounds", flush=True)
                    continue
                candidates.append(row)
                print(f"{bits:3} {c:3} {n_out:3} {row['n']:7} {row['m']:8} {row['k']:4} {row['L']:4}"
                      f" {row['key_bits']:7.2f} {row['peeling']['log2_bitops']:6.2f}"
                      f" {row['kikuchi']['log2_states']:8.2f} {row['ct_bits']:6.2f}"
                      f" {row['planted_fraction']*100:8.2f} {row['pk_flat_bytes']/1024:9.2f}"
                      f" {row['pk_ef_bytes']/1024:9.2f} {row['ct_bytes']/1024:7.2f}"
                      f" {row['shake_min_bytes']/1024:10.2f}", flush=True)
    log_experiment({"run_id": run_id, "regime": "Sparse-factored sizing proxies", "rows": candidates})
    print("\nPart 3 | Host pilot and full-key correctness", flush=True)
    n, m, d, k, length = HARDENED_DIMENSIONS
    params = {"n": n, "m": m, "d": d, "k": k, "L": length, "c": d * m // n, "n_out": 40,
              "eta": HARDENED_NOISE_RATE, "planted_fraction": k * length / m, **_packed(n, m, length)}
    pilots = [_pilot(params, girth) for girth in (7, 8)]
    for pilot in pilots:
        pre = "/".join(str(pilot["pre_cycles"][cycle]) for cycle in (6, 7, 8))
        post = "/".join(str(pilot["post_cycles"][cycle]) for cycle in (6, 7, 8))
        print(f"g{pilot['girth']}: {pilot['sample_seconds']:.2f}s pilot, "
              f"{pilot['extrapolated_host_seconds']:.1f}s projected host time, "
              f"girth passes pre/post {pilot['pre_passes']}/{pilot['post_passes']} of {pilot['hosts']}; "
              f"host C6/C7/C8 pre {pre}, post {post}; "
              f"direct trace Z proxy {pilot['direct_trace_z_proxy']}", flush=True)
    print(f"Live preset (n,m,k,L)=({n},{m},{k},{length}), g{HARDENED_HOST_GIRTH}, "
          f"eta={HARDENED_NOISE_RATE:.10g}", flush=True)
    live = _live()
    print(f"Keygen {live['key_seconds']:.2f}s; sender-cache build {live['cache_seconds']:.3f}s")
    print(f"SHAKE cold start: {live['shake_consumed_bytes']/1024:.2f} KiB consumed; "
          f"{live['shake_generated_bytes']/1024:.2f} KiB generated; "
          f"cached: {live['cached_shake_generated_bytes']} fresh bytes")
    print(f"Canonical rows and both projection identities verified; "
          f"{live['connected_nonbipartite_blocks']}/{length} hosts connected and non-bipartite")
    print(f"{live['round_trips']}/21 decoded, cold and cached ciphertexts identical; median "
          f"cold/cached/decrypt {1000*live['cold_median_seconds']:.2f}/"
          f"{1000*live['cached_median_seconds']:.2f}/{1000*live['decrypt_median_seconds']:.2f}ms")
    post = "/".join(str(live["post_sample_cycles"][cycle]) for cycle in (6, 7, 8))
    print(f"Realized girth in sampled hosts: {live['post_sample_passes']}/{live['post_sample_hosts']}; "
          f"host C6/C7/C8 {post}")
    print(f"NB6/8/10 AUROC: {[round(live['cycles'][f'auroc_nb{i}'], 3) for i in (6, 8, 10)]}; "
          f"LM/SM AUROC: {[round(live['spectral'][edge]['auroc'], 3) for edge in ('top', 'bottom')]}")
    log_experiment({"run_id": run_id, "regime": "Sparse-factored live correctness", "params": params,
                    "girth_pilots": pilots, "girth": HARDENED_HOST_GIRTH, **live})
    print(f"Telemetry logged to {default_log_path()}")


if __name__ == "__main__":
    main()
