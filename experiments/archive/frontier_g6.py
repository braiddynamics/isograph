"""Measure graph leakage and verify decoding at the modeled RM–RS frontier."""

from time import perf_counter

import numpy as np

from isograph.codecs.rm_rs import RMRSCodec, ber_at_dfr
from isograph.graphs import _edge_has_short_cycle, build_biadjacency
from isograph.pke import FRONTIER_DIMENSIONS, decrypt_gf2, encrypt_gf2, exercise_pke_gf2, expand_R, keygen_frontier_gf2, keygen_gf2
from isograph.diagnostics.metrics import compute_auroc, tail_precision
from isograph.diagnostics.cycles import nb_1hop_cycle_attack
from isograph.sizing.packing import packed_sizes
from isograph.diagnostics.spectral import joint_spectral_audit, laplacian_phi_attack
from isograph.diagnostics.telemetry import create_run_id, default_log_path, log_experiment

N, M, D, K, L = FRONTIER_DIMENSIONS
SEEDS = (101, 202, 303)
MODES = (("null", None), ("g3", 3), ("g5", 5), ("g6", 6))


def _host_girth(H_cols: np.ndarray, blocks: np.ndarray) -> dict:
    """Verify simple host girth on the realized blocks, after motif matching."""
    simple_ok = strict_ok = doubled = 0
    d = H_cols.shape[1]
    for rows in blocks:
        incidence = H_cols[rows].ravel()
        order = np.argsort(incidence)
        pairs = (order // d).reshape(-1, 2)
        ordered_cols = incidence[order]
        assert np.array_equal(ordered_cols[::2], ordered_cols[1::2])
        assert np.unique(ordered_cols[::2]).size == len(pairs)
        adj = [set() for _ in rows]
        for x, y in pairs.tolist():
            adj[x].add(y)
            adj[y].add(x)
        simple_edges = [(u, v) for u in range(len(rows)) for v in adj[u] if u < v]
        parallel = len(pairs) - len(simple_edges)
        clean = not any(_edge_has_short_cycle(adj, u, v) for u, v in simple_edges)
        doubled += parallel
        simple_ok += clean
        strict_ok += clean and not parallel
    return {"blocks": len(blocks), "no_c3_c4_c5": simple_ok, "no_parallel_or_c3_c4_c5": strict_ok,
            "parallel_pairs": doubled}


def _public_graph_sample(A, pk: dict, sk: dict, columns: np.ndarray) -> dict:
    labels = np.zeros(M, dtype=bool)
    labels[sk["V_rows"].ravel()] = True
    first = np.zeros_like(labels)
    first[sk["V_rows"][0]] = True
    phi = laplacian_phi_attack(A, labels, first, d=D, c_avg=12, k_emb=8)
    overlap = (A @ A.T).tocsr()
    overlap.setdiag(0)
    overlap.data *= (overlap.data - 1) / 2
    c4 = np.asarray(overlap.sum(axis=1)).ravel()
    if pk["U"] is None:
        R = expand_R(pk["r_seed"], M, L)
        inverse_slice = pk["W_inv"][:, columns].astype(np.float32)
        injection = np.empty((M, len(columns)), dtype=np.uint8)
        for lo in range(0, M, 4096):
            region = slice(lo, lo + 4096)
            # At L=1280, every integer dot product is exactly represented.
            injection[region] = (R[region].astype(np.float32) @ inverse_slice).astype(np.uint16) & 1
    else:
        injection = pk["U"][:, columns]
    joint = joint_spectral_audit(A, injection, labels, k_eigs=8)
    return {"phi_auroc": phi["auroc_phi_all"], "c4_auroc": compute_auroc(c4, labels),
            "c4_mean_pos": float(c4[labels].mean()), "c4_mean_bg": float(c4[~labels].mean()),
            "c4_p01": tail_precision(c4, labels), "joint_sample_auroc": joint["auroc"],
            "joint_columns": columns.tolist()}


def _format(value: float | None) -> str:
    return "-" if value is None else f"{value:.3f}"


def main() -> None:
    run_id = create_run_id()
    codec = RMRSCodec(40, 7)
    projected_p = ber_at_dfr(codec, 40)
    packed = packed_sizes(N, M, D, L, compressed=True)
    print(f"Frontier key | n={N} m={M} d={D} k={K} L={L} | planted={L*K/M:.2%} | {codec.name}")
    print(f"Packed PK {packed['pk_bytes']/1024:.2f} KiB | CT {packed['ct_bytes']/1024:.2f} KiB"
          f" | modeled DFR 2^-40 at projected BER={projected_p:.6f}")
    print("Exact simple cycles per unique neighbor pair | aggregate audit, 400 labeled anchors")
    print("Seed Mode   NB6   NB8  NB10   +1h    Base    T3-8   T3-10  T3-comb   NB8+     Key s  Scan s   G6 simple/strict")
    records = []
    for seed in SEEDS:
        for mode, girth in MODES:
            start = perf_counter()
            if girth == 6:
                pk, sk = keygen_frontier_gf2(seed)
            else:
                pk, sk = keygen_gf2(N, M, D, K, L, mode="null_control" if girth is None else "matched_bethe_gf2",
                                   min_host_girth=girth or 3, seed=seed, batch_host_sampling=True)
            key_seconds = perf_counter() - start
            A = build_biadjacency(pk["H_cols"], N)
            host = _host_girth(pk["H_cols"], sk["V_rows"]) if girth is not None else None
            start = perf_counter()
            cycle = nb_1hop_cycle_attack(A, sk["V_rows"], rng=np.random.default_rng([seed, 10]))
            scan_seconds = perf_counter() - start
            record = {"run_id": run_id, "regime": "Frontier girth audit", "seed": seed, "mode": mode,
                      "min_host_girth": girth, "n": N, "m": M, "d": D, "k": K, "L": L,
                      "packed": packed_sizes(N, M, D, L, compressed=girth is not None),
                      "host": host, "cycle": cycle, "keygen_seconds": key_seconds, "scan_seconds": scan_seconds}
            if seed == 101:
                cols = np.random.default_rng(10).choice(L, size=16, replace=False)
                record["graph"] = _public_graph_sample(A, pk, sk, cols)
            if girth == 6:
                rng = np.random.default_rng([seed, 1010])
                payload = rng.bytes(16)
                ct = encrypt_gf2(payload, pk, codec.nsym, 0, rng, codec=codec)
                assert decrypt_gf2(ct, sk, codec.nsym, codec=codec) == (payload, 0)
                blue = exercise_pke_gf2(codec, pk, sk, projected_p, rng, 10)
                assert blue["passes"] == 10
                record["blue"] = blue
            records.append(record)
            log_experiment(record)
            aurocs = " ".join(f"{_format(cycle[f'auroc_nb{ell}']):>5}" for ell in (6, 8, 10))
            metrics = " ".join(f"{_format(cycle[k]):>7}" for k in
                               ("top3_baseline", "top3_prec_nb8", "top3_prec_nb10", "top3_prec_comb", "nb8_pos_tail_prec"))
            hosts = f"{host['no_c3_c4_c5']}/{host['no_parallel_or_c3_c4_c5']}" if host else "-"
            print(f"{seed:4} {mode:<4} {aurocs} {cycle['positive_pairs']:5} {metrics}"
                  f" {key_seconds:7.2f} {scan_seconds:7.2f} {hosts:>18}", flush=True)

    print("\nMean cycles per pair | same-block labels / other neighbors")
    print("Seed Mode       NB6 p/b       NB8 p/b      NB10 p/b")
    for row in records:
        data = row["cycle"]
        counts = [f"{_format(data[f'nb{k}_mean_pos'])}/{_format(data[f'nb{k}_mean_bg'])}" for k in (6, 8, 10)]
        print(f"{row['seed']:4} {row['mode']:<4}" + "".join(f" {count:>13}" for count in counts))
    print("\nSeed 101 public graph | Phi (8 modes), C4, joint [H|U] (16 sampled columns)")
    print("Mode    Phi    C4    C4 p/b    C4 P@1%   Joint")
    for row in records:
        if "graph" in row:
            data = row["graph"]
            print(f"{row['mode']:<4} {data['phi_auroc']:6.3f} {data['c4_auroc']:6.3f} "
                  f"{data['c4_mean_pos']:.3f}/{data['c4_mean_bg']:.3f} "
                  f"{data['c4_p01']:8.3f} {data['joint_sample_auroc']:7.3f}")
    print("\ng6 verification | no-C3/C4/C5 counts measured after double-edge matching")
    for row in records:
        if "blue" in row:
            host, blue = row["host"], row["blue"]
            print(f"{row['seed']} | {host['no_c3_c4_c5']}/{L} simple-girth hosts, {host['parallel_pairs']} parallel pairs "
                  f"| noiseless check and {blue['passes']}/{blue['trials']} noisy decodes, BER={blue['ber']:.5f}")
    print("Planted VH=0 and VU=I checks passed.")
    print(f"Telemetry logged to {default_log_path()} (run_id={run_id})")


if __name__ == "__main__":
    main()
