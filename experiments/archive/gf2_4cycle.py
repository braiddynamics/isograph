"""Compare dense and compressed injection on matched binary Bethe covers."""

from argparse import ArgumentParser
from time import perf_counter

import numpy as np

from isograph.codecs.golay import encode_payload
from isograph.graphs import build_biadjacency
from isograph.pke import decrypt_gf2, encrypt_gf2, expand_R, keygen_gf2, public_injection_gf2
from isograph.sizing.baselines import evaluate_128bit_feasibility, golay_monte_carlo, isd_audit
from isograph.diagnostics.kikuchi import cycle8_approx_attack, kikuchi_order2_attack
from isograph.diagnostics.metrics import folded_auroc
from isograph.diagnostics.motifs import _exact_simple_6cycles_per_row, motif_attack
from isograph.sizing.packing import packed_sizes, projected_ber
from isograph.diagnostics.spectral import hashimoto_attack, joint_spectral_audit, laplacian_phi_attack
from isograph.diagnostics.telemetry import create_run_id, default_log_path, log_experiment

SEEDS = (101, 202, 303, 404, 505)
MODES = ("null_control", "matched_bethe_gf2", "matched_bethe_gf2_compressed")
K_EIGS = 12
METRICS = {
    "Dec%": "dec_pct", "BER": "ber", "Phi_K": "auroc_phi_all", "Hashi": "auroc_nb_all",
    "C4": "auroc_c4", "C6": "auroc_c6", "C8_res": "auroc_c8_resid", "Kik2": "auroc_kik2_all",
    "Joint U": "auroc_joint_u", "Joint R": "auroc_joint_r", "P@1%": "p01_max",
    "P@1% shared": "p01_max_shared",
}


def _graph_audit(A, planted_mask: np.ndarray, first_vantage: np.ndarray, d: int) -> dict:
    m, n = A.shape
    c_avg = m * d / n
    overlap = (A @ A.T).tocsr()
    overlap.setdiag(0)
    overlap.eliminate_zeros()
    pairs = overlap.copy()
    pairs.data = pairs.data * (pairs.data - 1) / 2
    c4 = np.asarray(pairs.sum(axis=1)).ravel()
    excess = overlap.copy()
    excess.data -= 1
    excess.eliminate_zeros()
    c6 = _exact_simple_6cycles_per_row(A, overlap, excess)

    return {
        **laplacian_phi_attack(A, planted_mask, first_vantage, d=d, c_avg=c_avg, k_emb=K_EIGS),
        **hashimoto_attack(A, planted_mask, first_vantage, d=d, c_avg=c_avg, k_eigs=K_EIGS, biregular_svd=True),
        **motif_attack(A, planted_mask),
        **kikuchi_order2_attack(A, planted_mask, first_vantage, k_eigs=K_EIGS),
        **cycle8_approx_attack(A, planted_mask, c4_counts=c4, c6_counts=c6),
    }


def _decode_trials(pk: dict, sk: dict, msg: bytes, nsym: int, noise_rate: float, trials: int, seed: int) -> dict:
    rng = np.random.default_rng([seed, 999])
    expected = encode_payload(msg, nsym)
    passes = 0
    rates = []
    for _ in range(trials):
        ct = encrypt_gf2(msg, pk, nsym, noise_rate, rng)
        decoded, _, ber = decrypt_gf2(ct, sk, nsym, expected_bits=expected)
        passes += decoded == msg
        rates.append(ber)
    return {"passes": passes, "trials": trials, "dec_pct": 100 * passes / trials, "ber": float(np.mean(rates))}


def run_gf2_regime(run_id: str, log_path: str, *, sparse: bool = False) -> None:
    n, m, msg, nsym = (2400, 9600, b"I", 2) if sparse else (2048, 8192, b"ISOG", 8)
    d, k, noise_rate, trials = 3, 24, 0.006, 20
    L = encode_payload(msg, nsym).size
    regime = "GF2 Golay-RS 15% planted" if sparse else "GF2 Golay-RS paired seeds"
    params = {"n": n, "m": m, "d": d, "k": k, "L": L, "nsym": nsym,
              "payload_bytes": len(msg), "noise_rate": noise_rate, "trials": trials, "k_eigs": K_EIGS}
    counts = {mode: [] for mode in MODES}
    base_rate = L * k / m
    print(f"GF(2) | n={n}, m={m}, d={d}, k={k}, L={L} | RS({len(msg) + nsym},{len(msg)}) + Golay(20,8,8)")
    print(f"Channel noise={noise_rate:.4f} | predicted projected BER={projected_ber(k, noise_rate):.4f}"
          f" | positive-row baseline={base_rate:.4f} | {trials} trials per seed")
    print(f"{'Seed':>4}  {'Mode':<28} {'Dec%':>6} {'BER':>7} {'Joint U':>8} {'Joint R':>8} {'P@1% max':>9} {'PK bytes':>9}")

    for seed in SEEDS:
        for label in MODES:
            compressed = label.endswith("_compressed")
            mode = label.removesuffix("_compressed")
            start = perf_counter()
            pk, sk = keygen_gf2(n, m, d, k, L, mode=mode, seed=seed, compress_u=compressed)
            keygen_sec = perf_counter() - start
            blue = ({"status": "null_control"} if mode == "null_control"
                    else _decode_trials(pk, sk, msg, nsym, noise_rate, trials, seed))

            start = perf_counter()
            planted = np.zeros(m, dtype=np.uint8)
            planted[sk["V_rows"].ravel()] = 1
            first = np.zeros(m, dtype=np.uint8)
            first[sk["V_rows"][0]] = 1
            A = build_biadjacency(pk["H_cols"], n)
            if compressed:
                assert np.array_equal(pk["H_cols"], paired_cols)
                assert np.array_equal(sk["V_rows"], paired_rows)
                assert blue == paired_blue, "Paired encoding changed the projected noise or decoding"
                graph = paired_graph
            else:
                graph = _graph_audit(A, planted, first, d)
                if mode != "null_control":
                    paired_cols, paired_rows, paired_blue, paired_graph = pk["H_cols"], sk["V_rows"], blue, graph

            U = public_injection_gf2(pk)
            if mode != "null_control":
                assert np.array_equal(np.bitwise_xor.reduce(U[sk["V_rows"]], axis=1), np.eye(L, dtype=np.uint8))
            joint_u = joint_spectral_audit(A, U, planted, K_EIGS)
            red = {**graph, "auroc_joint_u": joint_u["auroc"], "p01_joint_u": joint_u["p01"],
                   "sigma_joint_u": joint_u["sigma_top"], **isd_audit(n, m, k, L, noise_rate, payload_rank=8 * len(msg))}
            shared_p01 = max(value for key, value in red.items() if key.startswith("p01_"))
            if compressed:
                R = expand_R(pk["r_seed"], m, L)
                joint_r = joint_spectral_audit(A, R, planted, K_EIGS)
                red.update(auroc_joint_r=joint_r["auroc"], p01_joint_r=joint_r["p01"],
                           sigma_joint_r=joint_r["sigma_top"])
            red["p01_max"] = max(value for key, value in red.items() if key.startswith("p01_"))
            red["p01_max_shared"] = shared_p01
            packing = packed_sizes(n, m, d, L, compressed)
            record = {"run_id": run_id, "regime": regime, "mode": label,
                      "seed": seed, "params": params, "packed": packing, "blue_team": blue, "red_team": red,
                      "timing_sec": {"keygen": keygen_sec, "redteam": perf_counter() - start},
                      "graph_audit_reused": compressed, "planted_baseline": base_rate}
            log_experiment(record, log_path)
            counts[label].append(record)
            dec = f"{blue['dec_pct']:.0f}%" if "dec_pct" in blue else "–"
            ber = f"{blue['ber']:.4f}" if "ber" in blue else "–"
            r_score = f"{folded_auroc(red['auroc_joint_r']):.4f}" if compressed else "–"
            print(f"{seed:>4}  {label:<28} {dec:>6} {ber:>7} {folded_auroc(joint_u['auroc']):>8.4f}"
                  f" {r_score:>8} {red['p01_max']:>9.4f} {packing['pk_bytes']:>9}", flush=True)

    print("\nFive-seed summary (mean ± sample SD, max). AUROCs folded around 0.5.")
    print(f"{'Metric':<13}" + "".join(f"{label:<30}" for label in MODES))
    summaries = {label: {} for label in MODES}
    for name, key in METRICS.items():
        cells = []
        for label, records in counts.items():
            values = []
            for rec in records:
                value = rec["blue_team"].get(key, rec["red_team"].get(key))
                if value is not None:
                    values.append(folded_auroc(value) if key.startswith("auroc_") else value)
            if not values:
                cells.append("–")
                continue
            values = np.asarray(values)
            summary = {"mean": float(values.mean()), "sample_sd": float(values.std(ddof=1)), "max": float(values.max())}
            summaries[label][key] = summary
            digits = 1 if key == "dec_pct" else 4
            cells.append(f"{summary['mean']:.{digits}f} ± {summary['sample_sd']:.{digits}f}, {summary['max']:.{digits}f}")
        print(f"{name:<13}" + "".join(f"{cell:<30}" for cell in cells))
    summary_regime = regime if sparse else "GF2 Golay-RS summary"
    for label, summary in summaries.items():
        log_experiment({"run_id": run_id, "regime": summary_regime, "record_type": "summary", "mode": label, "seeds": SEEDS,
                        "params": params, "packed": counts[label][0]["packed"], "summary": summary}, log_path)


def print_sizing(run_id: str, log_path: str) -> None:
    mc = golay_monte_carlo()
    print("\nGolay symbol error cross-check (100,000 blocks per rate, simulated/exact)")
    for row in mc:
        print(f"  p={row['projected_ber']:.2f}  {row['sample_symbol_error']:.5f}/{row['exact_symbol_error']:.5f}")
    log_experiment({"run_id": run_id, "regime": "GF2 Golay Monte Carlo", "results": mc}, log_path)

    print("\n128-bit trial-count target (heuristic ISD, exact BSC/RS error model)")
    print("r RS  DFR      n    k     eta     p    H KiB  U KiB  PK KiB  CT KiB  dense U MiB  w_null  k<w")
    for row in evaluate_128bit_feasibility():
        print(f"{row['r']:1} {row['n_out']:2} 2^-{row['dfr_bits_target']:<2} {row['n']:6} {row['k']:4}"
              f" {row['noise_rate']:.5f} {row['projected_ber']:.3f} {row['h_bytes']/1024:8.1f}"
              f" {row['u_bytes']/1024:6.1f} {row['pk_bytes']/1024:7.1f} {row['ct_bytes']/1024:7.1f}"
              f" {row['u_dense_bytes']/1024**2:12.1f} {row['unplanted_even_cover_scale']:7.0f}"
              f"  {'yes' if row['below_even_cover_scale'] else 'no'}")
        log_experiment({"run_id": run_id, "regime": "GF2 feasibility model", **row}, log_path)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sparse", action="store_true", help="Run the 15%% planted-row audit instead of the default benchmark and sizing")
    args = parser.parse_args()
    run_id = create_run_id()
    log_path = default_log_path()
    run_gf2_regime(run_id, log_path, sparse=args.sparse)
    if not args.sparse:
        print_sizing(run_id, log_path)
    print(f"\nTelemetry logged to {log_path} (run_id={run_id})")
