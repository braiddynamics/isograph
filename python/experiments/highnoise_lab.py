"""Measure real high-noise codecs and the compressed Isograph data path."""

import math
from time import perf_counter

import numpy as np
from scipy.stats import beta, binom

from isograph.coding_highnoise import GolayRSCodec, PolarSCLCodec, RMRSCodec, ber_at_dfr, rm_leader_histogram
from isograph.graphs import build_biadjacency
from isograph.pke_gf2 import decrypt_gf2, encrypt_gf2, exercise_pke_gf2, expand_R, keygen_gf2
from isograph.audit.bp_frontier import _linear_candidate
from isograph.audit.dumer_isd import calibrate_dumer_isd, dumer_isd_bitops, gallager_max_ber
from isograph.audit.metrics import folded_auroc, tail_precision
from isograph.audit.sizing import packed_sizes
from isograph.audit.spectral import joint_spectral_audit, laplacian_phi_attack
from isograph.telemetry import create_run_id, default_log_path, log_experiment

PAYLOAD = bytes(range(16))
KEY_SEEDS = (101, 202, 303, 404, 505)
POLAR_GRID = (0.10, 0.12, 0.14, 0.15, 0.16, 0.17, 0.18)


def _calibration(run_id: str) -> None:
    rows = calibrate_dumer_isd()
    print("Dumer calibration | log2 modeled bit operations")
    print(f"{'Reference':<25} {'Naive':>10} {'Gauss only':>12} {'Gauss+list':>12} {'Target':>10}")
    for row in rows:
        params = row["m"], row["k_dim"], row["w"], row["num_targets"]
        old = dumer_isd_bitops(*params, gauss_model="naive")["log2_bitops"]
        gauss = dumer_isd_bitops(*params, list_model="full")["log2_bitops"]
        print(f"{row['case']:<25} {old:10.2f} {gauss:12.2f} {row['log2_bitops']:12.2f} {'135-148':>10}")
        row.update(naive_bitops=old, gauss_only_bitops=gauss)
    log_experiment({"run_id": run_id, "regime": "High-noise Dumer calibration", "rows": rows})


def _exact_codecs(run_id: str) -> list[tuple[GolayRSCodec | RMRSCodec, dict]]:
    codecs = [GolayRSCodec(n) for n in (32, 48, 64)] + [RMRSCodec(n) for n in (40, 48, 56)]
    print("\nExact BSC/RS failure model | 16-byte payload")
    print(f"{'Codec':<22} {'L':>5} {'BER @ 2^-40':>14} {'BER @ 2^-64':>14}")
    results = []
    for codec in codecs:
        encoded = codec.encode(PAYLOAD)
        assert encoded.size == codec.block_bits and codec.decode(encoded) == (PAYLOAD, 0)
        rates = {bits: ber_at_dfr(codec, bits) for bits in (40, 64)}
        results.append((codec, rates))
        print(f"{codec.name:<22} {codec.block_bits:5} {rates[40]:14.6f} {rates[64]:14.6f}", flush=True)
        log_experiment({"run_id": run_id, "regime": "Exact high-noise codec", "codec": codec.name,
                        "L": codec.block_bits, "ber_by_dfr_bits": rates,
                        "dfr": {bits: codec.failure_probability(p) for bits, p in rates.items()}})
    log_experiment({"run_id": run_id, "regime": "RM coset leaders", "histogram": rm_leader_histogram()})
    print("Noiseless Golay-RS and RM-RS round trips passed.")
    return results


def _polar_samples(codec: PolarSCLCodec, rng: np.random.Generator, blocks: int) -> tuple[np.ndarray, ...]:
    payloads = rng.integers(0, 256, (blocks, 16), dtype=np.uint8)
    encoded = codec.encode_many(payloads)
    uniforms = rng.random(encoded.shape, dtype=np.float32)
    return payloads, encoded, uniforms


def _polar_fer(codec: PolarSCLCodec, samples: tuple[np.ndarray, ...], p: float, list_size: int) -> dict:
    payloads, encoded, uniforms = samples
    start = perf_counter()
    failures = 0
    for lo in range(0, len(payloads), 128):
        block = slice(lo, lo + 128)
        received = encoded[block] ^ (uniforms[block] < p)
        decoded, valid = codec.decode_many(received, p, list_size=list_size)
        failures += int(np.count_nonzero(~valid | np.any(decoded != payloads[block], axis=1)))
    blocks = len(payloads)
    upper = float(beta.ppf(0.95, failures + 1, blocks - failures)) if failures < blocks else 1.0
    return {"p": p, "list_size": list_size, "failures": failures, "blocks": blocks,
            "fer": failures / blocks, "one_sided_95_upper": upper, "seconds": perf_counter() - start}


def _polar_sweep(run_id: str) -> dict | None:
    codec = PolarSCLCodec()
    encoded = codec.encode(PAYLOAD)
    for size in (8, 16):
        assert codec.decode(encoded, 0.0, size) == PAYLOAD
    print("\nCRC-16 Polar(1024,144) | noiseless SCL-8 and SCL-16 round trips passed")
    print("BSC pilot | 2,000 blocks per point | entries are frame errors")
    print(f"{'BER':>6} {'SCL-8':>9} {'SCL-16':>9}", flush=True)
    samples = _polar_samples(codec, np.random.default_rng(808), 2000)
    candidates = []
    for p in POLAR_GRID:
        eight, sixteen = (_polar_fer(codec, samples, p, size) for size in (8, 16))
        print(f"{p:6.3f} {eight['failures']:9} {sixteen['failures']:9}", flush=True)
        log_experiment({"run_id": run_id, "regime": "Polar pilot", "rows": [eight, sixteen]})
        if sixteen["fer"] < 1e-3:
            candidates.append(p)
    for p in reversed(candidates):
        # Use an independent sample for confirmation at each pilot-selected rate.
        confirm = _polar_samples(codec, np.random.default_rng([1808, round(1000 * p)]), 5000)
        row = _polar_fer(codec, confirm, p, 16)
        print(f"SCL-16 confirm p={p:.3f}: {row['failures']}/5000 failures, "
              f"individual one-sided 95% upper={row['one_sided_95_upper']:.6f}", flush=True)
        log_experiment({"run_id": run_id, "regime": "Polar independent confirmation", **row})
        if row["one_sided_95_upper"] <= 1e-3:
            return row
    return None


def _packing_converse(length: int, payload_bits: int, p: float) -> float:
    """Sphere-counting lower bound on average BSC error for equiprobable payloads."""
    budget = 1 << (length - payload_bits)
    count = 0
    for weight in range(length + 1):
        shell = math.comb(length, weight)
        if count + shell > budget:
            omitted = (count + shell - budget) / shell
            return float(binom.sf(weight, length, p) + omitted * binom.pmf(weight, length, p))
        count += shell
    raise AssertionError("Invalid sphere-counting budget")


def _gallager(run_id: str) -> None:
    print("\nGallager random-coding achievability (independent of the measured codecs)")
    print(f"{'L':>5} {'BER @ 2^-40':>14} {'BER @ 2^-64':>14} {'BER @ 2^-128':>14}")
    rows = []
    for L in (1024, 1280, 1536):
        rates = {t: gallager_max_ber(L, 128, t) for t in (40, 64, 128)}
        rows.append({"L": L, "ber_by_dfr_bits": rates})
        print(f"{L:5} " + " ".join(f"{rate:14.6f}" for rate in rates.values()))
    converse = _packing_converse(1024, 128, 0.19)
    print(f"BSC sphere-counting converse at L=1024, p=0.190: DFR >= 2^-{-math.log2(converse):.2f}")
    log_experiment({"run_id": run_id, "regime": "Gallager and BSC converse", "rows": rows,
                    "L1024_p019_sphere_dfr_lower": converse})


def _frontier(run_id: str, exact: list[tuple[GolayRSCodec | RMRSCodec, dict]],
              polar: dict | None) -> tuple[GolayRSCodec | RMRSCodec, dict]:
    def size(label: str, p: float, length: int) -> dict | None:
        choices = [_linear_candidate(label, p, length, r, 128, gauss_model="amortized") for r in (3, 4, 6)]
        return min((row for row in choices if row is not None), key=lambda row: row["pk_bytes"], default=None)

    rows = []
    chosen = None
    for target in (40, 64):
        for family in (GolayRSCodec, RMRSCodec):
            choices = []
            for candidate, rates in exact:
                if isinstance(candidate, family):
                    row = size(candidate.name, rates[target], candidate.block_bits)
                    if row:
                        choices.append((candidate, {**row, "reliability": f"DFR 2^-{target}"}))
            candidate, row = min(choices, key=lambda pair: pair[1]["pk_bytes"])
            rows.append(row)
            if target == 40 and (chosen is None or row["pk_bytes"] < chosen[1]["pk_bytes"]):
                chosen = candidate, row
    if polar:
        row = size("Polar SCL-16", 0.85 * polar["p"], 1024)
        if row:
            rows.append({**row, "reliability": "FER pilot x0.85"})
    rows.extend(({"scheme": "Classic McEliece 348864", "pk_bytes": 261120, "ct_bytes": 96, "reliability": "reference"},
                 {"scheme": "BIKE-L1", "pk_bytes": 1541, "ct_bytes": 1573, "reliability": "reference"}))
    print("\nAmortized-ISD frontier | modeled 128-bit work target")
    print(f"{'Design':<24} {'Reliability':<16} {'L':>5} {'k':>4} {'m':>8} {'p':>8} {'PK KiB':>8} {'CT KiB':>8}")
    for row in rows:
        values = (f"{row['L']:5} {row['k']:4} {row['m']:8} {row['projected_ber']:8.5f}"
                  if "L" in row else " " * 28)
        print(f"{row['scheme']:<24} {row['reliability']:<16} {values}"
              f" {row['pk_bytes']/1024:8.2f} {row['ct_bytes']/1024:8.2f}")
    if polar is None:
        print("Polar sizing withheld because no SCL-16 point passed the independent FER check.")
    log_experiment({"run_id": run_id, "regime": "High-noise amortized frontier", "rows": rows})
    assert chosen is not None
    return chosen


def _audit(pk: dict, sk: dict, sample_columns: np.ndarray) -> dict:
    A = build_biadjacency(pk["H_cols"], pk["n"])
    mask = np.zeros(pk["m"], dtype=np.uint8)
    mask[sk["V_rows"].ravel()] = 1
    first = np.zeros_like(mask)
    first[sk["V_rows"][0]] = 1
    phi = laplacian_phi_attack(A, mask, first, d=pk["d"], c_avg=4 * pk["d"], k_emb=8)
    overlap = (A @ A.T).tocsr()
    overlap.setdiag(0)
    overlap.data = overlap.data * (overlap.data - 1) / 2
    cycles = np.asarray(overlap.sum(axis=1)).ravel()
    if pk["U"] is None:
        R = expand_R(pk["r_seed"], pk["m"], pk["L"])
        injection = (R @ pk["W_inv"][:, sample_columns]) & 1
    else:
        injection = pk["U"][:, sample_columns]
    joint = joint_spectral_audit(A, injection, mask, k_eigs=8)
    return {"phi_auroc_folded": folded_auroc(phi["auroc_phi_all"]), "c4_p01": tail_precision(cycles, mask),
            "joint_sample_auroc_folded": folded_auroc(joint["auroc"]), "planted_baseline": float(mask.mean())}


def _live(run_id: str, codec: GolayRSCodec | RMRSCodec, sized: dict) -> None:
    L, k, d = codec.block_bits, 8, 3
    m = 24 * L
    n = m // 4
    projected_p = sized["projected_ber"]
    print(f"\nFive-seed compressed PKE smoke | {codec.name} | n={n}, m={m}, d={d}, k={k}, L={L}")
    print("Graph and joint smoke use eight spectral modes and 16 sampled injection columns; positives are 1/3 of rows.")
    print("Batched host proposals preserve the sampling rule and change the seed stream.")
    print(f"{'Seed':>5} {'Dec':>7} {'BER':>8} {'Phi P/N':>15} {'C4 P@1% P/N':>17} {'Joint P/N':>15} {'Key s':>8}", flush=True)
    for seed in KEY_SEEDS:
        rng = np.random.default_rng([seed, 808])
        sample = rng.choice(L, size=16, replace=False)
        start = perf_counter()
        pk, sk = keygen_gf2(n, m, d, k, L, mode="matched_bethe_gf2", seed=seed, batch_host_sampling=True)
        key_s = perf_counter() - start
        noiseless = encrypt_gf2(PAYLOAD, pk, codec.nsym, 0.0, rng, codec=codec)
        assert decrypt_gf2(noiseless, sk, codec.nsym, codec=codec) == (PAYLOAD, 0)
        measured = exercise_pke_gf2(codec, pk, sk, projected_p, rng, 20)
        planted = _audit(pk, sk, sample)
        null_pk, null_sk = keygen_gf2(n, m, d, k, L, mode="null_control", seed=seed)
        null = _audit(null_pk, null_sk, sample)
        pairs = [f"{planted[name]:.3f}/{null[name]:.3f}" for name in
                 ("phi_auroc_folded", "c4_p01", "joint_sample_auroc_folded")]
        print(f"{seed:5} {measured['passes']:4}/20 {measured['ber']:8.5f} "
              f"{pairs[0]:>15} {pairs[1]:>17} {pairs[2]:>15} {key_s:8.2f}", flush=True)
        log_experiment({"run_id": run_id, "regime": "High-noise PKE five-seed smoke", "seed": seed,
                        "codec": codec.name, "n": n, "m": m, "d": d, "k": k, "L": L,
                        "keygen_seconds": key_s, "sample_columns": sample.tolist(), "batch_host_sampling": True,
                        "blue": measured, "planted": planted, "null_control": null})

    n, m, k = 16384, 65536, 24
    start = perf_counter()
    pk, sk = keygen_gf2(n, m, d, k, L, mode="matched_bethe_gf2", seed=808, batch_host_sampling=True)
    key_s = perf_counter() - start
    measured = exercise_pke_gf2(codec, pk, sk, projected_p, np.random.default_rng(1809), 5)
    packed = packed_sizes(n, m, d, L, compressed=True)
    print(f"\nScaled timing | n={n}, m={m}, k={k}, L={L} | "
          f"PK={packed['pk_bytes']} B, CT={packed['ct_bytes']} B")
    print(f"Keygen {key_s:.3f} s | max encrypt {measured['encrypt_max_seconds']:.3f} s | "
          f"max decrypt {measured['decrypt_max_seconds']:.3f} s | "
          f"decode {measured['passes']}/{measured['trials']}", flush=True)
    log_experiment({"run_id": run_id, "regime": "High-noise PKE scaled timing", "codec": codec.name,
                    "n": n, "m": m, "d": d, "k": k, "L": L, "packed": packed,
                    "keygen_seconds": key_s, "batch_host_sampling": True, **measured})


def main() -> None:
    run_id = create_run_id()
    _calibration(run_id)
    exact = _exact_codecs(run_id)
    polar = _polar_sweep(run_id)
    _gallager(run_id)
    codec, sized = _frontier(run_id, exact, polar)
    _live(run_id, codec, sized)
    print(f"\nTelemetry logged to {default_log_path()} (run_id={run_id})")


if __name__ == "__main__":
    main()
