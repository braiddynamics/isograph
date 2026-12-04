"""Measure which planted graph diagnostics persist as block size and density change."""

from collections import Counter
from dataclasses import dataclass

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import LinearOperator, svds

from isograph.codecs.golay import GolayRSCodec
from isograph.codecs.rm_rs import RMRSCodec, ber_at_dfr
from isograph.archive.complexes import spectral_degeneracy_audit
from isograph.graphs import build_biadjacency
from isograph.pke import keygen_gf2
from isograph.sizing.frontier import _linear_candidate
from isograph.diagnostics.kikuchi import cycle8_approx_attack
from isograph.diagnostics.metrics import compute_auroc
from isograph.diagnostics.motifs import _exact_simple_6cycles_per_row
from isograph.diagnostics.spectral import hashimoto_attack
from isograph.diagnostics.telemetry import create_run_id, default_log_path, log_experiment

N, M, D = 4320, 17280, 3
KEY_SEEDS = (101, 202, 303)
PAIR_NAMES = ("cos_phi", "m2_paths", "m3_paths")


def _centered_embedding(A: csr_matrix, k_emb: int) -> np.ndarray:
    m, n = A.shape
    col_mean = np.asarray(A.mean(axis=0)).ravel()

    def matvec(v: np.ndarray) -> np.ndarray:
        v = v.ravel()
        return A @ v - col_mean @ v

    def rmatvec(u: np.ndarray) -> np.ndarray:
        u = u.ravel()
        return A.T @ u - col_mean * u.sum()

    op = LinearOperator((m, n), matvec=matvec, rmatvec=rmatvec, dtype=float)
    start = np.random.default_rng(9).standard_normal(min(m, n))
    vectors, _, _ = svds(op, k=min(k_emb, min(m, n) - 1), v0=start, tol=1e-7)
    return vectors


def _row_overlap(A: csr_matrix) -> csr_matrix:
    overlap = (A @ A.T).tocsr()
    overlap.setdiag(0)
    overlap.eliminate_zeros()
    overlap.sort_indices()
    return overlap


def same_block_1hop_attack(
    A: csr_matrix, V_rows: np.ndarray, k_emb: int = 16, sample_rows: int = 400,
    rng: np.random.Generator | None = None, *, embedding: np.ndarray | None = None,
    overlap: csr_matrix | None = None,
) -> dict:
    """Score public-graph neighbors with secret block labels for evaluation."""
    rng = np.random.default_rng(9) if rng is None else rng
    U = _centered_embedding(A, k_emb) if embedding is None else embedding
    overlap = _row_overlap(A) if overlap is None else overlap
    norms = np.linalg.norm(U, axis=1, keepdims=True)
    unit = np.divide(U, norms, out=np.zeros_like(U), where=norms > 0)
    flattened = V_rows.ravel()
    block = np.full(A.shape[0], -1, dtype=int)
    block[flattened] = np.repeat(np.arange(V_rows.shape[0]), V_rows.shape[1])
    anchors = rng.choice(flattened, size=min(sample_rows, len(flattened)), replace=False)

    truth, cosine, paths2, paths3 = [], [], [], []
    for u in anchors:
        neighbors = overlap.indices[overlap.indptr[u]:overlap.indptr[u + 1]]
        if not neighbors.size:
            continue
        m2 = overlap[u] @ overlap
        truth.append(block[neighbors] == block[u])
        cosine.append(unit[neighbors] @ unit[u])
        paths2.append(m2[:, neighbors].toarray().ravel())
        paths3.append((overlap[neighbors] @ m2.T).toarray().ravel())
    labels = np.concatenate(truth) if truth else np.empty(0, dtype=bool)
    positive = int(labels.sum())
    scores = {name: compute_auroc(np.concatenate(values), labels) if 0 < positive < labels.size else None
              for name, values in zip(PAIR_NAMES, (cosine, paths2, paths3))}
    return {**scores, "positive_pairs": positive, "pairs": int(labels.size), "anchors": int(anchors.size)}


@dataclass
class Geometry:
    A: csr_matrix
    overlap: csr_matrix
    embedding: np.ndarray
    c4: np.ndarray
    c6: np.ndarray
    diag_m4: np.ndarray


def _geometry(H_cols: np.ndarray) -> Geometry:
    A = build_biadjacency(H_cols, N)
    overlap = _row_overlap(A)
    excess = overlap.copy()
    excess.data -= 1
    excess.eliminate_zeros()
    c4 = np.asarray(overlap.multiply(excess).sum(axis=1)).ravel() / 2
    diag_m3 = np.empty(M)
    diag_m4 = np.empty(M)
    # Both diagonals only need a strip of M² at a time.
    for lo in range(0, M, 256):
        rows = slice(lo, min(M, lo + 256))
        strip = overlap[rows]
        m2 = strip @ overlap
        diag_m3[rows] = np.asarray(strip.multiply(m2).sum(axis=1)).ravel()
        diag_m4[rows] = np.asarray(m2.multiply(m2).sum(axis=1)).ravel()
    c6 = _exact_simple_6cycles_per_row(A, overlap, excess, diag_m3=diag_m3)
    return Geometry(A, overlap, _centered_embedding(A, 16), c4, c6, diag_m4)


def _host_statistics(overlap: csr_matrix, blocks: np.ndarray) -> dict:
    c4_hist = Counter()
    triangles = doubles = girth_five = simple_triangle_free = 0
    for rows in blocks:
        weighted = overlap[rows][:, rows]
        repeated = int(np.count_nonzero(weighted.data > 1)) // 2
        host = (weighted.toarray() > 0).astype(np.int32)
        squared = host @ host
        tri = int(np.sum(squared * host)) // 6
        np.fill_diagonal(squared, 0)
        c4 = int(np.sum(squared * (squared - 1))) // 8
        c4_hist[c4] += 1
        triangles += tri
        doubles += repeated
        girth_five += tri == 0 and c4 == 0
        simple_triangle_free += tri == 0 and repeated == 0
    return {"host_c4_by_block": dict(sorted(c4_hist.items())), "host_triangles": triangles,
            "host_double_pairs": doubles, "host_simple_triangle_free_blocks": simple_triangle_free,
            "host_no_simple_c3_c4_blocks": girth_five,
            "host_c4_per_row": 4 * sum(c4 * count for c4, count in c4_hist.items()) / blocks.size}


def _audit(geometry: Geometry, blocks: np.ndarray, seed: int, *, high_density: bool, planted: bool) -> dict:
    A, overlap, U = geometry.A, geometry.overlap, geometry.embedding
    labels = np.zeros(M, dtype=bool)
    labels[blocks.ravel()] = True
    first = np.zeros_like(labels)
    first[blocks[0]] = True
    scores = {
        "phi": compute_auroc(np.sum(U**2, axis=1), labels),
        "c4_planted": float(geometry.c4[labels].mean()), "c4_bg": float(geometry.c4[~labels].mean()),
        "c6_planted": float(geometry.c6[labels].mean()), "c6_bg": float(geometry.c6[~labels].mean()),
        **cycle8_approx_attack(A, labels, geometry.c4, geometry.c6, diag_m4=geometry.diag_m4),
        "pair": same_block_1hop_attack(A, blocks, rng=np.random.default_rng([seed, 909]), embedding=U, overlap=overlap),
    }
    if planted:
        scores.update(_host_statistics(overlap, blocks))
    if high_density:
        hashi = hashimoto_attack(A, labels, first, d=D, c_avg=12, k_eigs=16, biregular_svd=True)
        scores.update(hashi=hashi["auroc_nb_all"], degeneracy=spectral_degeneracy_audit(A))
    return scores


def _row(label: str, k: int, scores: dict, count: int) -> None:
    pair = scores["pair"]
    fmt = lambda value: f"{value:.3f}" if value is not None else "-"
    overall = (f"{scores['phi']:.3f}", f"{scores['c4_planted']:.3f}/{scores['c4_bg']:.3f}",
               f"{scores['c6_planted']:.3f}/{scores['c6_bg']:.3f}", f"{scores['auroc_c8_resid']:.3f}")
    host = f"{scores['host_c4_per_row']:.3f}" if "host_c4_per_row" in scores else "-"
    girth = f"{scores['host_no_simple_c3_c4_blocks']}/{count}" if "host_no_simple_c3_c4_blocks" in scores else "-"
    high = f" {scores['hashi']:6.3f} {scores['degeneracy']['mean_gap_ratio']:6.3f}" if "hashi" in scores else ""
    print(f"{label:<12} {k:2} {overall[0]:>5} {overall[1]:>11} {overall[2]:>11} {overall[3]:>6}"
          + "".join(f" {fmt(pair[name]):>6}" for name in PAIR_NAMES)
          + f" {pair['positive_pairs']:>4} {host:>6} {girth:>7}" + high, flush=True)


def _run_spectral(run_id: str) -> None:
    headings = "Case          k   Phi      C4 p/b      C6 p/b   C8pr    cos     M2     M3   +1h hostC4 noC3/C4"
    print("Part A | n=4320 m=17280 d=3 | 1/3 planted | unfolded AUROC | 400 anchors")
    print("C8pr is the row-walk residual proxy. hostC4 counts simple host 4-cycles per row.")
    print(headings, flush=True)
    for seed in KEY_SEEDS:
        null_pk, null_sk = keygen_gf2(N, M, D, 64, 243, mode="null_control", seed=seed, compress_u=False)
        null_geo = _geometry(null_pk["H_cols"])
        null_rows = null_sk["V_rows"].ravel()
        if seed == KEY_SEEDS[0]:
            for k in (8, 12, 16, 24, 48, 64):
                L = 5760 // k
                control = _audit(null_geo, null_rows[:5760].reshape(L, k), seed, high_density=False, planted=False)
                _row("null", k, control, L)
                log_experiment({"run_id": run_id, "regime": "Spectral autopsy one-third", "kind": "null",
                                "seed": seed, "k": k, "L": L, "results": control})
                for girth in (3, 5) if k >= 24 else (3,):
                    pk, sk = keygen_gf2(N, M, D, k, L, mode="matched_bethe_gf2", min_host_girth=girth,
                                       seed=seed, compress_u=False, batch_host_sampling=True)
                    data = _audit(_geometry(pk["H_cols"]), sk["V_rows"], seed, high_density=False, planted=True)
                    _row(f"matched g{girth}", k, data, L)
                    log_experiment({"run_id": run_id, "regime": "Spectral autopsy one-third", "kind": "matched",
                                    "seed": seed, "k": k, "L": L, "min_host_girth": girth, "results": data})
                    if k == 8:
                        print(f"  k=8 host C4 histogram {data['host_c4_by_block']} | triangles={data['host_triangles']}"
                              f" | doubled pairs={data['host_double_pairs']}", flush=True)
            print("\nParts B/C | same-block 1-hop audit, 90% planted | k=64 L=243 | three seeds")
            print(headings + "  Hashi    Gap", flush=True)
        score = _audit(null_geo, null_sk["V_rows"], seed, high_density=True, planted=False)
        _row(f"{seed} null", 64, score, 243)
        log_experiment({"run_id": run_id, "regime": "Spectral autopsy 90 percent", "kind": "null",
                        "seed": seed, "k": 64, "L": 243, "results": score})
        for girth in (3, 5):
            pk, sk = keygen_gf2(N, M, D, 64, 243, mode="matched_bethe_gf2", min_host_girth=girth,
                               seed=seed, compress_u=False, batch_host_sampling=True)
            score = _audit(_geometry(pk["H_cols"]), sk["V_rows"], seed, high_density=True, planted=True)
            _row(f"{seed} match g{girth}", 64, score, 243)
            log_experiment({"run_id": run_id, "regime": "Spectral autopsy 90 percent", "kind": "matched",
                            "seed": seed, "k": 64, "L": 243, "min_host_girth": girth, "results": score})


def _print_frontier(run_id: str) -> None:
    print("\nRM-RS | exact BSC error/erasure counts and RS correction-radius tail")
    print(f"{'Codec':<26} {'L':>5} {'BER @ 2^-40':>13} {'BER @ 2^-64':>13}")
    codec_rows = []
    for n_out in (40, 48, 56):
        for radius in (None, 5, 6, 7):
            codec = RMRSCodec(n_out, radius)
            rates = {bits: ber_at_dfr(codec, bits) for bits in (40, 64)}
            codec_rows.append((codec, rates))
            print(f"{codec.name:<26} {codec.block_bits:5} {rates[40]:13.6f} {rates[64]:13.6f}")
            log_experiment({"run_id": run_id, "regime": "RM erasure exact failure", "codec": codec.name,
                            "L": codec.block_bits, "radius": radius, "ber_by_dfr_bits": rates})

    golay = [(codec, {bits: ber_at_dfr(codec, bits) for bits in (40, 64)})
             for codec in (GolayRSCodec(32), GolayRSCodec(48), GolayRSCodec(64))]
    families = [("Golay", golay),
                ("RM ML", [pair for pair in codec_rows if pair[0].erasure_radius is None]),
                ("RM erase", [pair for pair in codec_rows if pair[0].erasure_radius is not None])]
    print("\nParity-feasible frontier | 128 modeled log2 bit operations, per-ratio minimum PK")
    print(f"{'Family':<9} {'Target':<11} {'r':>2} {'c':>2} {'k':>3} {'L':>5} {'m':>7} {'BG/min':>12} {'PK KiB':>8} {'CT KiB':>7}  Codec")
    results = []
    for family, options in families + [("Polar", [])]:
        for bits in ((None,) if family == "Polar" else (40, 64)):
            for ratio in (3, 4, 6):
                if family == "Polar":
                    configs = [("Polar SCL-16", 1024, 0.153)]
                else:
                    configs = [(codec.name, codec.block_bits, rates[bits]) for codec, rates in options]
                sized = [_linear_candidate(codec, ber, length, ratio, 128, gauss_model="amortized")
                         for codec, length, ber in configs]
                best = min((row for row in sized if row is not None), key=lambda row: row["pk_bytes"])
                target = f"2^-{bits}" if bits else "FER margin"
                background = f"{best['background_rows']}/{best['minimum_background_rows']}"
                print(f"{family:<9} {target:<11} {ratio:2} {best['column_degree']:2} {best['k']:3} {best['L']:5}"
                      f" {best['m']:7} {background:>12} {best['pk_bytes']/1024:8.2f}"
                      f" {best['ct_bytes']/1024:7.2f}  {best['scheme']}")
                results.append({"family": family, "dfr_bits_target": bits, **best})
    log_experiment({"run_id": run_id, "regime": "Parity-feasible linear frontier", "rows": results,
                    "polar_empirical_source": "20261204T073226Z_0beede"})


if __name__ == "__main__":
    run_id = create_run_id()
    _run_spectral(run_id)
    _print_frontier(run_id)
    print(f"\nTelemetry logged to {default_log_path()} (run_id={run_id})")
