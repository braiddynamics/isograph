"""50-key structural and statistical audit of both frozen Rust presets."""

import argparse
import math
import os
import subprocess
import tempfile
import time
from collections import deque
from pathlib import Path

import numpy as np
from scipy import stats
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import LinearOperator, svds

from experiments.common import (
    REPO_ROOT,
    RESULTS_DIR,
    ensure_isograph_importable,
    write_result,
)

ensure_isograph_importable(stub_reedsolo=True)

from isograph.codecs.rm_rs import RMRSCodec
from isograph.diagnostics.cycles import nb_1hop_cycle_attack
from isograph.diagnostics.metrics import compute_auroc
from isograph.graphs import labeled_host
from isograph.pke import compile_sender_cache
from isograph.sizing.dumer import _log2_sum, _log_comb, dumer_isd_bitops
from isograph.sizing.packing import projected_ber
from isograph.sizing.peeling import _core_fractions, kikuchi_nc_work, peeling_isd_bitops
from isograph.wire import _lex_ranks, deserialize_public_key

ROOT = REPO_ROOT
Z95 = 1.959963984540054
HOST_SAMPLE = 128
NULL_CONTROLS = 10
DEEP_KEYS = 10
IDENTITY_KEYS = 5
ANCHORS = 200
PRESETS = (
    {
        "name": "ephemeral",
        "n": 40_728,
        "m": 162_912,
        "k": 100,
        "L": 1_280,
        "pk_bytes": 611_808,
        "eta": 282 / 162_912,
        "w_ct": 282,
        "rs_n_out": 40,
    },
    {
        "name": "static",
        "n": 45_178,
        "m": 180_712,
        "k": 100,
        "L": 1_536,
        "pk_bytes": 687_728,
        "eta": 327 / 180_712,
        "w_ct": 327,
        "rs_n_out": 48,
    },
)


def main() -> None:
    parser = argparse.ArgumentParser(description="50-key structural and statistical audit")
    parser.add_argument(
        "--out",
        type=str,
        default=str(RESULTS_DIR / "structural_audit.json"),
    )
    parser.add_argument("--require-clean", action="store_true")
    args = parser.parse_args()

    started = time.perf_counter()
    print("Multi-preset 50-key structural audit", flush=True)
    print("seeds 101 through 150 inclusive, 128 hosts/key, alpha=0.50, one puncture/key", flush=True)
    summaries = [audit_preset(preset) for preset in PRESETS]
    print_summary(summaries)
    elapsed = round(time.perf_counter() - started, 1)
    print(f"\nwall_clock_s={elapsed:.1f}", flush=True)
    out_path = write_result(
        "structural_audit",
        {"presets": summaries, "wall_clock_s": elapsed},
        seeds=list(range(101, 151)),
        out_path=Path(args.out),
        require_clean=args.require_clean,
    )
    print(f"JSON report written to {out_path}", flush=True)


def audit_preset(preset: dict) -> dict:
    name = preset["name"]
    print(f"\n======== {name} ========", flush=True)
    t0 = time.perf_counter()
    keys = load_keys(preset)
    print(f"loaded 50 keys in {time.perf_counter() - t0:.1f}s", flush=True)
    codec = RMRSCodec(preset["rs_n_out"], erasure_radius=7)
    generator = codec.generator_matrix()
    dfr = codec.failure_probability(projected_ber(preset["k"], preset["eta"]))
    sigma = math.sqrt(22**8 / 16)
    mu_pair = 2**8 * 11**7 / (3 * preset["m"])
    structural = []
    girths = []
    parallel_frac = []
    c6s, c7s, c8s = [], [], []
    z_scores, snrs = [], []
    weight_aurocs = []
    rank_pvalues = []
    gap_pvalues = []
    duplicate_adjacent = []
    overlap_aurocs = []
    svd_top, svd_bottom = [], []
    nb = {6: [], 8: [], 10: []}
    cores_n, cores_m, survived = [], [], []
    identity_ok = 0

    t0 = time.perf_counter()
    null_gaps = []
    for index in range(NULL_CONTROLS):
        rows = null_biregular(preset["n"], preset["m"], np.random.default_rng(20_000 + index))
        null_gaps.append(np.diff(_lex_ranks(preset["n"], rows).astype(np.int64)))
    pooled_gaps = np.concatenate(null_gaps)
    print(f"null controls in {time.perf_counter() - t0:.1f}s", flush=True)

    t0 = time.perf_counter()
    for ordinal, key in enumerate(keys):
        pk, rows, mask = key["pk"], key["v_rows"], key["mask"]
        structural.append(structural_ok(pk, rows, preset))
        sample = host_sample(pk["H_cols"], rows, preset["k"], key["seed"])
        girths.append(sample["girth"])
        parallel_frac.append(sample["parallel_frac"])
        c6s.append(sample["c6"])
        c7s.append(sample["c7"])
        c8s.append(sample["c8"])
        excess = float(sample["c8"].mean()) * preset["L"]
        edges = (3 * preset["k"] // 2) * preset["L"]
        z_scores.append(excess / sigma)
        snrs.append((8 * excess / edges) / mu_pair)
        ranks = _lex_ranks(preset["n"], pk["H_cols"]).astype(np.int64)
        gaps = np.diff(ranks)
        duplicate_adjacent.append(int(np.count_nonzero(gaps == 0)))
        planted = mask.astype(bool)
        rank_pvalues.append(float(stats.ks_2samp(ranks[planted], ranks[~planted]).pvalue))
        gap_pvalues.append(float(stats.ks_2samp(gaps, pooled_gaps).pvalue))
        cache = compile_sender_cache(pk)
        weights = cache.sum(axis=1).astype(np.float64)
        weight_aurocs.append(compute_auroc(weights, mask))
        if ordinal < IDENTITY_KEYS:
            projected = np.bitwise_xor.reduce(cache[rows], axis=1)
            if np.array_equal(projected, generator):
                identity_ok += 1
        if ordinal < DEEP_KEYS:
            overlap_aurocs.append(adjacent_overlap(pk["H_cols"], cache, rows, preset["n"]))
            top, bottom = singular_localization(pk["H_cols"], cache, mask, preset["n"])
            svd_top.append(top)
            svd_bottom.append(bottom)
            graph = biadjacency(pk["H_cols"])
            cycles = nb_1hop_cycle_attack(
                graph, rows, sample_anchors=ANCHORS, rng=np.random.default_rng(key["seed"])
            )
            for length in (6, 8, 10):
                nb[length].append(cycles[f"auroc_nb{length}"])
        kept_count = round(0.50 * preset["n"])
        kept = np.zeros(preset["n"], dtype=bool)
        kept[np.random.default_rng(key["seed"]).choice(preset["n"], size=kept_count, replace=False)] = True
        n_core, m_core = two_core(pk["H_cols"], kept)
        cores_n.append(n_core)
        cores_m.append(m_core)
        columns = block_columns(pk["H_cols"], rows)
        survived.append(float(np.all(kept[columns], axis=1).mean()))
        if ordinal + 1 in (10, 50):
            print(f"  processed {ordinal + 1}/50 in {time.perf_counter() - t0:.1f}s", flush=True)

    row_fraction, col_fraction = _core_fractions(12.0, 0.50)
    analytical = peeling_isd_bitops(
        preset["n"], preset["m"], 3, preset["k"], preset["L"], extra_eqs=128
    )
    empirical_work = core_work(
        preset, int(round(float(np.mean(cores_m)))), int(round(float(np.mean(cores_n)))), 0.50
    )
    any_survived = int(np.count_nonzero(np.asarray(survived) > 0))
    result = {
        "preset": preset,
        "dfr": dfr,
        "sigma": sigma,
        "mu_pair": mu_pair,
        "structural_pass": int(np.sum(structural)),
        "identity_ok": identity_ok,
        "duplicate_adjacent": int(np.sum(duplicate_adjacent)),
        "girth": moments(np.concatenate(girths)),
        "parallel_frac": moments(parallel_frac),
        "c6": moments(np.concatenate(c6s)),
        "c7": moments(np.concatenate(c7s)),
        "c8": moments(np.concatenate(c8s)),
        "z": moments(z_scores),
        "snr": moments(snrs),
        "weight_auroc": moments(weight_aurocs),
        "rank_p_median": float(np.median(rank_pvalues)),
        "rank_p_lt_01": int(np.count_nonzero(np.asarray(rank_pvalues) < 0.01)),
        "gap_p": moments(gap_pvalues),
        "overlap": moments(overlap_aurocs),
        "svd_top": moments(svd_top),
        "svd_bottom": moments(svd_bottom),
        "nb6": moments(nb[6]),
        "nb8": moments(nb[8]),
        "nb10": moments(nb[10]),
        "core_n": moments(cores_n),
        "core_m": moments(cores_m),
        "model_n": preset["n"] * col_fraction,
        "model_m": preset["m"] * row_fraction,
        "survived_keys": any_survived,
        "mean_block_survival": float(np.mean(survived)),
        "empirical_work": empirical_work,
        "analytical": analytical,
        "key_isd": dumer_isd_bitops(
            preset["m"], preset["m"] - preset["n"] - 128, preset["k"], preset["L"], gauss_model="amortized"
        )["log2_bitops"],
        "ct_isd": dumer_isd_bitops(
            preset["m"], preset["n"] + 128, round(preset["eta"] * preset["m"]), gauss_model="amortized"
        )["log2_bitops"],
        "kikuchi": kikuchi_nc_work(preset["n"], 12, preset["k"]),
    }
    print_preset(result)
    return result


def load_keys(preset: dict) -> list[dict]:
    env = os.environ.copy()
    cargo_bin = Path.home() / ".cargo" / "bin"
    env["PATH"] = str(cargo_bin) + os.pathsep + env.get("PATH", "")
    keys = []
    with tempfile.TemporaryDirectory(prefix=f"isograph-phase4-{preset['name']}-") as tmp:
        proc = subprocess.run(
            [
                "cargo", "run", "--release", "--manifest-path", "rust/Cargo.toml",
                "--features", "hazmat", "--example", "interop", "--", "dump-batch", preset["name"], "101", "50", tmp,
            ],
            cwd=ROOT, env=env, capture_output=True, text=True, check=False,
        )
        if proc.returncode != 0:
            raise SystemExit(proc.stderr or proc.stdout)
        out = Path(tmp)
        for seed in range(101, 151):
            pk_bytes = (out / f"pk_{seed}.bin").read_bytes()
            if len(pk_bytes) != preset["pk_bytes"]:
                raise SystemExit(f"{preset['name']} seed {seed} pk length {len(pk_bytes)}")
            pk = deserialize_public_key(pk_bytes)
            raw = np.frombuffer((out / f"sk_{seed}.bin").read_bytes(), dtype="<u4")
            rows = raw.reshape(preset["L"], preset["k"])
            mask = np.zeros(preset["m"], dtype=np.uint8)
            mask[rows.ravel()] = 1
            keys.append({"seed": seed, "pk": pk, "v_rows": rows, "mask": mask})
    return keys


def structural_ok(pk: dict, rows: np.ndarray, preset: dict) -> bool:
    h_cols = pk["H_cols"]
    if pk["n"] != preset["n"] or pk["m"] != preset["m"] or pk["L"] != preset["L"]:
        return False
    if h_cols.shape != (preset["m"], 3) or rows.shape != (preset["L"], preset["k"]):
        return False
    ascending = np.all(h_cols[:, 0] < h_cols[:, 1]) and np.all(h_cols[:, 1] < h_cols[:, 2])
    order = np.lexsort((h_cols[:, 2], h_cols[:, 1], h_cols[:, 0]))
    lexical = np.array_equal(order, np.arange(preset["m"]))
    duplicate = np.any(np.all(h_cols[1:] == h_cols[:-1], axis=1))
    degree = np.bincount(h_cols.ravel(), minlength=preset["n"])
    regular = degree.size == preset["n"] and np.all(degree == 12)
    flat = np.sort(h_cols[rows].reshape(preset["L"], -1), axis=1)
    planted = np.all(flat[:, 0::2] == flat[:, 1::2])
    return bool(ascending and lexical and not duplicate and regular and planted)


def host_sample(h_cols: np.ndarray, rows: np.ndarray, k: int, seed: int) -> dict:
    chosen = np.random.default_rng(seed).choice(rows.shape[0], size=HOST_SAMPLE, replace=False)
    girth = np.empty(HOST_SAMPLE, dtype=np.int32)
    c6 = np.empty(HOST_SAMPLE, dtype=np.int32)
    c7 = np.empty(HOST_SAMPLE, dtype=np.int32)
    c8 = np.empty(HOST_SAMPLE, dtype=np.int32)
    parallel = 0
    for index, block in enumerate(chosen):
        counts = host_cycles(labeled_host(h_cols[rows[block]]), k)
        c6[index] = counts[6]
        c7[index] = counts[7]
        c8[index] = counts[8]
        parallel += int(counts[2] > 0)
        girth[index] = next((length for length in range(2, 9) if counts[length]), 9)
    return {
        "girth": girth,
        "c6": c6,
        "c7": c7,
        "c8": c8,
        "parallel_frac": parallel / HOST_SAMPLE,
    }


def host_cycles(edges, k: int, maximum: int = 8) -> dict[int, int]:
    """Simple-cycle counts matching the Phase 1 depth-first enumeration."""
    neighbors = [[] for _ in range(k)]
    seen = [set() for _ in range(k)]
    parallel = 0
    for u, v in edges:
        if v in seen[u]:
            parallel += 1
        else:
            seen[u].add(v)
            seen[v].add(u)
            neighbors[u].append(v)
            neighbors[v].append(u)
    counts = [0] * (maximum + 1)
    counts[2] = parallel
    path = [0] * maximum
    used = bytearray(k)
    for start in range(k):
        path[0] = start
        used[start] = 1
        stack = [(1, 0)]
        while stack:
            depth, cursor = stack.pop()
            adjacent = neighbors[path[depth - 1]]
            if cursor < len(adjacent):
                stack.append((depth, cursor + 1))
                end = adjacent[cursor]
                if end == start and depth >= 3 and path[1] < path[depth - 1]:
                    counts[depth] += 1
                elif end > start and not used[end] and depth < maximum:
                    path[depth] = end
                    used[end] = 1
                    stack.append((depth + 1, 0))
            elif depth > 1:
                used[path[depth - 1]] = 0
        used[start] = 0
    return {length: counts[length] for length in range(2, maximum + 1)}


def block_columns(h_cols: np.ndarray, rows: np.ndarray) -> np.ndarray:
    flat = np.sort(h_cols[rows].reshape(rows.shape[0], -1), axis=1)
    paired = flat[:, 0::2]
    if np.any(paired != flat[:, 1::2]):
        raise SystemExit("planted column multiplicities are not all two")
    return paired


def two_core(h_cols: np.ndarray, kept: np.ndarray) -> tuple[int, int]:
    inside = np.all(kept[h_cols], axis=1)
    edges = h_cols[inside]
    degree = np.bincount(edges.ravel(), minlength=kept.size).astype(np.int32)
    incident = [[] for _ in range(kept.size)]
    for index, row in enumerate(edges):
        for col in row:
            incident[int(col)].append(index)
    removed = np.zeros(edges.shape[0], dtype=bool)
    queue = deque(int(col) for col in np.flatnonzero((degree <= 1) & kept))
    while queue:
        col = queue.popleft()
        if degree[col] > 1:
            continue
        for index in incident[col]:
            if removed[index]:
                continue
            removed[index] = True
            for other in edges[index]:
                other = int(other)
                if other == col:
                    continue
                degree[other] -= 1
                if degree[other] == 1:
                    queue.append(other)
        degree[col] = 0
    return int(np.count_nonzero(degree >= 2)), int(edges.shape[0] - removed.sum())


def core_work(preset: dict, core_m: int, core_n: int, alpha: float) -> float:
    touched = 3 * preset["k"] // 2
    extra = 128
    kept = round(alpha * preset["n"])
    hit = min(0.0, math.log2(preset["L"]) + _log_comb(kept, touched) - _log_comb(preset["n"], touched))
    algebra = math.log2(max(core_m, 1) * max(min(core_m, core_n + extra), 1))
    dim = core_m - core_n - extra
    if dim <= 0 or core_m <= preset["k"]:
        inner = algebra
    else:
        inner = dumer_isd_bitops(core_m, dim, preset["k"], gauss_model="amortized")["log2_bitops"]
        if dim <= 64:
            inner = min(inner, algebra)
    return _log2_sum(math.log2(3 * preset["m"]), inner) - hit


def adjacent_overlap(h_cols: np.ndarray, cache: np.ndarray, rows: np.ndarray, n: int) -> float:
    grouped = incidence_groups(h_cols, n)
    block = np.full(h_cols.shape[0], -1, dtype=np.int32)
    for index, planted in enumerate(rows):
        block[planted] = index
    same_scores = []
    cross_scores = []
    for start in range(0, grouped.shape[0], 1024):
        idx = grouped[start:start + 1024]
        gram = np.einsum("crd,csd->crs", cache[idx].astype(np.float64), cache[idx].astype(np.float64))
        bids = block[idx]
        same = (bids[:, :, None] == bids[:, None, :]) & (bids[:, :, None] >= 0)
        upper = np.triu_indices(idx.shape[1], k=1)
        values = gram[:, upper[0], upper[1]].ravel()
        labels = same[:, upper[0], upper[1]].ravel()
        same_scores.append(values[labels])
        cross_scores.append(values[~labels])
    same_scores = np.concatenate(same_scores)
    cross_scores = np.concatenate(cross_scores)
    scores = np.concatenate((same_scores, cross_scores))
    labels = np.concatenate((
        np.ones(same_scores.size, dtype=np.uint8),
        np.zeros(cross_scores.size, dtype=np.uint8),
    ))
    return compute_auroc(scores, labels)


def incidence_groups(h_cols: np.ndarray, n: int) -> np.ndarray:
    columns = h_cols.ravel()
    row_ids = np.repeat(np.arange(h_cols.shape[0], dtype=np.int32), h_cols.shape[1])
    order = np.argsort(columns, kind="stable")
    grouped = row_ids[order]
    if grouped.size != n * 12 or np.any(np.bincount(columns) != 12):
        raise SystemExit("expected an exactly 12-regular public graph")
    return grouped.reshape(n, 12)


def singular_localization(h_cols: np.ndarray, cache: np.ndarray, mask: np.ndarray, n: int):
    m = h_cols.shape[0]
    row_idx = np.repeat(np.arange(m, dtype=np.int32), 3)
    graph = csr_matrix((np.ones(m * 3, dtype=np.float64), (row_idx, h_cols.ravel())), shape=(m, n))
    weight = np.maximum(cache.sum(axis=1), 1).astype(np.float64)
    scale_h = 1.0 / math.sqrt(3.0)
    scale_t = 1.0 / np.sqrt(weight)
    factor = cache.astype(np.float64)

    def matvec(vector):
        vector = np.asarray(vector).ravel()
        return scale_h * graph.dot(vector[:n]) + scale_t * factor.dot(vector[n:])

    def rmatvec(vector):
        vector = np.asarray(vector).ravel()
        return np.concatenate((scale_h * graph.T.dot(vector), factor.T.dot(scale_t * vector)))

    operator = LinearOperator((m, n + factor.shape[1]), matvec=matvec, rmatvec=rmatvec, dtype=np.float64)
    start = np.random.default_rng(0).standard_normal(min(operator.shape))
    scores = []
    for which in ("LM", "SM"):
        try:
            vectors, _, _ = svds(operator, k=1, which=which, v0=start, tol=1e-3, maxiter=300)
            scores.append(compute_auroc(vectors[:, 0] ** 2, mask))
        except Exception as exc:
            print(f"  singular {which} failed: {type(exc).__name__}", flush=True)
            scores.append(float("nan"))
    return scores[0], scores[1]


def biadjacency(h_cols: np.ndarray) -> csr_matrix:
    m, n = h_cols.shape[0], int(h_cols.max()) + 1
    row_idx = np.repeat(np.arange(m, dtype=np.int32), 3)
    return csr_matrix((np.ones(m * 3, dtype=np.uint8), (row_idx, h_cols.ravel())), shape=(m, n))


def null_biregular(n: int, m: int, rng: np.random.Generator) -> np.ndarray:
    degree = 3 * m // n
    stubs = np.repeat(np.arange(n, dtype=np.int32), degree)
    rng.shuffle(stubs)
    rows = stubs.reshape(m, 3).copy()
    for _ in range(20):
        bad = (rows[:, 0] == rows[:, 1]) | (rows[:, 0] == rows[:, 2]) | (rows[:, 1] == rows[:, 2])
        if not bad.any():
            break
        for row in np.flatnonzero(bad):
            for _attempt in range(500):
                other = int(rng.integers(0, m))
                slot = int(rng.integers(0, 3))
                duplicate = int(rows[row, 1] if rows[row, 1] == rows[row, 0] else rows[row, 2])
                replacement = int(rows[other, slot])
                if replacement in rows[row] or duplicate in rows[other]:
                    continue
                victim = 1 if rows[row, 1] == rows[row, 0] else 2
                rows[row, victim] = replacement
                rows[other, slot] = duplicate
                break
    rows.sort(axis=1)
    order = np.lexsort((rows[:, 2], rows[:, 1], rows[:, 0]))
    return rows[order]


def moments(values) -> dict:
    data = np.asarray(values, dtype=np.float64).ravel()
    mean = float(data.mean())
    std = float(data.std(ddof=1)) if data.size > 1 else 0.0
    half = Z95 * std / math.sqrt(data.size) if data.size > 1 else 0.0
    return {
        "n": int(data.size),
        "mean": mean,
        "std": std,
        "min": float(data.min()),
        "max": float(data.max()),
        "ci_low": mean - half,
        "ci_high": mean + half,
    }


def fmt_moments(row: dict, digits: int = 4) -> str:
    return (
        f"{row['mean']:.{digits}f} ± {row['std']:.{digits}f} "
        f"[{row['min']:.{digits}f}, {row['max']:.{digits}f}] "
        f"CI95 [{row['ci_low']:.{digits}f}, {row['ci_high']:.{digits}f}] n={row['n']}"
    )


def print_preset(result: dict) -> None:
    preset = result["preset"]
    kikuchi = result["kikuchi"]
    analytical = result["analytical"]
    print(f"\n-- {preset['name']} detail --", flush=True)
    print(
        f"wire {preset['pk_bytes']} B structural {result['structural_pass']}/50 "
        f"duplicate_adjacent={result['duplicate_adjacent']} "
        f"V@T==G {result['identity_ok']}/{IDENTITY_KEYS} dfr={result['dfr']:.6e}",
        flush=True,
    )
    print(f"host girth {fmt_moments(result['girth'], 3)}", flush=True)
    print(f"parallel-edge block fraction {fmt_moments(result['parallel_frac'], 4)}", flush=True)
    print(f"c6/host {fmt_moments(result['c6'], 3)}", flush=True)
    print(f"c7/host {fmt_moments(result['c7'], 3)}", flush=True)
    print(f"c8/host {fmt_moments(result['c8'], 3)}", flush=True)
    print(f"implied excess16 z {fmt_moments(result['z'], 4)}", flush=True)
    print(f"per-edge 16-cycle SNR {fmt_moments(result['snr'], 6)}", flush=True)
    print(f"T weight AUROC {fmt_moments(result['weight_auroc'], 4)}", flush=True)
    print(
        f"rank KS median p={result['rank_p_median']:.6e} "
        f"p<0.01 {result['rank_p_lt_01']}/50",
        flush=True,
    )
    print(f"rank-gap KS p vs 10 nulls {fmt_moments(result['gap_p'], 6)}", flush=True)
    print(f"adjacent T overlap AUROC (10 keys) {fmt_moments(result['overlap'], 4)}", flush=True)
    print(f"SVD top AUROC (10 keys) {fmt_moments(result['svd_top'], 4)}", flush=True)
    print(f"SVD bottom AUROC (10 keys) {fmt_moments(result['svd_bottom'], 4)}", flush=True)
    print(f"NB6 AUROC (10 keys, 200 anchors) {fmt_moments(result['nb6'], 4)}", flush=True)
    print(f"NB8 AUROC (10 keys, 200 anchors) {fmt_moments(result['nb8'], 4)}", flush=True)
    print(f"NB10 AUROC (10 keys, 200 anchors) {fmt_moments(result['nb10'], 4)}", flush=True)
    print(
        f"core n {fmt_moments(result['core_n'], 1)} model={result['model_n']:.1f}",
        flush=True,
    )
    print(
        f"core m {fmt_moments(result['core_m'], 1)} model={result['model_m']:.1f}",
        flush=True,
    )
    print(
        f"block survival keys {result['survived_keys']}/50 "
        f"mean_fraction={result['mean_block_survival']:.6e} "
        f"empirical_work={result['empirical_work']:.4f} "
        f"analytical_work={analytical['log2_bitops']:.4f} at q={analytical['q']:.2f}",
        flush=True,
    )
    print(
        f"models key_isd={result['key_isd']:.4f} ct_isd={result['ct_isd']:.4f} "
        f"kikuchi_ell={kikuchi['ell_star']} kikuchi_states={kikuchi['log2_states']:.4f}",
        flush=True,
    )


def print_summary(summaries: list[dict]) -> None:
    print("\n======== summary ========", flush=True)
    header = (
        "| Quantity | Ephemeral | Static |\n| :--- | ---: | ---: |"
    )
    print(header, flush=True)

    def cell(row: dict, digits: int) -> str:
        return f"{row['mean']:.{digits}f} [{row['min']:.{digits}f}, {row['max']:.{digits}f}]"

    left, right = summaries
    rows = [
        ("Structural pass", f"{left['structural_pass']}/50", f"{right['structural_pass']}/50"),
        ("V @ T = G (first 5)", f"{left['identity_ok']}/5", f"{right['identity_ok']}/5"),
        ("Duplicate adjacent triples", str(left["duplicate_adjacent"]), str(right["duplicate_adjacent"])),
        ("Host girth mean [min, max]", cell(left["girth"], 3), cell(right["girth"], 3)),
        ("Parallel-edge fraction", cell(left["parallel_frac"], 4), cell(right["parallel_frac"], 4)),
        ("c8 per host", cell(left["c8"], 3), cell(right["c8"], 3)),
        ("Excess-16 z", cell(left["z"], 3), cell(right["z"], 3)),
        ("Per-edge 16-cycle SNR", cell(left["snr"], 6), cell(right["snr"], 6)),
        ("T-weight AUROC", cell(left["weight_auroc"], 4), cell(right["weight_auroc"], 4)),
        ("Rank KS median p", f"{left['rank_p_median']:.3e}", f"{right['rank_p_median']:.3e}"),
        ("Rank KS p<0.01", f"{left['rank_p_lt_01']}/50", f"{right['rank_p_lt_01']}/50"),
        ("Gap KS p", cell(left["gap_p"], 4), cell(right["gap_p"], 4)),
        ("Overlap AUROC (10)", cell(left["overlap"], 4), cell(right["overlap"], 4)),
        ("SVD top AUROC (10)", cell(left["svd_top"], 4), cell(right["svd_top"], 4)),
        ("SVD bottom AUROC (10)", cell(left["svd_bottom"], 4), cell(right["svd_bottom"], 4)),
        ("NB6 AUROC (10)", cell(left["nb6"], 4), cell(right["nb6"], 4)),
        ("NB8 AUROC (10)", cell(left["nb8"], 4), cell(right["nb8"], 4)),
        ("NB10 AUROC (10)", cell(left["nb10"], 4), cell(right["nb10"], 4)),
        ("Core n mean", f"{left['core_n']['mean']:.1f}", f"{right['core_n']['mean']:.1f}"),
        ("Core m mean", f"{left['core_m']['mean']:.1f}", f"{right['core_m']['mean']:.1f}"),
        ("Model core (n, m)", f"({left['model_n']:.1f}, {left['model_m']:.1f})", f"({right['model_n']:.1f}, {right['model_m']:.1f})"),
        ("Blocks surviving", f"{left['survived_keys']}/50", f"{right['survived_keys']}/50"),
        ("Empirical peel+ISD", f"{left['empirical_work']:.2f}", f"{right['empirical_work']:.2f}"),
        ("Analytical peel+ISD", f"{left['analytical']['log2_bitops']:.2f}", f"{right['analytical']['log2_bitops']:.2f}"),
        ("Key-recovery ISD", f"{left['key_isd']:.2f}", f"{right['key_isd']:.2f}"),
        ("Ciphertext ISD", f"{left['ct_isd']:.2f}", f"{right['ct_isd']:.2f}"),
        ("Kikuchi states (legacy ell*)", f"{left['kikuchi']['log2_states']:.2f}", f"{right['kikuchi']['log2_states']:.2f}"),
        ("Modeled DFR", f"{left['dfr']:.3e}", f"{right['dfr']:.3e}"),
    ]
    for label, ephemeral, static in rows:
        print(f"| {label} | {ephemeral} | {static} |", flush=True)


if __name__ == "__main__":
    main()
