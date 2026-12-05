"""Phase-1 cryptanalytic gate audit for the hardened girth-8 preset."""

import math
import os
import subprocess
import tempfile
from collections import deque
from pathlib import Path

import numpy as np
from scipy import stats
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import LinearOperator, svds

from isograph.codecs.rm_rs import RMRSCodec, ber_at_dfr
from isograph.diagnostics.metrics import compute_auroc
from isograph.graphs import labeled_host, minimum_background_rows
from isograph.pke import HARDENED_NOISE_RATE, compile_sender_cache
from isograph.sizing.dumer import _log2_sum, _log_comb, dumer_isd_bitops
from isograph.sizing.frontier import _smallest_feasible
from isograph.sizing.packing import projected_ber
from isograph.sizing.peeling import _core_fractions, kikuchi_nc_work, peeling_isd_bitops
from isograph.wire import _lex_ranks, deserialize_public_key

ROOT = Path(__file__).resolve().parents[1]
N, M, D, C, K, L = 38_510, 154_040, 3, 12, 88, 1_280
ETA = HARDENED_NOISE_RATE
ALPHAS = (0.20, 0.30, 0.40, 0.50, 0.60, 0.70, 0.80)
LEVELS = (6, 7, 8, 9, 10, 11, 12)
SEEDS = (101, 102, 103)


def main() -> None:
    print("Phase 1 cryptanalytic gate audit", flush=True)
    print(f"preset n={N} m={M} d={D} c={C} k={K} L={L} eta={ETA}", flush=True)
    tightening = check_a()
    check_e(tightening)
    keys = load_rust_keys()
    check_b(keys)
    check_c(keys)
    check_d(keys)


def check_a() -> bool:
    print("\n== Check A: Kikuchi and HCE ==", flush=True)
    legacy = kikuchi_nc_work(N, C, K)
    rho = 1.0 - 2.0 * ETA
    delta = M / N
    ell_amb = N / (rho**2 * delta) ** 2
    ell_amb_int = max(1, min(N - 1, round(ell_amb)))
    print(
        f"legacy ell*={legacy['ell_star']} planted_branch={legacy['branching_planted']:.6f} "
        f"bulk_branch={legacy['branching_bulk']:.6f} log2_states={legacy['log2_states']:.4f}"
    )
    print(
        f"ambient normalized Kikuchi  ell_amb={ell_amb:.4f} (binom at {ell_amb_int})  "
        f"log2_binom={_log_comb(N, ell_amb_int):.4f}  rho={rho:.7f} Delta={delta:.4f}"
    )
    states_9 = math.log2(2 * math.comb(C, 2) * N) + _log_comb(N - 4, 7)
    print(f"legacy state formula at ell=9: {states_9:.4f} bits")

    p = 3 * K // 2
    print("level  d3_planted  d3_bulk  edge3  d4_planted  d4_bulk  edge4")
    cross_one = {"3xor": None, "4xor": None}
    cross_edge = {"3xor": None, "4xor": None}
    for ell in LEVELS:
        d3_p = kikuchi_degree(p, K, ell, arity=3)
        d3_b = kikuchi_degree(N, M, ell, arity=3)
        d4_p = kikuchi_degree(p, p, ell, arity=4)
        d4_b = kikuchi_degree(N, N * math.comb(C, 2), ell, arity=4)
        edge3 = 2.0 * math.sqrt(d3_b) if d3_b > 0 else 0.0
        edge4 = 2.0 * math.sqrt(d4_b) if d4_b > 0 else 0.0
        print(
            f"{ell:5d}  {d3_p:11.6f}  {d3_b:7.5f}  {edge3:6.4f}  "
            f"{d4_p:10.6f}  {d4_b:8.5f}  {edge4:6.4f}"
        )
        for name, planted, bulk_edge, bulk in (
            ("3xor", d3_p, edge3, d3_b),
            ("4xor", d4_p, edge4, d4_b),
        ):
            if cross_one[name] is None and planted > 1.0:
                cross_one[name] = (ell, _log_comb(N, ell), _log_comb(N, ell) + math.log2(bulk))
            if cross_edge[name] is None and planted > bulk_edge:
                cross_edge[name] = ell
    for name in ("3xor", "4xor"):
        ell, states, matvec = cross_one[name]
        print(
            f"{name} first planted degree > 1 at ell={ell}: "
            f"log2_binom(n,ell)={states:.4f}  log2(binom*d_bulk)={matvec:.4f}  "
            f"first degree > bulk edge at ell={cross_edge[name]}"
        )
    tightening = cross_one["3xor"][0] < legacy["ell_star"]
    print(
        "log-free 3-XOR threshold versus legacy ell*: "
        + ("TIGHTENING ell* 10 -> 9" if tightening else "no tightening below legacy ell*")
    )
    t_cover = math.ceil(math.log2(K))
    half = math.ceil(t_cover / 2)
    one_known = t_cover * math.log2(22)
    mitm_known = math.log2(2) + half * math.log2(22)
    print(
        f"HCE non-backtracking MITM  bulk_branch=22 planted_branch=2  "
        f"depth t={t_cover} (2^t >= k)"
    )
    print(
        f"  known seed edge: one-sided log2(22^t)={one_known:.4f}  "
        f"MITM log2(2*22^ceil(t/2))={mitm_known:.4f}"
    )
    print(
        f"  unknown seed column: one-sided log2(n*22^t)={math.log2(N) + one_known:.4f}  "
        f"MITM log2(n)+MITM={math.log2(N) + mitm_known:.4f}"
    )
    return tightening


def kikuchi_degree(points: int, clauses: int, ell: int, arity: int) -> float:
    """Expected Kikuchi neighbors: clauses meeting a fixed ell-set in exactly two points."""
    if arity == 3:
        return clauses * 3 * ell * (ell - 1) * (points - ell) / (points * (points - 1) * (points - 2))
    if arity == 4:
        return (
            clauses
            * 6
            * ell
            * (ell - 1)
            * (points - ell)
            * (points - ell - 1)
            / (points * (points - 1) * (points - 2) * (points - 3))
        )
    raise ValueError(arity)


def check_e(tightening: bool) -> None:
    print("\n== Check E: RS(48,22) static-key sizing ==", flush=True)
    codec = RMRSCodec(48, erasure_radius=7)
    rows = []
    for margin in (128, 132) if tightening else (128,):
        print(f"search margin {margin} bits", flush=True)
        found = []
        for column in (12, 13, 14):
            best = None
            for block in range(84, 112, 2):
                candidate = size_one(column, block, codec, margin)
                if candidate is not None and (best is None or candidate["wire"] < best["wire"]):
                    best = candidate
            if best is not None:
                found.append(best)
                print(format_candidate(best), flush=True)
        if not found:
            print(f"no feasible point at {margin} bits in the searched grid")
        rows.extend(found)
    if not rows:
        return
    smallest = min(rows, key=lambda row: row["wire"])
    print("smallest wire candidate:")
    print(format_candidate(smallest))


def size_one(column: int, block: int, codec: RMRSCodec, margin: float):
    length = codec.block_bits
    step = 3 // math.gcd(column, 3)
    projected = ber_at_dfr(codec, 64)
    eta = -0.5 * math.expm1(math.log1p(-2 * projected) / block) * (1 - 1e-9)

    def evaluate(units: int):
        n = units * step
        m = n * column // 3
        if n < 3 * block // 2 or length * block >= m:
            return None
        if length * block > m - minimum_background_rows(n, m, 3):
            return None
        if block >= math.e * n / (27 * (column / 3) ** 2):
            return None
        kikuchi = kikuchi_nc_work(n, column, block)
        if kikuchi["log2_states"] < margin:
            return None
        ciphertext = dumer_isd_bitops(m, n + 128, round(eta * m), gauss_model="amortized")["log2_bitops"]
        if ciphertext < margin:
            return None
        key = dumer_isd_bitops(m, m - n - 128, block, length, gauss_model="amortized")["log2_bitops"]
        if key < margin:
            return None
        peeling = peeling_isd_bitops(n, m, 3, block, length, extra_eqs=128)
        if peeling["log2_bitops"] < margin:
            return None
        wire = isog_v1_bytes(n, m, length)
        return {
            "n": n, "m": m, "c": column, "k": block, "L": length,
            "planted_frac": length * block / m, "eta": eta,
            "dfr": codec.failure_probability(projected_ber(block, eta)),
            "key_isd": key, "peeling_isd": peeling["log2_bitops"],
            "kikuchi_states": kikuchi["log2_states"], "kikuchi_ell": kikuchi["ell_star"],
            "ct_isd": ciphertext, "wire": wire, "ct_bytes": (m + 7) // 8, "margin": margin,
        }

    ceiling = 150_000 // step
    return _smallest_feasible(evaluate, ceiling)


def format_candidate(row: dict) -> str:
    return (
        f"margin={row['margin']} (n,m,c,k,L)=({row['n']},{row['m']},{row['c']},{row['k']},{row['L']}) "
        f"planted={row['planted_frac']:.4f} eta={row['eta']:.7f} dfr={row['dfr']:.3e} "
        f"key={row['key_isd']:.2f} peel={row['peeling_isd']:.2f} "
        f"kikuchi={row['kikuchi_states']:.2f}@ell{row['kikuchi_ell']} ct={row['ct_isd']:.2f} "
        f"wire={row['wire']} ct_bytes={row['ct_bytes']}"
    )


def isog_v1_bytes(n: int, m: int, checks: int) -> int:
    universe = math.comb(n, 3)
    low_bits = 0 if universe <= m else (universe // m).bit_length() - 1
    low_bytes = (m * low_bits + 7) // 8
    upper_bits = ((universe - 1) >> low_bits) + m + 1
    upper_bytes = (upper_bits + 7) // 8
    return 16 + 32 + 2 * checks * 16 + low_bytes + upper_bytes


def load_rust_keys() -> list[dict]:
    print("\n== loading 3 hardened Rust keys ==", flush=True)
    env = os.environ.copy()
    cargo_bin = Path.home() / ".cargo" / "bin"
    env["PATH"] = str(cargo_bin) + os.pathsep + env.get("PATH", "")
    keys = []
    for seed in SEEDS:
        with tempfile.TemporaryDirectory(prefix=f"isograph-audit-{seed}-") as tmp:
            proc = subprocess.run(
                ["cargo", "run", "--release", "--manifest-path", "rust/Cargo.toml",
                 "--example", "interop", "--", "dump", str(seed), tmp],
                cwd=ROOT, env=env, capture_output=True, text=True, check=False,
            )
            if proc.returncode != 0:
                raise SystemExit(proc.stderr or proc.stdout)
            out = Path(tmp)
            pk = deserialize_public_key((out / "pk.bin").read_bytes())
            v_rows = np.frombuffer((out / "sk_v_rows.bin").read_bytes(), dtype="<u4").reshape(pk["L"], K)
        mask = np.zeros(pk["m"], dtype=np.uint8)
        mask[v_rows.ravel()] = 1
        print(f"seed {seed}: rows={pk['m']} planted={int(mask.sum())}", flush=True)
        keys.append({"seed": seed, "pk": pk, "v_rows": v_rows, "mask": mask})
    return keys


def check_b(keys: list[dict]) -> None:
    print("\n== Check B: empirical 2-core vs analytical peeling ==", flush=True)
    analytical = peeling_isd_bitops(N, M, D, K, L, extra_eqs=128)
    print(
        f"analytical proxy {analytical['log2_bitops']:.4f} bits at q={analytical['q']:.2f} "
        f"core=({analytical['n_peeled']},{analytical['m_peeled']}) hit={analytical['outer_hit_bits']:.2f}"
    )
    print("alpha  n_core_emp  m_core_emp  n_core_model  m_core_model  survive_emp  survive_exact  work")
    best = None
    for alpha in ALPHAS:
        cores_n = []
        cores_m = []
        survived = []
        kept_count = round(alpha * N)
        row_fraction, col_fraction = _core_fractions(C, alpha)
        for key in keys:
            columns = block_columns(key["pk"]["H_cols"], key["v_rows"])
            for trial in range(5):
                rng = np.random.default_rng((key["seed"], int(alpha * 100), trial))
                kept = np.zeros(N, dtype=bool)
                kept[rng.choice(N, size=kept_count, replace=False)] = True
                n_core, m_core = two_core(key["pk"]["H_cols"], kept)
                cores_n.append(n_core)
                cores_m.append(m_core)
                survived.append(float(np.all(kept[columns], axis=1).mean()))
        work = core_work(int(round(np.mean(cores_m))), int(round(np.mean(cores_n))), alpha)
        exact = math.exp(_log_comb(kept_count, 132) * math.log(2) - _log_comb(N, 132) * math.log(2))
        print(
            f"{alpha:4.2f}  {np.mean(cores_n):11.1f}  {np.mean(cores_m):11.1f}  "
            f"{N * col_fraction:13.1f}  {M * row_fraction:13.1f}  "
            f"{np.mean(survived):11.3e}  {exact:13.3e}  {work:.2f}"
        )
        if best is None or work < best:
            best = work
    print(f"best empirical-core work {best:.4f}  gap vs analytical {best - analytical['log2_bitops']:+.4f} bits")


def block_columns(h_cols: np.ndarray, v_rows: np.ndarray) -> np.ndarray:
    flat = np.sort(h_cols[v_rows].reshape(v_rows.shape[0], -1), axis=1)
    paired = flat[:, 0::2]
    if np.any(paired != flat[:, 1::2]):
        raise SystemExit("planted column multiplicities are not all two")
    return paired


def two_core(h_cols: np.ndarray, kept: np.ndarray) -> tuple[int, int]:
    inside = np.all(kept[h_cols], axis=1)
    edges = h_cols[inside]
    n_edges = edges.shape[0]
    degree = np.bincount(edges.ravel(), minlength=kept.size).astype(np.int32)
    incident = [[] for _ in range(kept.size)]
    for index, row in enumerate(edges):
        for col in row:
            incident[int(col)].append(index)
    removed = np.zeros(n_edges, dtype=bool)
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
    return int(np.count_nonzero(degree >= 2)), int(n_edges - removed.sum())


def core_work(core_m: int, core_n: int, alpha: float) -> float:
    touched = 3 * K // 2
    extra = 128
    kept = round(alpha * N)
    hit = min(0.0, math.log2(L) + _log_comb(kept, touched) - _log_comb(N, touched))
    algebra = math.log2(max(core_m, 1) * max(min(core_m, core_n + extra), 1))
    dim = core_m - core_n - extra
    if dim <= 0 or core_m <= K:
        inner = algebra
    else:
        inner = dumer_isd_bitops(core_m, dim, K, gauss_model="amortized")["log2_bitops"]
        if dim <= 64:
            inner = min(inner, algebra)
    return _log2_sum(math.log2(3 * M), inner) - hit


def check_c(keys: list[dict]) -> None:
    print("\n== Check C: host cycles and 16-cycle excess ==", flush=True)
    sigma = math.sqrt(22**8 / 16)
    mu_pair = 2**8 * 11**7 / (3 * M)
    print(f"sigma_16={sigma:.4f}  mu_amb_16={mu_pair:.6f}")
    all_eights = []
    for key in keys:
        cycles = np.zeros((key["v_rows"].shape[0], 4), dtype=np.int32)
        girths = []
        for index, rows in enumerate(key["v_rows"]):
            counts = host_cycles(labeled_host(key["pk"]["H_cols"][rows]), K)
            cycles[index] = (counts[2], counts[6], counts[7], counts[8])
            girths.append(next((length for length in range(2, 9) if counts[length]), 9))
        eights = cycles[:, 3]
        all_eights.append(eights)
        excess = int(eights.sum())
        edges = 3 * K // 2 * eights.size
        per_edge = 8 * excess / edges
        print(
            f"seed {key['seed']}: girth mean={np.mean(girths):.3f} "
            f"parallel_blocks={int(np.count_nonzero(cycles[:, 0]))} "
            f"c6={int(cycles[:, 1].sum())} c7={int(cycles[:, 2].sum())} "
            f"c8 mean={eights.mean():.4f} std={eights.std():.4f} min={eights.min()} max={eights.max()} "
            f"excess16={excess} z={excess / sigma:.4f} per_edge_snr={per_edge / mu_pair:.6e}"
        )
    pooled = np.concatenate(all_eights)
    print(
        f"all {pooled.size} hosts: c8 mean={pooled.mean():.4f} std={pooled.std():.4f} "
        f"min={pooled.min()} max={pooled.max()}"
    )


def host_cycles(edges, k: int, maximum: int = 8) -> dict[int, int]:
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


def check_d(keys: list[dict]) -> None:
    print("\n== Check D: injection leakage and combinadic ranks ==", flush=True)
    hardened_gaps = []
    for key in keys:
        pk = key["pk"]
        cache = compile_sender_cache(pk)
        weights = cache.sum(axis=1).astype(np.float64)
        planted = key["mask"].astype(bool)
        print(
            f"seed {key['seed']} T weight planted mean/std="
            f"{weights[planted].mean():.4f}/{weights[planted].std():.4f} "
            f"background {weights[~planted].mean():.4f}/{weights[~planted].std():.4f} "
            f"AUROC={compute_auroc(weights, key['mask']):.4f}"
        )
        overlap_auroc, overlap_t = adjacent_overlap(pk["H_cols"], cache, key["v_rows"])
        print(f"  adjacent T overlap AUROC={overlap_auroc:.4f} welch_t={overlap_t:.4f}")
        top, bottom = singular_localization(pk["H_cols"], cache, key["mask"])
        print(f"  normalized [H|T] singular AUROC top={top} bottom={bottom}")
        ranks = row_ranks(pk["H_cols"], pk["n"])
        gaps = np.diff(ranks.astype(np.int64))
        hardened_gaps.append(gaps)
        planted_ranks = ranks[planted]
        background_ranks = ranks[~planted]
        ks = stats.ks_2samp(planted_ranks, background_ranks)
        duplicates = int(np.count_nonzero(gaps == 0))
        print(
            f"  rank KS planted vs background stat={ks.statistic:.6f} p={ks.pvalue:.3e} "
            f"duplicate_adjacent={duplicates}"
        )
    print("null controls", flush=True)
    null_gaps = []
    for seed in SEEDS:
        rows = null_biregular(N, M, np.random.default_rng(10_000 + seed))
        ranks = row_ranks(rows, N)
        gaps = np.diff(ranks.astype(np.int64))
        null_gaps.append(gaps)
        print(f"  null seed {seed}: duplicate_adjacent={int(np.count_nonzero(gaps == 0))}")
    for key, gaps in zip(keys, hardened_gaps):
        ks = stats.ks_2samp(gaps, null_gaps[0])
        print(f"  gap KS hardened seed {key['seed']} vs null {SEEDS[0]} stat={ks.statistic:.6f} p={ks.pvalue:.3e}")


def adjacent_overlap(h_cols: np.ndarray, cache: np.ndarray, v_rows: np.ndarray):
    grouped = incidence_groups(h_cols)
    block = np.full(h_cols.shape[0], -1, dtype=np.int32)
    for index, rows in enumerate(v_rows):
        block[rows] = index
    same_scores = []
    cross_scores = []
    for start in range(0, grouped.shape[0], 1024):
        idx = grouped[start:start + 1024]
        gram = np.einsum("crd,csd->crs", cache[idx].astype(np.float64), cache[idx].astype(np.float64))
        bids = block[idx]
        same = (bids[:, :, None] == bids[:, None, :]) & (bids[:, :, None] >= 0)
        iu = np.triu_indices(idx.shape[1], k=1)
        values = gram[:, iu[0], iu[1]].ravel()
        labels = same[:, iu[0], iu[1]].ravel()
        same_scores.append(values[labels])
        cross_scores.append(values[~labels])
    same_scores = np.concatenate(same_scores)
    cross_scores = np.concatenate(cross_scores)
    scores = np.concatenate((same_scores, cross_scores))
    labels = np.concatenate((np.ones(same_scores.size, dtype=np.uint8), np.zeros(cross_scores.size, dtype=np.uint8)))
    t_stat = stats.ttest_ind(same_scores, cross_scores, equal_var=False).statistic
    return compute_auroc(scores, labels), float(t_stat)


def incidence_groups(h_cols: np.ndarray) -> np.ndarray:
    columns = h_cols.ravel()
    rows = np.repeat(np.arange(h_cols.shape[0], dtype=np.int32), h_cols.shape[1])
    order = np.argsort(columns, kind="stable")
    grouped = rows[order]
    if grouped.size != N * C or np.any(np.bincount(columns) != C):
        raise SystemExit("expected an exactly 12-regular public graph")
    return grouped.reshape(N, C)


def singular_localization(h_cols: np.ndarray, cache: np.ndarray, mask: np.ndarray):
    m, n = h_cols.shape[0], N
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
            scores.append(f"{compute_auroc(vectors[:, 0] ** 2, mask):.4f}")
        except Exception as exc:
            scores.append(f"failed:{type(exc).__name__}")
    return scores[0], scores[1]


def row_ranks(h_cols: np.ndarray, n: int) -> np.ndarray:
    return _lex_ranks(n, np.asarray(h_cols, dtype=np.uint16)).astype(np.int64)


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


if __name__ == "__main__":
    main()
