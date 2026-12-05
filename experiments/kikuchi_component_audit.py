"""Balanced 4-clause Kikuchi component sizes on the seed-101 hardened key."""

import os
import subprocess
import tempfile
import time
from array import array
from bisect import bisect_left
from collections import deque
from pathlib import Path

import numpy as np

from isograph.wire import deserialize_public_key

ROOT = Path(__file__).resolve().parents[1]
N, M, C, K, L = 38_510, 154_040, 12, 88, 1_280
LEVELS = (6, 7, 8)
PLANTED_CAP = 400
WALK_CAP = 150
SAMPLES = 200
P_BLOCK = 3 * K // 2


def main() -> None:
    print("Balanced 4-clause Kikuchi component audit", flush=True)
    print(f"seed=101 n={N} m={M} c={C} k={K} L={L}", flush=True)
    pk, v_rows = load_seed(101)
    graph = SwapIndex(pk["H_cols"], N)
    supports = block_supports(pk["H_cols"], v_rows)
    print(
        f"swap_records={graph.records} unique_directed={graph.kept} "
        f"build_s={graph.build_s:.2f}",
        flush=True,
    )
    print("\n== Diagnostic 1: planted-support vs uniform components ==", flush=True)
    rng = np.random.default_rng(101)
    capped_levels = []
    for ell in LEVELS:
        planted_d = kikuchi_degree(P_BLOCK, P_BLOCK, ell)
        bulk_d = kikuchi_degree(N, N * (C * (C - 1) // 2), ell)
        print(
            f"ell={ell} checkA_d4_planted={planted_d:.6f} cross_planted={2 * planted_d / 3:.6f} "
            f"checkA_d4_bulk={bulk_d:.6f} cross_bulk={2 * bulk_d / 3:.6f}",
            flush=True,
        )
        planted = sample_components(
            graph, rng, ell, PLANTED_CAP, SAMPLES, supports=supports, uniform=False
        )
        report_population("planted-support", planted)
        uniform = sample_components(
            graph, rng, ell, PLANTED_CAP, SAMPLES, supports=None, uniform=True
        )
        report_population("uniform-background", uniform)
        hits = planted["hits"]
        print(f"  capped recovery count={len(hits)}", flush=True)
        for index, hit in enumerate(hits):
            stats = cover_stats(pk["H_cols"], hit["visited"], supports[hit["block"]])
            print(
                f"  cap[{index}] block={hit['block']} precision={stats['precision']:.4f} "
                f"induced_rows={stats['rows']} even_parity={int(stats['even'])} "
                f"valid_88_even={int(stats['valid'])} touched={stats['touched']}",
                flush=True,
            )
        if ell >= 7 and (planted["caps"] or uniform["caps"]):
            capped_levels.append(ell)
    print("\n== Diagnostic 2: unlabeled walk-seeded sampling ==", flush=True)
    if not capped_levels:
        print("triggered=no", flush=True)
        return
    scan_ell = capped_levels[0]
    print(f"triggered=yes scan_ell={scan_ell} capped_levels={list(capped_levels)}", flush=True)
    owners = np.full(pk["m"], -1, dtype=np.int32)
    for block, rows in enumerate(v_rows):
        owners[rows] = block
    walk_rng = np.random.default_rng(7)
    for ell in capped_levels:
        inside = walk_cap_rate(
            graph, pk["H_cols"], owners, walk_rng, ell, inside_block=True
        )
        crossing = walk_cap_rate(
            graph, pk["H_cols"], owners, walk_rng, ell, inside_block=False
        )
        print(
            f"ell={ell} inside cap_frac={inside['cap_frac']:.4f} "
            f"mean_degree={inside['mean_degree']:.4f} median={inside['median']:.1f} "
            f"max={inside['max']} built={inside['built']}",
            flush=True,
        )
        print(
            f"ell={ell} crossing cap_frac={crossing['cap_frac']:.4f} "
            f"mean_degree={crossing['mean_degree']:.4f} median={crossing['median']:.1f} "
            f"max={crossing['max']} built={crossing['built']}",
            flush=True,
        )
    found, tested, elapsed = unlabeled_scan(
        graph, pk["H_cols"], np.random.default_rng(8), scan_ell, seconds=60.0
    )
    print(
        f"unlabeled ell={scan_ell} tested={tested} elapsed_s={elapsed:.2f} "
        f"even_cover_found={int(found)}",
        flush=True,
    )


def kikuchi_degree(points: int, clauses: int, ell: int) -> float:
    """Check A 4-XOR degree, all three pairings of each 4-clause."""
    return (
        clauses
        * 6
        * ell
        * (ell - 1)
        * (points - ell)
        * (points - ell - 1)
        / (points * (points - 1) * (points - 2) * (points - 3))
    )


def load_seed(seed: int):
    env = os.environ.copy()
    cargo_bin = Path.home() / ".cargo" / "bin"
    env["PATH"] = str(cargo_bin) + os.pathsep + env.get("PATH", "")
    with tempfile.TemporaryDirectory(prefix=f"isograph-kikuchi-{seed}-") as tmp:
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
    if pk["n"] != N or pk["m"] != M:
        raise SystemExit(f"unexpected key shape n={pk['n']} m={pk['m']}")
    return pk, v_rows


def block_supports(columns: np.ndarray, v_rows: np.ndarray) -> np.ndarray:
    supports = np.empty((v_rows.shape[0], P_BLOCK), dtype=np.int32)
    for index, rows in enumerate(v_rows):
        flat = np.sort(columns[rows].ravel())
        if flat.size != 2 * P_BLOCK or np.any(flat[0::2] != flat[1::2]):
            raise SystemExit(f"block {index} is not an even 132-column cover")
        supports[index] = flat[0::2]
    return supports


class SwapIndex:
    """Cross-row swaps of 4-clauses, keyed by the sorted pair they replace."""

    def __init__(self, columns: np.ndarray, n: int):
        started = time.perf_counter()
        columns = np.asarray(columns, dtype=np.int32)
        counts = np.bincount(columns.ravel(), minlength=n)
        if int(counts.min()) != C or int(counts.max()) != C:
            raise SystemExit(f"column degree {int(counts.min())}..{int(counts.max())}")
        ptr = np.zeros(n + 1, dtype=np.int32)
        ptr[1:] = np.cumsum(counts, dtype=np.int32)
        cursor = ptr[:-1].copy()
        row_of = np.empty(n * C, dtype=np.int32)
        for row, triple in enumerate(columns):
            for col in triple:
                col = int(col)
                row_of[cursor[col]] = row
                cursor[col] += 1
        self.columns = columns
        self.ptr = ptr
        self.row_of = row_of
        keys = array("Q")
        targets = array("I")
        for vertex in range(n):
            rows = row_of[ptr[vertex]:ptr[vertex + 1]]
            ends = [other_pair(columns, int(row), vertex) for row in rows]
            degree = len(ends)
            for left in range(degree):
                a, b = ends[left]
                for right in range(left + 1, degree):
                    x, y = ends[right]
                    if a == x or a == y or b == x or b == y:
                        continue
                    record_swap(keys, targets, a, x, b, y)
                    record_swap(keys, targets, a, y, b, x)
                    record_swap(keys, targets, b, x, a, y)
                    record_swap(keys, targets, b, y, a, x)
        self.records = len(keys)
        key = np.asarray(keys, dtype=np.uint64)
        target = np.asarray(targets, dtype=np.uint32)
        order = np.argsort(key, kind="mergesort")
        key = key[order]
        target = target[order]
        duplicate = np.empty(key.size, dtype=bool)
        duplicate[0] = False
        duplicate[1:] = (key[1:] == key[:-1]) & (target[1:] == target[:-1])
        key = key[~duplicate]
        target = target[~duplicate]
        self.kept = int(key.size)
        partner = (key & np.uint64(0xFFFF)).astype(np.int32)
        owner = (key >> np.uint64(16)).astype(np.int32)
        col_ptr = np.zeros(n + 1, dtype=np.int32)
        col_ptr[1:] = np.cumsum(np.bincount(owner, minlength=n), dtype=np.int32)
        self.col_ptr = col_ptr
        self.partner = [partner[col_ptr[col]:col_ptr[col + 1]].tolist() for col in range(n)]
        self.target = [target[col_ptr[col]:col_ptr[col + 1]].tolist() for col in range(n)]
        self.build_s = time.perf_counter() - started

    def neighbors(self, node: tuple[int, ...]) -> list[tuple[int, ...]]:
        present = set(node)
        found: list[tuple[int, ...]] = []
        seen: set[tuple[int, ...]] = set()
        for i, left in enumerate(node):
            partners = self.partner[left]
            packed = self.target[left]
            for right in node[i + 1:]:
                pos = bisect_left(partners, right)
                while pos < len(partners) and partners[pos] == right:
                    decoded = packed[pos]
                    first = decoded >> 16
                    second = decoded & 0xFFFF
                    pos += 1
                    if first in present or second in present:
                        continue
                    values = [value for value in node if value != left and value != right]
                    values.append(first)
                    values.append(second)
                    values.sort()
                    nxt = tuple(values)
                    if nxt not in seen:
                        seen.add(nxt)
                        found.append(nxt)
        return found


def other_pair(columns: np.ndarray, row: int, vertex: int) -> tuple[int, int]:
    a, b, c = int(columns[row, 0]), int(columns[row, 1]), int(columns[row, 2])
    if a == vertex:
        return b, c
    if b == vertex:
        return a, c
    return a, b


def record_swap(keys: array, targets: array, left: int, right: int, first: int, second: int) -> None:
    if left > right:
        left, right = right, left
    if first > second:
        first, second = second, first
    keys.append((left << 16) | right)
    targets.append((first << 16) | second)


def explore(graph: SwapIndex, start: np.ndarray, max_nodes: int) -> tuple[int, list[tuple[int, ...]], bool]:
    node = tuple(int(value) for value in np.sort(start))
    seen = {node}
    order = [node]
    queue = deque([node])
    degree = None
    while queue and len(seen) < max_nodes:
        current = queue.popleft()
        adjacent = graph.neighbors(current)
        if degree is None:
            degree = len(adjacent)
        for nxt in adjacent:
            if nxt in seen:
                continue
            seen.add(nxt)
            order.append(nxt)
            queue.append(nxt)
            if len(seen) >= max_nodes:
                break
    if degree is None:
        degree = len(graph.neighbors(node))
    return degree, order, len(seen) >= max_nodes


def sample_components(graph, rng, ell, max_nodes, samples, supports, uniform):
    degrees = np.empty(samples, dtype=np.float64)
    sizes = np.empty(samples, dtype=np.int32)
    caps = 0
    hits = []
    for trial in range(samples):
        if uniform:
            block = -1
            chosen = rng.choice(N, size=ell, replace=False)
        else:
            block = int(rng.integers(0, supports.shape[0]))
            chosen = supports[block, rng.choice(P_BLOCK, size=ell, replace=False)]
        degree, order, capped = explore(graph, chosen, max_nodes)
        degrees[trial] = degree
        sizes[trial] = len(order)
        if capped:
            caps += 1
            if len(hits) < 5 and block >= 0:
                hits.append({"block": block, "visited": order})
    return {"degrees": degrees, "sizes": sizes, "caps": caps, "hits": hits}


def report_population(name: str, population: dict) -> None:
    sizes = population["sizes"]
    print(
        f"  {name}: n={sizes.size} mean_degree={population['degrees'].mean():.4f} "
        f"median={np.median(sizes):.1f} p90={np.quantile(sizes, 0.9):.1f} "
        f"max={int(sizes.max())} cap_frac={population['caps'] / sizes.size:.4f}",
        flush=True,
    )


def cover_stats(columns: np.ndarray, visited: list[tuple[int, ...]], support: np.ndarray) -> dict:
    frequency = np.zeros(N, dtype=np.int32)
    touched_at = []
    for node in visited:
        for col in node:
            if frequency[col] == 0:
                touched_at.append(col)
            frequency[col] += 1
    order = np.lexsort((np.arange(N), -frequency))
    top = order[:P_BLOCK]
    for col in touched_at:
        frequency[col] = 0
    precision = np.intersect1d(top, support).size / P_BLOCK
    mask = np.zeros(N, dtype=np.uint8)
    mask[top] = 1
    inside = (mask[columns[:, 0]] & mask[columns[:, 1]] & mask[columns[:, 2]]).astype(bool)
    rows = int(inside.sum())
    parity = np.bincount(columns[inside].ravel(), minlength=N) & 1
    even = int(parity.sum()) == 0
    return {
        "precision": float(precision),
        "rows": rows,
        "even": even,
        "valid": even and rows == K,
        "touched": len(touched_at),
    }


def row_neighbors(graph: SwapIndex, owners: np.ndarray, row: int, owner: int | None) -> list[int]:
    found = []
    seen = set()
    triple = graph.columns[row]
    for col in triple:
        col = int(col)
        for cursor in range(int(graph.ptr[col]), int(graph.ptr[col + 1])):
            other = int(graph.row_of[cursor])
            if other == row or other in seen:
                continue
            if owner is not None and int(owners[other]) != owner:
                continue
            seen.add(other)
            found.append(other)
    return found


def grow_columns(graph, owners, rng, ell, start, owner, must_leave) -> list[int] | None:
    for _attempt in range(40):
        current = start
        previous = -1
        selected: list[int] = []
        chosen = set()
        forbidden = set()
        left = False
        steps = 0

        def take_from(row: int, allow_fallback: bool) -> bool:
            preferred = []
            fallback = []
            for col in graph.columns[row]:
                col = int(col)
                if col in chosen:
                    continue
                if col in forbidden:
                    fallback.append(col)
                else:
                    preferred.append(col)
            pool = preferred if preferred else (fallback if allow_fallback else [])
            if not pool:
                return False
            col = int(pool[int(rng.integers(0, len(pool)))])
            chosen.add(col)
            selected.append(col)
            for cursor in range(int(graph.ptr[col]), int(graph.ptr[col + 1])):
                host = int(graph.row_of[cursor])
                for mate in graph.columns[host]:
                    forbidden.add(int(mate))
            return True

        if not take_from(start, False):
            continue
        while len(selected) < ell and steps < 16:
            steps += 1
            neigh = row_neighbors(graph, owners, current, owner)
            neigh = [row for row in neigh if row != previous]
            if must_leave and not left:
                leaving = [row for row in neigh if int(owners[row]) != int(owners[start])]
                if leaving:
                    neigh = leaving
            if not neigh:
                break
            good = []
            for row in neigh:
                if any(int(col) not in chosen and int(col) not in forbidden for col in graph.columns[row]):
                    good.append(row)
            pool = good or neigh
            nxt = pool[int(rng.integers(0, len(pool)))]
            previous, current = current, nxt
            if owners is not None and int(owners[nxt]) != int(owners[start]):
                left = True
            take_from(current, True)
        if len(selected) >= ell and (not must_leave or left):
            return selected[:ell]
    return None


def walk_cap_rate(graph, columns, owners, rng, ell, inside_block: bool) -> dict:
    planted = np.flatnonzero(owners >= 0)
    degrees = []
    sizes = []
    caps = 0
    built = 0
    failures = 0
    while built < SAMPLES:
        start = int(planted[int(rng.integers(0, planted.size))])
        owner = int(owners[start]) if inside_block else None
        chosen = grow_columns(
            graph, owners, rng, ell, start, owner, must_leave=not inside_block
        )
        if chosen is None:
            failures += 1
            if failures > 1000:
                raise SystemExit(f"failed to grow ell={ell} inside={inside_block}")
            continue
        degree, order, capped = explore(graph, np.asarray(chosen, dtype=np.int32), WALK_CAP)
        degrees.append(degree)
        sizes.append(len(order))
        caps += int(capped)
        built += 1
    sizes_arr = np.asarray(sizes)
    return {
        "cap_frac": caps / built,
        "mean_degree": float(np.mean(degrees)),
        "median": float(np.median(sizes_arr)),
        "max": int(sizes_arr.max()),
        "built": built,
    }


def unlabeled_scan(graph, columns, rng, ell, seconds: float) -> tuple[bool, int, float]:
    tested = 0
    found = False
    started = time.perf_counter()
    while time.perf_counter() - started < seconds and not found:
        start = int(rng.integers(0, columns.shape[0]))
        chosen = grow_columns(graph, None, rng, ell, start, None, must_leave=False)
        if chosen is None:
            continue
        _degree, order, _capped = explore(graph, np.asarray(chosen, dtype=np.int32), WALK_CAP)
        tested += 1
        stats = cover_stats(columns, order, np.empty(0, dtype=np.int32))
        if stats["valid"]:
            found = True
    return found, tested, time.perf_counter() - started


if __name__ == "__main__":
    main()
