"""Shared graph builders, degree-balanced stub pairing, and regular host samplers."""

from collections import Counter, defaultdict, deque
import math
import numpy as np
from scipy.sparse import csr_matrix


def sample_degree_matched_biadjacency(
    row_degrees: np.ndarray, col_degrees: np.ndarray, rng: np.random.Generator,
) -> csr_matrix:
    """Pair bipartite stubs and repair duplicate edges by degree-preserving switches."""
    row_degrees = np.asarray(row_degrees, dtype=int)
    col_degrees = np.asarray(col_degrees, dtype=int)
    if (row_degrees.ndim != 1 or col_degrees.ndim != 1 or np.any(row_degrees < 0)
            or np.any(col_degrees < 0) or row_degrees.sum() != col_degrees.sum()
            or np.any(row_degrees > col_degrees.size) or np.any(col_degrees > row_degrees.size)):
        raise ValueError("Incompatible bipartite degrees")
    shape = (row_degrees.size, col_degrees.size)
    offsets = np.r_[0, np.cumsum(row_degrees)]
    row_idx = np.repeat(np.arange(shape[0]), row_degrees)
    stubs = np.repeat(np.arange(shape[1]), col_degrees)
    for _ in range(8):
        col_idx = rng.permutation(stubs)
        counts = [Counter(col_idx[lo:hi]) for lo, hi in zip(offsets[:-1], offsets[1:])]
        for i in range(stubs.size):
            row, col = row_idx[i], col_idx[i]
            if counts[row][col] == 1:
                continue
            for j in rng.integers(0, stubs.size, size=128):
                partner, replacement = row_idx[j], col_idx[j]
                if counts[row][replacement] or counts[partner][col]:
                    continue
                counts[row][col] -= 1
                counts[partner][replacement] -= 1
                counts[row][replacement] = counts[partner][col] = 1
                col_idx[i], col_idx[j] = replacement, col
                break
            else:
                break
        else:
            return csr_matrix((np.ones(stubs.size, dtype=np.uint8), (row_idx, col_idx)), shape=shape)
    raise RuntimeError("Could not realize a simple bipartite graph with these degrees")


def build_biadjacency(H_cols: np.ndarray, n: int) -> csr_matrix:
    """Convert row-neighbor index array (m, d) into binary CSR biadjacency matrix (m, n)."""
    m, d = H_cols.shape
    row_idx = np.repeat(np.arange(m, dtype=np.int32), d)
    col_idx = H_cols.ravel()
    data = np.ones(m * d, dtype=np.float64)
    return csr_matrix((data, (row_idx, col_idx)), shape=(m, n))


def init_column_budget(n: int, m: int, d: int, rng: np.random.Generator) -> np.ndarray:
    """Allocate exact balanced column degrees (c or c+1) summing to m * d."""
    total_edges = m * d
    base_c = total_edges // n
    rem_deg = np.full(n, base_c, dtype=np.int32)
    extra = rng.choice(n, size=total_edges - base_c * n, replace=False)
    rem_deg[extra] += 1
    return rem_deg


def minimum_background_rows(n: int, m: int, d: int) -> int:
    """Reserve one stub per odd-degree column and room for background switches."""
    degree, extra = divmod(m * d, n)
    odd_columns = n - extra if degree % 2 else extra
    return max(3, (odd_columns + d - 1) // d)


def is_connected_nonbipartite(edges: list[tuple[int, int]], k: int) -> bool:
    """Check that one component spans the host and contains an odd cycle."""
    if k == 0:
        return False
    neighbors = [[] for _ in range(k)]
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)

    colors = [-1] * k
    colors[0] = 0
    pending = [0]
    odd_cycle = False
    for u in pending:
        for v in neighbors[u]:
            if colors[v] == -1:
                colors[v] = 1 - colors[u]
                pending.append(v)
            elif colors[v] == colors[u]:
                odd_cycle = True
    return len(pending) == k and odd_cycle


def labeled_host(columns: np.ndarray) -> list[tuple[int, int]]:
    """Reconstruct host edges from the column indices of one labeled block."""
    endpoints = defaultdict(list)
    for row, neighbors in enumerate(columns):
        for col in neighbors:
            endpoints[int(col)].append(row)
    edges = []
    for pair in endpoints.values():
        if len(pair) != 2 or pair[0] == pair[1]:
            raise ValueError("Each column touched by a planted block must have two distinct row endpoints")
        edges.append((pair[0], pair[1]))
    return edges


def fill_background_stubs(
    bg_rows: np.ndarray,
    rem_deg: np.ndarray,
    d: int,
    rng: np.random.Generator,
    H_cols: np.ndarray,
    H_vals: np.ndarray,
) -> None:
    """Fill remaining rows with exact remaining column budget via stub pairing + swap repair."""
    m_bg = len(bg_rows)
    assert int(rem_deg.sum()) == m_bg * d
    stubs = np.repeat(np.arange(len(rem_deg), dtype=np.int32), rem_deg)
    rng.shuffle(stubs)
    bg_cols = stubs.reshape(m_bg, d)

    for r in range(m_bg):
        while len(set(bg_cols[r].tolist())) < d:
            seen = set()
            dup_idx = 0
            for idx, col in enumerate(bg_cols[r]):
                c_int = int(col)
                if c_int in seen:
                    dup_idx = idx
                    break
                seen.add(c_int)
            c_dup = int(bg_cols[r, dup_idx])
            row_set = set(bg_cols[r].tolist())
            for _ in range(500):
                r2 = int(rng.integers(0, m_bg))
                if r2 == r:
                    continue
                j2 = int(rng.integers(0, d))
                c2 = int(bg_cols[r2, j2])
                if c2 not in row_set and c_dup not in bg_cols[r2]:
                    bg_cols[r, dup_idx] = c2
                    bg_cols[r2, j2] = c_dup
                    break

    H_cols[bg_rows] = bg_cols
    H_vals[bg_rows] = rng.integers(1, 256, size=(m_bg, d), dtype=np.uint8)


def _host_swap_proposals(num_edges: int, rng: np.random.Generator, batch: bool):
    attempts = 25 * num_edges
    if batch:
        i, j = rng.integers(num_edges, size=(2, attempts)).tolist()
        for first, second, orientation in zip(i, j, rng.random(attempts).tolist()):
            if first != second:
                yield first, second, orientation < 0.5
    else:
        for _ in range(attempts):
            first = int(rng.integers(0, num_edges))
            second = int(rng.integers(0, num_edges))
            if first != second:
                yield first, second, rng.random() < 0.5


def sample_d_regular_host(
    k: int, d: int, rng: np.random.Generator, tries: int = 8, *, batch_proposals: bool = False,
) -> list[tuple[int, int]]:
    """
    Sample a random simple d-regular graph on k vertices via circulant init +
    degree-preserving double-edge swaps, picking the lowest-triangle sample.
    """
    if k > 255:
        raise ValueError("ISGS supports k <= 255")
    assert (k * d) % 2 == 0 and d < k
    base_edges = set()
    for step in range(1, d // 2 + 1):
        for u in range(k):
            v = (u + step) % k
            base_edges.add((u, v) if u < v else (v, u))
    if d % 2 == 1:
        half = k // 2
        for u in range(half):
            base_edges.add((u, u + half))

    base_list = list(base_edges)
    num_edges = len(base_list)
    best_edges = None
    best_triangles = 10**9

    for _ in range(tries):
        edges = list(base_list)
        edge_set = set(edges)

        for i, j, flip in _host_swap_proposals(num_edges, rng, batch_proposals):
            u, v = edges[i]
            x, y = edges[j]
            if flip:
                x, y = y, x
            if u == x or v == y:
                continue
            e1 = (u, x) if u < x else (x, u)
            e2 = (v, y) if v < y else (y, v)
            if e1 == e2 or e1 in edge_set or e2 in edge_set:
                continue
            edge_set.remove(edges[i])
            edge_set.remove(edges[j])
            edge_set.add(e1)
            edge_set.add(e2)
            edges[i] = e1
            edges[j] = e2

        adj = [set() for _ in range(k)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        triangles = sum(len(adj[u] & adj[v]) for u, v in edges) // 3
        if triangles < best_triangles:
            best_triangles = triangles
            best_edges = edges
        if best_triangles == 0:
            break

    return best_edges


def _edge_has_short_cycle(adj: list[set[int]], u: int, v: int) -> bool:
    """Check for an alternate path of length at most four after removing uv."""
    u1 = adj[u] - {v}
    v1 = adj[v] - {u}
    left = {u} | u1
    right = {v} | v1
    for w in u1:
        left.update(adj[w] - {u})
    if not left.isdisjoint(right):
        return True
    return any(not left.isdisjoint(adj[w] - {v}) for w in v1)


def _host_ball(adj: list[set[int]], start: int, exclude: int, radius: int) -> set[int]:
    reached = {start}
    frontier = {start}
    for _ in range(radius):
        frontier = {other for node in frontier for other in adj[node]} - reached - {exclude}
        reached.update(frontier)
    return reached


def repair_host_girth(
    edges: list[tuple[int, int]], k: int, target_girth: int, rng: np.random.Generator,
    max_steps: int = 1600,
) -> list[tuple[int, int]]:
    """Preserve degrees and repair a simple host to girth six, seven, or eight."""
    if k > 255:
        raise ValueError("ISGS supports k <= 255")
    if target_girth not in (6, 7, 8):
        raise ValueError("Expected target girth 6, 7, or 8")
    left_radius, right_radius = (target_girth - 2) // 2, (target_girth - 1) // 2
    current = [tuple(sorted((u, v))) for u, v in edges]
    adj: list[set[int]] = [set() for _ in range(k)]

    def short(u: int, v: int) -> bool:
        if target_girth == 6:
            return _edge_has_short_cycle(adj, u, v)
        return not _host_ball(adj, u, v, left_radius).isdisjoint(_host_ball(adj, v, u, right_radius))

    def insert(u: int, v: int) -> None:
        adj[u].add(v)
        adj[v].add(u)

    def remove(u: int, v: int) -> None:
        adj[u].remove(v)
        adj[v].remove(u)

    for u, v in current:
        if not 0 <= u < v < k or v in adj[u]:
            raise ValueError("Expected a simple host on the supplied vertices")
        insert(u, v)

    for step in range(max_steps + 1):
        bad = [i for i, (u, v) in enumerate(current) if short(u, v)]
        if not bad:
            return current
        if step == max_steps:
            break
        i = int(rng.choice(bad))
        u, v = current[i]
        escape = None
        for j, flip in zip(rng.integers(len(current), size=40), rng.integers(2, size=40)):
            x, y = current[j]
            if flip:
                x, y = y, x
            if len({u, v, x, y}) < 4 or y in adj[u] or v in adj[x]:
                continue
            remove(u, v)
            remove(x, y)
            if target_girth > 6 and (short(u, y) or short(x, v)):
                insert(u, v)
                insert(x, y)
                escape = (j, x, y)
                continue
            insert(u, y)
            insert(x, v)
            if not (short(u, y) or short(x, v)):
                current[i], current[j] = tuple(sorted((u, y))), tuple(sorted((x, v)))
                break
            remove(u, y)
            remove(x, v)
            insert(u, v)
            insert(x, y)
            escape = (j, x, y)
        else:
            if escape is not None and rng.random() < 0.02:
                j, x, y = escape
                remove(u, v)
                remove(x, y)
                insert(u, y)
                insert(x, v)
                current[i], current[j] = tuple(sorted((u, y))), tuple(sorted((x, v)))
    raise RuntimeError(f"Host girth-{target_girth} repair exhausted {max_steps} switches at k={k}")


def repair_host_girth6(
    edges: list[tuple[int, int]], k: int, rng: np.random.Generator, max_steps: int = 800,
) -> list[tuple[int, int]]:
    """Preserve degrees and return a simple host containing no 3-, 4-, or 5-cycles."""
    return repair_host_girth(edges, k, 6, rng, max_steps)


HOST_BLOCK_DOMAIN = b"Isograph Host Block v3\x00"


def inject_matched_double_edges(
    edges: list[tuple[int, int]],
    k: int,
    target_doubles: int,
    rng: np.random.Generator,
    protected: set[int] | None = None,
) -> list[tuple[int, int]]:
    """
    Convert `target_doubles` single edges into double edges via exact degree-preserving
    swaps (no self-loops, no triple edges), avoiding `protected` vertices and marking
    touched endpoints protected.
    """
    if k > 255:
        raise ValueError("ISGS supports k <= 255")
    if target_doubles <= 0:
        return list(edges)

    counts: Counter[tuple[int, int]] = Counter(
        (u, v) if u < v else (v, u) for u, v in edges
    )
    blocked = set(protected) if protected is not None else set()
    for (u, v), c in counts.items():
        if c > 1:
            blocked.add(u)
            blocked.add(v)

    for _ in range(target_doubles):
        single_edges = sorted(
            e for e, c in counts.items()
            if c == 1 and e[0] not in blocked and e[1] not in blocked
        )
        if not single_edges:
            break

        single_adj = [list() for _ in range(k)]
        for u, v in single_edges:
            single_adj[u].append(v)
            single_adj[v].append(u)

        for _attempt in range(250):
            u, x = single_edges[int(rng.integers(0, len(single_edges)))]
            u_nbrs = [v for v in single_adj[u] if v != x]
            x_nbrs = [y for y in single_adj[x] if y != u]
            if not u_nbrs or not x_nbrs:
                continue
            v = u_nbrs[int(rng.integers(0, len(u_nbrs)))]
            y = x_nbrs[int(rng.integers(0, len(x_nbrs)))]
            if v == y:
                continue
            e_vy = (v, y) if v < y else (y, v)
            if counts[e_vy] != 0:
                continue
            full = [set() for _ in range(k)]
            for (i, j), multiplicity in counts.items():
                if multiplicity:
                    full[i].add(j)
                    full[j].add(i)
            if not _dist_at_least_7_without(full, u, v, x, y):
                continue

            e_uv = (u, v) if u < v else (v, u)
            e_xy = (x, y) if x < y else (y, x)
            e_ux = (u, x) if u < x else (x, u)
            del counts[e_uv]
            del counts[e_xy]
            counts[e_ux] = 2
            counts[e_vy] = 1
            for vert in (u, x, v, y):
                blocked.add(vert)
                if protected is not None:
                    protected.add(vert)
            break
        else:
            break

    out: list[tuple[int, int]] = []
    for e, cnt in counts.items():
        out.extend([e] * cnt)
    return out


def sample_poisson_knuth(lam: float, rng: np.random.Generator) -> int:
    """Draw Poisson(lam) via Knuth's algorithm (matching Rust XofRng::sample_poisson)."""
    if lam <= 0.0:
        return 0
    limit = math.exp(-lam)
    prod = 1.0
    count = 0
    while True:
        prod *= float(rng.random())
        if prod <= limit:
            return count
        count += 1


def _dfs_simple_paths_le6(
    adj: list[set[int]],
    cur: int,
    depth: int,
    target_dist: int,
    visited: set[int],
    path_count: list[int],
    min_dist: list[int],
    path_nodes: list[set[int] | None],
) -> None:
    next_depth = depth + 1
    for nxt in sorted(adj[cur]):
        if nxt in visited:
            continue
        visited.add(nxt)
        path_count[nxt] += 1
        if next_depth < min_dist[nxt]:
            min_dist[nxt] = next_depth
        if next_depth == target_dist and path_count[nxt] == 1:
            path_nodes[nxt] = set(visited)
        if next_depth < 6:
            _dfs_simple_paths_le6(
                adj, nxt, next_depth, target_dist, visited, path_count, min_dist, path_nodes
            )
        visited.remove(nxt)


def _dist_at_least_7_without(adj: list[set[int]], a: int, u: int, b: int, v: int) -> bool:
    adj[a].remove(u)
    adj[u].remove(a)
    adj[b].remove(v)
    adj[v].remove(b)
    left = _host_ball(adj, u, u, 3)
    right = _host_ball(adj, v, v, 3)
    adj[a].add(u)
    adj[u].add(a)
    adj[b].add(v)
    adj[v].add(b)
    return left.isdisjoint(right)


def inject_matched_cycles(
    edges: list[tuple[int, int]],
    k: int,
    r: int,
    count: int,
    protected: set[int],
    rng: np.random.Generator,
) -> list[tuple[int, int]]:
    """
    Inject `count` host `r`-cycles (`r` in 3..=7) via exact degree-preserving 2-edge swaps
    `(a, u), (b, v) -> (a, b), (u, v)` matching Rust `inject_matched_cycles` bit-for-bit.
    """
    if k > 255:
        raise ValueError("ISGS supports k <= 255")
    if not 3 <= r <= 7:
        raise ValueError("Cycle length r must be in 3..=7")
    if count <= 0 or r > k:
        return list(edges)

    target_dist = r - 1
    counts: Counter[tuple[int, int]] = Counter(
        (u, v) if u < v else (v, u) for u, v in edges
    )
    blocked = set(protected)
    adj: list[set[int]] = [set() for _ in range(k)]
    for (u, v), c in counts.items():
        if c > 1:
            blocked.add(u)
            blocked.add(v)
        if c >= 1:
            adj[u].add(v)
            adj[v].add(u)

    for _ in range(count):
        eligible = [v for v in range(k) if v not in blocked and len(adj[v]) >= 2]
        if not eligible:
            break
        for _attempt in range(500):
            a = eligible[int(rng.integers(0, len(eligible)))]
            path_count = [0] * k
            min_dist = [255] * k
            path_nodes: list[set[int] | None] = [None] * k
            _dfs_simple_paths_le6(adj, a, 0, target_dist, {a}, path_count, min_dist, path_nodes)

            candidates_b = [
                b for b in range(k)
                if b not in blocked
                and min_dist[b] == target_dist
                and path_count[b] == 1
                and path_nodes[b] is not None
                and path_nodes[b].isdisjoint(blocked)
            ]
            if not candidates_b:
                continue
            b = candidates_b[int(rng.integers(0, len(candidates_b)))]
            path_set = path_nodes[b]
            assert path_set is not None

            u_nbrs = [x for x in sorted(adj[a]) if x not in blocked and x not in path_set]
            v_nbrs = [x for x in sorted(adj[b]) if x not in blocked and x not in path_set]
            if not u_nbrs or not v_nbrs:
                continue
            u = u_nbrs[int(rng.integers(0, len(u_nbrs)))]
            v = v_nbrs[int(rng.integers(0, len(v_nbrs)))]
            if u == v or v in adj[u]:
                continue

            e_au = (a, u) if a < u else (u, a)
            e_bv = (b, v) if b < v else (v, b)
            e_ab = (a, b) if a < b else (b, a)
            e_uv = (u, v) if u < v else (v, u)
            if counts[e_au] != 1 or counts[e_bv] != 1 or counts[e_ab] != 0 or counts[e_uv] != 0:
                continue
            if not _dist_at_least_7_without(adj, a, u, b, v):
                continue

            del counts[e_au]
            del counts[e_bv]
            counts[e_ab] = 1
            counts[e_uv] = 1
            adj[a].remove(u)
            adj[u].remove(a)
            adj[b].remove(v)
            adj[v].remove(b)
            adj[a].add(b)
            adj[b].add(a)
            adj[u].add(v)
            adj[v].add(u)
            protected.update(path_set)
            protected.add(u)
            protected.add(v)
            blocked.update(path_set)
            blocked.add(u)
            blocked.add(v)
            break
        else:
            break

    out: list[tuple[int, int]] = []
    for e, cnt in counts.items():
        out.extend([e] * cnt)
    return out


def inject_matched_triangles(
    edges: list[tuple[int, int]],
    k: int,
    rng: np.random.Generator,
    lam_triangles: float,
    *,
    target_triangles: int | None = None,
) -> list[tuple[int, int]]:
    """Inject Poisson(lam_triangles) triangles via `inject_matched_cycles(r=3)`."""
    n_tri = sample_poisson_knuth(lam_triangles, rng) if target_triangles is None else int(target_triangles)
    return inject_matched_cycles(edges, k, 3, n_tri, set(), rng)


def sample_bipartite_3regular_bethe(
    k: int, target_c4: int, rng: np.random.Generator
) -> list[tuple[int, int]]:
    """Sample a connected (3, 3)-regular bipartite graph on k x k with target 4-cycles."""
    assert k >= 7, "Bethe (3, 3) girth-6 initialization requires k >= 7."
    num_edges = 3 * k

    def _is_connected(B: np.ndarray) -> bool:
        adj = B @ B.T
        visited = {0}
        q = deque([0])
        while q:
            u = q.popleft()
            for v in np.nonzero(adj[u])[0]:
                v_int = int(v)
                if v_int not in visited:
                    visited.add(v_int)
                    q.append(v_int)
        return len(visited) == k

    def _count_c4(B: np.ndarray) -> int:
        M = B @ B.T
        np.fill_diagonal(M, 0)
        return int(np.sum(M * (M - 1)) // 4)

    best_edges: list[tuple[int, int]] | None = None
    best_diff = 10**9

    for _ in range(10):
        edges = []
        B = np.zeros((k, k), dtype=np.int32)
        for u in range(k):
            for c in (u, (u + 1) % k, (u + 3) % k):
                edges.append((u, c))
                B[u, c] = 1
        edge_set = set(edges)

        # Mixing phase
        for _ in range(40 * num_edges):
            i = int(rng.integers(0, num_edges))
            j = int(rng.integers(0, num_edges))
            if i == j:
                continue
            u1, c1 = edges[i]
            u2, c2 = edges[j]
            if u1 == u2 or c1 == c2:
                continue
            if (u1, c2) in edge_set or (u2, c1) in edge_set:
                continue
            edge_set.remove((u1, c1))
            edge_set.remove((u2, c2))
            edge_set.add((u1, c2))
            edge_set.add((u2, c1))
            edges[i] = (u1, c2)
            edges[j] = (u2, c1)
            B[u1, c1] = 0
            B[u2, c2] = 0
            B[u1, c2] = 1
            B[u2, c1] = 1

        # Target 4-cycle tuning phase
        cur_c4 = _count_c4(B)
        iters = 0
        while cur_c4 != target_c4 and iters < 3000:
            iters += 1
            i = int(rng.integers(0, num_edges))
            j = int(rng.integers(0, num_edges))
            if i == j:
                continue
            u1, c1 = edges[i]
            u2, c2 = edges[j]
            if u1 == u2 or c1 == c2:
                continue
            if (u1, c2) in edge_set or (u2, c1) in edge_set:
                continue

            B[u1, c1] = 0
            B[u2, c2] = 0
            B[u1, c2] = 1
            B[u2, c1] = 1
            new_c4 = _count_c4(B)

            if abs(new_c4 - target_c4) <= abs(cur_c4 - target_c4) or rng.random() < 0.03:
                edge_set.remove((u1, c1))
                edge_set.remove((u2, c2))
                edge_set.add((u1, c2))
                edge_set.add((u2, c1))
                edges[i] = (u1, c2)
                edges[j] = (u2, c1)
                cur_c4 = new_c4
            else:
                B[u1, c2] = 0
                B[u2, c1] = 0
                B[u1, c1] = 1
                B[u2, c2] = 1

        if _is_connected(B):
            if cur_c4 == target_c4:
                return edges
            diff = abs(cur_c4 - target_c4)
            if diff < best_diff:
                best_diff = diff
                best_edges = list(edges)

    return best_edges if best_edges is not None else edges
