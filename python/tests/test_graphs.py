from collections import Counter, deque

import numpy as np
import pytest

from isograph.graphs import (
    init_column_budget, inject_matched_double_edges, minimum_background_rows, repair_host_girth6,
    sample_d_regular_host, sample_degree_matched_biadjacency,
)


def test_column_budget_and_background_parity():
    budget = init_column_budget(23, 73, 3, np.random.default_rng(13))
    assert budget.sum() == 73 * 3
    assert budget.max() - budget.min() <= 1
    assert minimum_background_rows(100, 300, 3) == 34
    assert minimum_background_rows(100, 400, 3) == 3
    assert minimum_background_rows(23, 73, 3) == max(3, (np.count_nonzero(budget & 1) + 2) // 3)


def test_degree_matched_graph_has_exact_degrees_and_simple_edges():
    row = np.array([3, 2, 3, 1, 1])
    col = np.array([3, 1, 2, 2, 2])
    A = sample_degree_matched_biadjacency(row, col, np.random.default_rng(7))
    assert np.array_equal(np.asarray(A.sum(axis=1)).ravel(), row)
    assert np.array_equal(np.asarray(A.sum(axis=0)).ravel(), col)
    assert A.data.max() == 1


@pytest.mark.parametrize("batch", (False, True))
def test_regular_host_is_simple_and_regular(batch):
    edges = sample_d_regular_host(24, 3, np.random.default_rng(101), batch_proposals=batch)
    assert len(edges) == len(set(edges)) == 36
    assert all(u < v for u, v in edges)
    assert np.array_equal(np.bincount(np.ravel(edges)), np.full(24, 3))


@pytest.mark.parametrize("size", (32, 64))
def test_repaired_host_has_no_alternate_path_shorter_than_five(size):
    rng = np.random.default_rng(13)
    edges = sample_d_regular_host(size, 3, rng, batch_proposals=True)
    repaired = repair_host_girth6(edges, size, rng)
    neighbors = [set() for _ in range(size)]
    for u, v in repaired:
        neighbors[u].add(v)
        neighbors[v].add(u)
    assert len(repaired) == len(set(repaired)) == 3 * size // 2
    assert all(len(adj) == 3 for adj in neighbors)
    for u, v in repaired:
        queue = deque([(u, 0)])
        seen = {u}
        while queue:
            x, depth = queue.popleft()
            assert x != v
            if depth < 4:
                for y in neighbors[x] - seen:
                    if x != u or y != v:
                        queue.append((y, depth + 1))
                        seen.add(y)


def test_double_edge_matching_preserves_degrees():
    rng = np.random.default_rng(18)
    edges = sample_d_regular_host(32, 3, rng, batch_proposals=True)
    matched = inject_matched_double_edges(edges, 32, 3, rng)
    assert np.array_equal(np.bincount(np.ravel(matched)), np.full(32, 3))
    counts = Counter(matched)
    assert max(counts.values()) == 2
    assert sum(count == 2 for count in counts.values()) == 3
