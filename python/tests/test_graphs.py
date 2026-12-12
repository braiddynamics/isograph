import ast
from collections import Counter, deque
from itertools import combinations, product
from pathlib import Path

import numpy as np
import pytest

from isograph.graphs import (
    init_column_budget, inject_matched_cycles, inject_matched_double_edges, inject_matched_triangles,
    is_connected_nonbipartite, labeled_host,
    minimum_background_rows, repair_host_girth, repair_host_girth6,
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
    edges = sample_d_regular_host(112, 3, rng, batch_proposals=True)
    matched = inject_matched_double_edges(edges, 112, 3, rng)
    assert np.array_equal(np.bincount(np.ravel(matched)), np.full(112, 3))
    counts = Counter(matched)
    assert max(counts.values()) == 2
    assert sum(count == 2 for count in counts.values()) == 3


def test_triangle_injection_adds_exact_triangles_and_preserves_double_edges():
    rng = np.random.default_rng(29)
    k = 112
    edges = sample_d_regular_host(k, 3, rng, batch_proposals=True)
    edges = repair_host_girth(edges, k, 8, rng, max_steps=2400)
    edges = inject_matched_double_edges(edges, k, 2, rng)
    matched = inject_matched_triangles(edges, k, rng, lam_triangles=0.0, target_triangles=3)
    assert len(matched) == 3 * k // 2
    assert np.array_equal(np.bincount(np.ravel(matched)), np.full(k, 3))
    counts = Counter(matched)
    assert max(counts.values()) == 2
    assert sum(count == 2 for count in counts.values()) == 2
    adj = [set() for _ in range(k)]
    for u, v in counts:
        adj[u].add(v)
        adj[v].add(u)
    triangles = sum(len(adj[u] & adj[v]) for u, v in counts) // 3
    assert triangles == 3


def test_unified_cycle_injection_r3_to_r7_preserves_degrees():
    rng = np.random.default_rng(31)
    k = 112
    edges = sample_d_regular_host(k, 3, rng, batch_proposals=True)
    edges = repair_host_girth(edges, k, 8, rng, max_steps=2400)
    for r in range(3, 8):
        protected: set[int] = set()
        injected = inject_matched_cycles(edges, k, r, 1, protected, rng)
        assert len(injected) == 3 * k // 2
        assert np.array_equal(np.bincount(np.ravel(injected)), np.full(k, 3))
        assert len(protected) == r + 2


def test_host_guard_checks_both_odd_cycles_and_connectivity():
    tetrahedron = list(combinations(range(4), 2))
    assert is_connected_nonbipartite(tetrahedron, 4)
    assert not is_connected_nonbipartite(list(product(range(3), range(3, 6))), 6)
    assert not is_connected_nonbipartite(tetrahedron + [(u + 4, v + 4) for u, v in tetrahedron], 8)


def test_labeled_host_preserves_parallel_edges_and_checks_endpoints():
    for malformed in (np.array([[0]]), np.array([[0, 0]])):
        with pytest.raises(ValueError, match="two distinct row endpoints"):
            labeled_host(malformed)
    assert labeled_host(np.array([[8, 2], [8, 2]])) == [(0, 1), (0, 1)]
    tetrahedron = np.array([[0, 1, 2], [0, 3, 4], [1, 3, 5], [2, 4, 5]])
    assert labeled_host(tetrahedron) == list(combinations(range(4), 2))


def test_experiment_scripts_do_not_import_siblings():
    experiments = Path(__file__).resolve().parents[2] / "experiments"
    scripts = sorted(experiments.rglob("*.py"))
    assert scripts
    shared_helpers = {"__init__", "common"}
    experiment_modules = {script.stem for script in scripts if script.stem not in shared_helpers}
    for script in scripts:
        if script.stem in shared_helpers:
            continue
        qualified = ".".join(script.relative_to(experiments).with_suffix("").parts)
        experiment_modules.update((qualified, f"experiments.{qualified}"))
    for script in scripts:
        tree = ast.parse(script.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                modules = [alias.name for alias in node.names]
            elif isinstance(node, ast.ImportFrom):
                module = node.module or ""
                modules = [module]
                modules.extend(f"{module}.{alias.name}" if module else alias.name for alias in node.names)
            else:
                continue
            for module in modules:
                assert not any(module == name or module.startswith(f"{name}.") for name in experiment_modules), (
                    f"{script.name}:{node.lineno} imports sibling {module}"
                )
