"""Construct and audit overlapping sparse pairs with V H = 0 over GF(2)."""

import numpy as np
from scipy.sparse import csr_matrix, eye, hstack, kron, vstack
from scipy.sparse.linalg import ArpackNoConvergence, LinearOperator, svds

from ..graphs import sample_degree_matched_biadjacency
from ..diagnostics.kikuchi import cycle8_approx_attack, kikuchi_order2_attack
from ..diagnostics.motifs import motif_attack, motif_counts
from ..diagnostics.spectral import hashimoto_attack, laplacian_phi_attack


def _rank_gf2(matrix: csr_matrix) -> int:
    pivots = {}
    for lo, hi in zip(matrix.indptr[:-1], matrix.indptr[1:]):
        value = sum(1 << int(col) for col in matrix.indices[lo:hi])
        while value:
            pivot = value.bit_length()
            if pivot not in pivots:
                pivots[pivot] = value
                break
            value ^= pivots[pivot]
    return len(pivots)


def _binary(matrix: csr_matrix) -> csr_matrix:
    matrix = matrix.tocsr().astype(np.uint8)
    matrix.sum_duplicates()
    matrix.data &= 1
    matrix.eliminate_zeros()
    return matrix


def _assert_complex(V: csr_matrix, H: csr_matrix) -> None:
    assert _binary(V @ H).nnz == 0, "V @ H is nonzero over GF(2)"


def partition_cycle_complex(rng: np.random.Generator) -> tuple[csr_matrix, csr_matrix]:
    """Use 12-cycles in the incidence multigraph of two random 24-row partitions."""
    m, n, k = 1920, 480, 24
    blocks = m // k
    endpoints = np.empty((m, 2), dtype=int)
    for side in range(2):
        endpoints[rng.permutation(m), side] = side * blocks + np.repeat(np.arange(blocks), k)
    checks = np.repeat(np.arange(m), 2)
    V = csr_matrix((np.ones(2 * m, dtype=np.uint8), (endpoints.ravel(), checks)), shape=(2 * blocks, m))
    incident = [V.indices[V.indptr[i]:V.indptr[i + 1]] for i in range(2 * blocks)]
    use = np.zeros(m, dtype=int)

    def cycle() -> np.ndarray:
        for _ in range(128):
            first = int(rng.choice(np.flatnonzero(use == use.min())))
            start, current = endpoints[first]
            seen = {start, current}
            path = [first]
            for length in range(1, 12):
                options = incident[current]
                opposite = endpoints[options, 0] + endpoints[options, 1] - current
                eligible = opposite == start if length == 11 else ~np.isin(opposite, list(seen))
                if not eligible.any():
                    break
                choices = options[eligible]
                pick = int(np.argmin(use[choices] + rng.random(len(choices))))
                edge = choices[pick]
                current = opposite[eligible][pick]
                path.append(edge)
                seen.add(current)
            if len(path) == 12:
                return np.asarray(path)
        raise RuntimeError("Could not sample a simple 12-cycle from the partition multigraph")

    columns = []
    for _ in range(n):
        selected = min((cycle() for _ in range(4)), key=lambda col: use[col].sum())
        use[selected] += 1
        columns.append(selected)
    for index in rng.integers(n, size=480):
        current = columns[index]
        use[current] -= 1
        proposed = cycle()
        if use[proposed].sum() < use[current].sum():
            columns[index] = proposed
            current = proposed
        use[current] += 1
    H = csr_matrix((np.ones(12 * n, dtype=np.uint8), (np.concatenate(columns), np.repeat(np.arange(n), 12))),
                   shape=(m, n))
    return V, H


def _girth_six_factor(rows: int, cols: int, rng: np.random.Generator) -> csr_matrix:
    def four_cycles(matrix: np.ndarray) -> int:
        overlap = matrix @ matrix.T
        np.fill_diagonal(overlap, 0)
        return int((overlap * (overlap - 1)).sum() // 4)

    for _ in range(8):
        graph = sample_degree_matched_biadjacency(np.full(rows, 4), np.full(cols, 3), rng)
        dense = graph.toarray().astype(np.int32)
        edges = np.column_stack(np.where(dense))
        count = four_cycles(dense)
        for _ in range(4000):
            if count == 0:
                return csr_matrix(dense, dtype=np.uint8)
            i, j = rng.integers(len(edges), size=2)
            (a, x), (b, y) = edges[[i, j]]
            if dense[a, y] or dense[b, x]:
                continue
            dense[a, x] = dense[b, y] = 0
            dense[a, y] = dense[b, x] = 1
            proposed = four_cycles(dense)
            if proposed <= count:
                count = proposed
                edges[i, 1], edges[j, 1] = y, x
            else:
                dense[a, y] = dense[b, x] = 0
                dense[a, x] = dense[b, y] = 1
    raise RuntimeError("Could not sample a factor of girth at least six")


def hypergraph_product_complex(rng: np.random.Generator) -> tuple[csr_matrix, csr_matrix]:
    """Construct a CSS hypergraph-product pair and permute the public coordinates."""
    A = _girth_six_factor(30, 40, rng)
    B = _girth_six_factor(27, 36, rng)
    a_rows, a_cols = A.shape
    b_rows, b_cols = B.shape

    def identity(size: int) -> csr_matrix:
        return eye(size, dtype=np.uint8, format="csr")

    V = hstack((kron(A, identity(b_cols)), kron(identity(a_rows), B.T)), format="csr")
    H = vstack((kron(identity(a_cols), B.T), kron(A, identity(b_rows))), format="csr")
    positions = rng.permutation(H.shape[0])
    return V[rng.permutation(V.shape[0])][:, positions].tocsr(), H[positions][:, rng.permutation(H.shape[1])].tocsr()


def mix_columns(H: csr_matrix, rng: np.random.Generator) -> csr_matrix:
    """XOR pairs along a random cycle of columns, using each input twice."""
    n = H.shape[1]
    order = rng.permutation(n)
    output = np.repeat(np.arange(n), 2)
    source = np.column_stack((order, np.roll(order, -1))).ravel()
    mixing = csr_matrix((np.ones(2 * n, dtype=np.uint8), (source, output)), shape=(n, n))
    return _binary(H @ mixing[:, rng.permutation(n)])


def spectral_degeneracy_audit(A: csr_matrix, k_sv: int = 40) -> dict:
    """Measure adjacent gap ratios and near ties in the leading centered spectrum."""
    matrix = A.astype(float)
    m, n = matrix.shape
    average = np.asarray(matrix.mean(axis=0)).ravel()

    def matvec(v: np.ndarray) -> np.ndarray:
        v = v.ravel()
        return matrix @ v - average @ v

    def rmatvec(u: np.ndarray) -> np.ndarray:
        u = u.ravel()
        return matrix.T @ u - average * u.sum()

    operator = LinearOperator(matrix.shape, matvec=matvec, rmatvec=rmatvec, dtype=np.float64)
    count = min(k_sv, m - 1, n - 1)
    if count < 3:
        raise ValueError("Need at least three singular values for a gap-ratio audit")
    start = np.random.default_rng(0).standard_normal(min(m, n))
    singular = np.sort(svds(operator, k=count, v0=start, tol=1e-9, return_singular_vectors=False))[::-1]
    gaps = -np.diff(singular)
    largest = np.maximum(gaps[:-1], gaps[1:])
    ratios = np.divide(np.minimum(gaps[:-1], gaps[1:]), largest, out=np.zeros_like(largest), where=largest > 1e-12)
    return {"mean_gap_ratio": float(ratios.mean()), "near_duplicate_gaps": int(np.count_nonzero(gaps < 1e-4)),
            "numerical_tie_gaps": int(np.count_nonzero(gaps < 1e-10)), "gap_count": len(gaps),
            "singular_values": singular.tolist()}


def _audit_graph(A: csr_matrix, labels: np.ndarray, first: np.ndarray) -> dict:
    d = float(A.nnz / A.shape[0])
    c = float(A.nnz / A.shape[1])
    counts = motif_counts(A)
    try:
        nb = hashimoto_attack(A, labels, first, d=d, c_avg=c, k_eigs=12, which="LR")
    except ArpackNoConvergence:
        nb = {"auroc_nb_all": None, "nb_status": "eigensolver did not converge"}
    return {**laplacian_phi_attack(A, labels, first, d=d, c_avg=c, k_emb=12),
            **nb, **motif_attack(A, labels, counts=counts),
            **cycle8_approx_attack(A, labels, c4_counts=counts[0], c6_counts=counts[2]),
            **kikuchi_order2_attack(A, labels, first, k_eigs=12), **spectral_degeneracy_audit(A)}


def audit_complex(
    name: str, V: csr_matrix, H: csr_matrix, rng: np.random.Generator,
    *, selected_checks: list[int] | None = None,
) -> dict:
    """Compare one planted graph to a configuration control with exact vertex degrees."""
    _assert_complex(V, H)
    H = H.astype(float)
    degrees = np.diff(H.indptr)
    col_degrees = np.bincount(H.indices, minlength=H.shape[1])
    null = sample_degree_matched_biadjacency(degrees, col_degrees, rng).astype(float)
    assert np.array_equal(np.diff(null.indptr), degrees)
    assert np.array_equal(np.bincount(null.indices, minlength=H.shape[1]), col_degrees)
    selected = (rng.choice(V.shape[0], size=4, replace=False)
                if selected_checks is None else np.asarray(selected_checks, dtype=int))
    labels = np.zeros(H.shape[0], dtype=np.uint8)
    first = np.zeros_like(labels)
    first[V.indices[V.indptr[selected[0]]:V.indptr[selected[0] + 1]]] = 1
    for check in selected:
        labels[V.indices[V.indptr[check]:V.indptr[check + 1]]] = 1
    check_incidence = np.bincount(V.indices, minlength=H.shape[0])
    check_sizes = np.diff(V.indptr)
    return {"candidate": name, "m": H.shape[0], "n": H.shape[1], "r": V.shape[0],
            "rank_h": _rank_gf2(H), "rank_v": _rank_gf2(V), "vh_zero": True,
            "row_degrees": [int(degrees.min()), float(degrees.mean()), int(degrees.max())],
            "col_degrees": [int(col_degrees.min()), float(col_degrees.mean()), int(col_degrees.max())],
            "check_incidence": [int(check_incidence.min()), int(check_incidence.max())],
            "check_weights": [int(check_sizes.min()), int(check_sizes.max())],
            "selected_checks": selected.tolist(), "positive_rows": int(labels.sum()),
            "planted": _audit_graph(H, labels, first), "null_control": _audit_graph(null, labels, first)}
