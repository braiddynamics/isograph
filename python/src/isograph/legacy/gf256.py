"""Vectorized GF(256) arithmetic (primitive polynomial 0x11D, matching reedsolo)."""

import numpy as np

GF_EXP = np.zeros(512, dtype=np.uint8)
GF_LOG = np.zeros(256, dtype=np.int16)

_x = 1
for _i in range(255):
    GF_EXP[_i] = _x
    GF_LOG[_x] = _i
    _x <<= 1
    if _x & 0x100:
        _x ^= 0x11D
for _i in range(255, 512):
    GF_EXP[_i] = GF_EXP[_i - 255]


def gf_mul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    res = GF_EXP[GF_LOG[a] + GF_LOG[b]]
    return np.where((a == 0) | (b == 0), np.uint8(0), res)


def gf_mul_scalar(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    return int(GF_EXP[GF_LOG[a] + GF_LOG[b]])


def gf_inv(a: int) -> int:
    if a == 0:
        raise ZeroDivisionError("Zero has no inverse in GF(256)")
    return int(GF_EXP[255 - GF_LOG[a]])


def gf_matvec_dense(M: np.ndarray, vec: np.ndarray) -> np.ndarray:
    """Compute M @ vec over GF(256) for dense M of shape (m, L) and vec of shape (L,)."""
    prods = gf_mul(M, vec[None, :])
    return np.bitwise_xor.reduce(prods, axis=1)


def gf_matvec_sparse(H_cols: np.ndarray, H_vals: np.ndarray, x: np.ndarray) -> np.ndarray:
    """Compute H @ x over GF(256) for d-left-regular sparse H."""
    gathered = x[H_cols]
    prods = gf_mul(H_vals, gathered)
    return np.bitwise_xor.reduce(prods, axis=1)


def gf_left_kernel_vector(M: np.ndarray) -> np.ndarray | None:
    """
    Find a full-support vector v in (GF(256)*)^k such that v^T M = 0,
    where M has shape (k, k-1). Returns None if rank < k-1 or any v_i == 0.
    """
    k, p = M.shape
    assert p == k - 1
    A = M.T.copy()
    pivot_cols = []
    row = 0

    for col in range(k):
        if row >= p:
            break
        piv = next((r for r in range(row, p) if A[r, col] != 0), None)
        if piv is None:
            continue
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        A[row] = gf_mul(A[row], np.uint8(gf_inv(int(A[row, col]))))
        for r in range(p):
            if r != row and A[r, col] != 0:
                A[r] ^= gf_mul(A[row], np.uint8(A[r, col]))
        pivot_cols.append(col)
        row += 1

    if len(pivot_cols) != k - 1:
        return None

    free_col = (set(range(k)) - set(pivot_cols)).pop()
    v = np.zeros(k, dtype=np.uint8)
    v[free_col] = 1
    for r, pc in enumerate(pivot_cols):
        v[pc] = A[r, free_col]
    return None if np.any(v == 0) else v