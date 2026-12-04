import numpy as np
import pytest

from isograph.diagnostics.holonomy import holonomy_attack
from isograph.archive.complexes import hypergraph_product_complex, partition_cycle_complex
from isograph.archive.gf256 import gf_inv, gf_left_kernel_vector, gf_matvec_dense, gf_mul_scalar


def test_gf256_inverse_and_full_support_left_kernel():
    assert all(gf_mul_scalar(a, gf_inv(a)) == 1 for a in range(1, 256))
    matrix = np.array([[1, 0], [0, 1], [1, 1]], dtype=np.uint8)
    kernel = gf_left_kernel_vector(matrix)
    assert np.all(kernel != 0)
    assert not gf_matvec_dense(matrix.T, kernel).any()


def test_flat_holonomy_localizes_one_four_cycle():
    cols = np.array([[0, 1], [0, 1], [2, 3], [4, 5]])
    values = np.ones_like(cols, dtype=np.uint8)
    scores = holonomy_attack(cols, values, 6, np.array([1, 1, 0, 0]))
    assert scores["auroc_hol4"] == 1
    assert scores["hol4_mean_planted"] == 1
    assert scores["hol4_mean_bg"] == 0


@pytest.mark.parametrize("construct", (partition_cycle_complex, hypergraph_product_complex))
def test_historical_sparse_complexes_have_exact_binary_orthogonality(construct):
    V, H = construct(np.random.default_rng(407))
    assert V.shape[1] == H.shape[0]
    assert not np.any((V.astype(np.int64) @ H.astype(np.int64)).data & 1)
