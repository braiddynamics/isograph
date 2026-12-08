import math

import pytest

from isograph.sizing.dual_lpn import dual_lpn_dimensions
from isograph.sizing.dumer import bsc_sphere_packing_failure
from isograph.sizing.packing import elias_fano_packed_sizes
from isograph.sizing.peeling import peeling_isd_bitops, peeling_modes_bitops
from isograph.sizing.sparse_h import sparse_h_isd_estimate
from isograph.codecs.rm_rs import RMRSCodec, majority_ber, rep_rm_rs_failure


def test_elias_fano_padded_budget():
    n, m, d, length = 28230, 112920, 3, 1280
    sizes = elias_fano_packed_sizes(n, m, d, length)
    assert m * 2**24 < math.comb(n, d) <= m * 2**25
    assert sizes["h_ef_bytes"] == (27 * m + 7) // 8 + 16
    assert sizes["h_ef_bytes"] < sizes["h_flat_bytes"]
    assert sizes["pk_ef_bytes"] == sizes["h_ef_bytes"] + sizes["u_bytes"]
    assert sizes["shake_encrypt_mib"] == m * length / (8 * 1024**2)


@pytest.mark.parametrize("p", [0.0, 0.04, 0.15, 0.42, 0.5, 1.0])
def test_majority_ber(p):
    assert majority_ber(p, 1) == p
    assert majority_ber(p, 3) == pytest.approx(3 * p**2 - 2 * p**3)
    for rep in (1, 3, 5, 7, 9):
        assert majority_ber(0.5, rep) == 0.5


def test_repeated_rm_rs_combines_independent_block_failures_in_the_tail():
    p = majority_ber(0.25, 3)
    single = RMRSCodec(48, erasure_radius=7).failure_probability(p)
    assert rep_rm_rs_failure(0.25, 3, 48) == single
    for payload in (256, 512):
        expected = -math.expm1((payload // 128) * math.log1p(-single))
        assert rep_rm_rs_failure(0.25, 3, 48, payload_bits=payload) == pytest.approx(expected, rel=1e-14, abs=0)


def test_sphere_packing_partial_shell():
    p = 0.2
    # Two decision slots cover weight zero and one of the two weight-one words.
    assert bsc_sphere_packing_failure(2, 1, p) == pytest.approx(p)
    assert bsc_sphere_packing_failure(25, 5, 0.5) == pytest.approx(1 - 2**-5)


def test_peeling_modes_separated():
    n, m, d, k, L, d_msg = 65_000, 260_000, 3, 112, 1408, 128
    modes = peeling_modes_bitops(n, m, d, k, L, d_msg)
    a = modes["mode_A_multi_target"]
    b = modes["mode_B_single_target"]
    assert a["mode"] == "A"
    assert b["mode"] == "B"
    assert a["dim_ker"] == a["m_peeled"] - a["n_peeled"]
    assert b["dim_ker"] == b["m_peeled"] - b["n_peeled"] - d_msg
    # Mode A cannot subtract block-specific equations
    with pytest.raises(ValueError):
        peeling_isd_bitops(n, m, d, k, L, extra_eqs=128, mode="A")


def test_sparse_h_isd_estimate_ordering():
    est = sparse_h_isd_estimate(65_000, 260_000, 128, 360)
    assert est["log2_amortized_swap_per_iter"] < est["log2_sparse_h_opt_per_iter"]
    assert est["log2_sparse_h_opt_per_iter"] < est["log2_sparse_h_schur_per_iter"]
    assert est["log2_sparse_h_schur_per_iter"] < est["log2_m4ri_bitops_per_iter"]
    assert est["la_reduction_opt_vs_m4ri_bit1_bits"] > 0.0
    assert est["fixed_sparse_h_opt_ge"] < est["fixed_dense_ge"]


def test_dual_lpn_dimensions_formulas():
    d = dual_lpn_dimensions(0.11, 1408, 151, two_overlaps=True)
    assert d["overlaps"] == 2
    assert d["m_samples"] == 2 * d["n"]
    assert d["actual_projected_ber"] <= 0.11
    sq = d["square"]
    assert sq["a"] == sq["b"] == math.isqrt(1408 - 1) + 1
    assert sq["pk_bytes"] == 32 + (2 * d["n"] * sq["a"] + 7) // 8
    assert sq["ct_bytes"] == (d["n"] * sq["b"] + sq["a"] * sq["b"] + 7) // 8
    asym = d["asymmetric"]
    assert asym["a"] == (1408 + 3) // 4 and asym["b"] == 4
