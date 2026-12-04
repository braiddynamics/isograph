import math

import pytest

from isograph.audit.dumer_isd import bsc_sphere_packing_failure
from isograph.audit.sizing import elias_fano_packed_sizes
from isograph.coding_highnoise import RMRSCodec, majority_ber, rep_rm_rs_failure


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
