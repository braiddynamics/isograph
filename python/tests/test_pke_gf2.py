import numpy as np
import pytest

from isograph import GolayRSCodec, RMRSCodec, decrypt_gf2, encrypt_gf2, keygen_gf2
from isograph.audit.bp_frontier import _linear_candidate
from isograph.coding_gf2 import encode_payload
from isograph.pke_gf2 import expand_R, gf2_inv, public_injection_gf2


@pytest.mark.parametrize("size", (7, 65))
def test_gf2_inverse_across_packed_word_boundary(size):
    rng = np.random.default_rng(31)
    matrix = np.eye(size, dtype=np.uint8)
    for u, v in rng.integers(size, size=(size * 4, 2)):
        if u != v:
            matrix[u] ^= matrix[v]
    assert np.array_equal((matrix @ gf2_inv(matrix)) & 1, np.eye(size, dtype=np.uint8))
    matrix[0] = matrix[1]
    assert gf2_inv(matrix) is None


def test_expand_r_is_reproducible_and_binary():
    seed = bytes(range(32))
    R = expand_R(seed, 23, 7)
    assert R.shape == (23, 7)
    assert set(np.unique(R)) == {0, 1}
    assert np.array_equal(R, expand_R(seed, 23, 7))
    assert not np.array_equal(R, expand_R(bytes(32), 23, 7))


def test_null_control_has_balanced_graph_and_dense_reference_u():
    pk, sk = keygen_gf2(128, 512, 3, 32, 6, mode="null_control", seed=13)
    assert pk["U"].shape == (512, 6)
    assert sk["V_rows"].shape == (6, 32)
    assert np.all(np.diff(pk["H_cols"], axis=1) > 0)
    assert np.array_equal(np.bincount(pk["H_cols"].ravel()), np.full(128, 12))


@pytest.mark.parametrize("girth", (3, 5, 6))
@pytest.mark.parametrize("compressed", (False, True))
def test_keygen_exact_graph_and_injection_identities(girth, compressed):
    pk, sk = keygen_gf2(128, 512, 3, 32, 6, mode="matched_bethe_gf2", min_host_girth=girth,
                       seed=13, compress_u=compressed, batch_host_sampling=True)
    assert (pk["U"] is None) == compressed
    H = np.zeros((512, 128), dtype=np.uint8)
    H[np.arange(512)[:, None], pk["H_cols"]] = 1
    V = np.zeros((6, 512), dtype=np.uint8)
    V[np.arange(6)[:, None], sk["V_rows"]] = 1
    assert not np.any((V @ H) & 1)
    assert np.array_equal((V @ public_injection_gf2(pk)) & 1, np.eye(6, dtype=np.uint8))


def test_paired_dense_and_compressed_raw_noise_agree():
    params = dict(n=256, m=1024, d=3, k=6, L=120, mode="matched_bethe_gf2", seed=202)
    payload, nsym, eta = b"ISOG", 2, 0.012
    expected = encode_payload(payload, nsym)
    keys = [keygen_gf2(**params, compress_u=compressed, batch_host_sampling=True) for compressed in (False, True)]
    assert np.array_equal(keys[0][0]["H_cols"], keys[1][0]["H_cols"])
    assert np.array_equal(keys[0][1]["V_rows"], keys[1][1]["V_rows"])
    outcomes = []
    for pk, sk in keys:
        ciphertext = encrypt_gf2(payload, pk, nsym, eta, np.random.default_rng(303))
        outcomes.append(decrypt_gf2(ciphertext, sk, nsym, expected_bits=expected))
    assert outcomes[0] == outcomes[1]
    assert outcomes[0][0] == payload
    assert outcomes[0][2] > 0


def test_odd_column_parity_guard_in_keygen_and_frontier():
    with pytest.raises(ValueError, match="odd column degrees"):
        keygen_gf2(35_020, 105_060, 3, 80, 1280, mode="matched_bethe_gf2")
    row = _linear_candidate("RM probe", 0.129524, 1280, 3, 128, gauss_model="amortized")
    assert row is not None and row["column_degree"] == 9
    assert row["L"] * row["k"] <= row["m"] - (row["n"] + 2) // 3


@pytest.mark.parametrize("codec", (GolayRSCodec(32), RMRSCodec(40, erasure_radius=7)))
def test_noisy_and_noiseless_pke_with_16_byte_payload(codec):
    n = 2 * codec.block_bits
    pk, sk = keygen_gf2(n, 4 * n, 3, 6, codec.block_bits, mode="matched_bethe_gf2",
                       seed=41, batch_host_sampling=True)
    payload = bytes(range(16))
    expected = codec.encode(payload)
    for eta in (0, 0.006):
        ct = encrypt_gf2(payload, pk, codec.nsym, eta, np.random.default_rng(42), codec=codec)
        decoded, _, ber = decrypt_gf2(ct, sk, codec.nsym, expected, codec=codec)
        assert decoded == payload
        assert (ber == 0) == (eta == 0)
