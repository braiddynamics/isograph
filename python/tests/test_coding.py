from itertools import combinations

import numpy as np
import pytest

from isograph import GolayRSCodec, PolarSCLCodec, RMRSCodec, ber_at_dfr
from isograph.codecs.golay import CODEBOOK, golay_ml_decode_bits
from isograph.codecs.rm_rs import (
    _RM_CODEBOOK, _rm_decode_with_distance, rm_bounded_erasure_probs, rm_ml_decode_bits,
)

PAYLOAD = bytes(range(16))


def test_golay_distance_and_all_correctable_error_patterns():
    assert int(CODEBOOK[1:].sum(axis=1).min()) == 8
    symbol = 173
    for weight in range(4):
        errors = list(combinations(range(20), weight))
        received = np.tile(CODEBOOK[symbol], (len(errors), 1))
        received[np.arange(len(errors))[:, None], np.asarray(errors, dtype=int)] ^= 1
        assert golay_ml_decode_bits(received.ravel()) == bytes([symbol]) * len(errors)


def test_golay_rs_round_trip_with_symbol_errors():
    codec = GolayRSCodec(32)
    encoded = codec.encode(PAYLOAD)
    assert codec.decode(encoded) == (PAYLOAD, 0)
    received = encoded.reshape(-1, 20).copy()
    # XOR by a nonzero codeword creates a wrong decoded symbol without ambiguity.
    received[:codec.nsym // 2] ^= CODEBOOK[1]
    assert codec.decode(received.ravel()) == (PAYLOAD, codec.nsym // 2)


def test_rm_distance_and_walsh_ml():
    assert int(_RM_CODEBOOK[1:].sum(axis=1).min()) == 16
    rng = np.random.default_rng(121)
    symbols = np.arange(64, dtype=np.uint8)
    for weight in range(8):
        received = _RM_CODEBOOK.copy()
        for block in received:
            block[rng.choice(32, size=weight, replace=False)] ^= 1
        nuisance = rm_ml_decode_bits(received)
        assert np.array_equal(nuisance, symbols)


@pytest.mark.parametrize("radius", (5, 6, 7))
def test_rm_erasure_probability_partition(radius):
    assert rm_bounded_erasure_probs(0, radius) == (1, 0, 0)
    assert sum(rm_bounded_erasure_probs(0.15, radius)) == pytest.approx(1)
    correct, erasure, wrong = rm_bounded_erasure_probs(0.5, radius)
    assert wrong == pytest.approx(63 * correct)
    assert erasure == pytest.approx(1 - 64 * correct)


def test_rm_rs_recovers_errors_and_erasures_at_correction_boundary():
    codec = RMRSCodec(40, erasure_radius=7)
    received = codec.encode(PAYLOAD).reshape(-1, 32)
    assert codec.decode(received.ravel()) == (PAYLOAD, 0)
    erasures = codec.nsym - 2
    received[:erasures, :8] ^= 1
    received[erasures] ^= _RM_CODEBOOK[1]
    _, distances = _rm_decode_with_distance(received)
    assert np.flatnonzero(distances > 7).tolist() == list(range(erasures))
    assert codec.decode(received.ravel()) == (PAYLOAD, erasures + 1)
    p = ber_at_dfr(codec, 40)
    assert 0.135 < p < 0.136
    assert codec.failure_probability(p) <= 2**-40


@pytest.mark.parametrize("size", (8, 16))
def test_polar_noiseless_crc_and_corrupted_block_rejection(size):
    codec = PolarSCLCodec()
    encoded = codec.encode(PAYLOAD)
    assert codec.decode(encoded, 0, list_size=size) == PAYLOAD
    rng = np.random.default_rng(13)
    corrupted = encoded.copy()
    corrupted[rng.choice(len(encoded), 512, replace=False)] ^= 1
    assert codec.decode(corrupted, 0.25, list_size=size) is None
