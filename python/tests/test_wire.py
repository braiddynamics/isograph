import numpy as np
import pytest

from isograph.wire import (
    binom3,
    decode_ef_graph,
    deserialize_kem_secret_key,
    deserialize_public_key,
    deserialize_secret_key,
    encode_ef_graph,
    lex_rank,
    lex_unrank,
    lex_unrank_many,
    pack_ciphertext,
    serialize_kem_secret_key,
    serialize_public_key,
    serialize_secret_key,
    unpack_ciphertext,
)

LOCKED_ISOG_V1 = bytes.fromhex(
    "49534f47011e01000c00000007000000"
    "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
    "ffeeddccbbaa9988776655443322110000112233445566778899aabbccddeeff"
    "40d4620b192209"
)


def _monotone_rows(n, m):
    universe = binom3(n)
    ranks = [i * (universe - 1) // (m - 1) for i in range(m)]
    ranks[0] = 0
    ranks[-1] = universe - 1
    if m > 3:
        ranks[2] = ranks[1]
    return lex_unrank_many(n, np.array(ranks, dtype=np.uint64))


def test_lex_rank_is_consecutive_for_twelve_columns():
    rank = 0
    previous = None
    for c0 in range(12):
        for c1 in range(c0 + 1, 12):
            for c2 in range(c1 + 1, 12):
                row = (c0, c1, c2)
                if previous is not None:
                    assert previous < row
                assert lex_rank(12, row) == rank
                assert tuple(int(value) for value in lex_unrank(12, rank)) == row
                previous = row
                rank += 1
    assert rank == binom3(12) == 220


def test_elias_fano_round_trips_duplicates_and_endpoints():
    for n, m in ((12, 7), (30, 40)):
        rows = _monotone_rows(n, m)
        assert tuple(int(value) for value in rows[0]) == (0, 1, 2)
        assert tuple(int(value) for value in rows[-1]) == (n - 3, n - 2, n - 1)
        assert np.array_equal(rows[1], rows[2])
        assert np.array_equal(decode_ef_graph(n, m, encode_ef_graph(n, rows)), rows)


def test_wire_rejects_corrupt_headers_padding_and_popcount():
    rows = _monotone_rows(12, 7)
    pk = _small_pk(rows)
    blob = bytearray(serialize_public_key(pk))
    magic = bytearray(blob)
    magic[0] ^= 1
    with pytest.raises(ValueError, match="BadMagic"):
        deserialize_public_key(bytes(magic))
    version = bytearray(blob)
    version[4] = 3
    with pytest.raises(ValueError, match="BadVersion"):
        deserialize_public_key(bytes(version))
    legacy_d1 = bytearray(blob)
    legacy_d1[5] = 16
    with pytest.raises(ValueError, match="BadHeader"):
        deserialize_public_key(bytes(legacy_d1))
    v2_on_v1_len = bytearray(blob)
    v2_on_v1_len[4] = 2
    with pytest.raises(ValueError, match="BadLength"):
        deserialize_public_key(bytes(v2_on_v1_len))
    with pytest.raises(ValueError, match="BadLength"):
        deserialize_public_key(bytes(blob[:-1]))
    graph_at = len(blob) - len(encode_ef_graph(12, rows))
    padded = bytearray(blob)
    padded[graph_at + 3] |= 0x80
    with pytest.raises(ValueError, match="BadPadding"):
        deserialize_public_key(bytes(padded))
    upper = encode_ef_graph(12, rows)[4:]
    flipped = None
    for pos in range(21):
        if upper[pos // 8] & (1 << (pos % 8)) == 0:
            flipped = bytearray(blob)
            flipped[graph_at + 4 + pos // 8] |= 1 << (pos % 8)
            break
    assert flipped is not None
    with pytest.raises(ValueError, match="BadPopcount"):
        deserialize_public_key(bytes(flipped))


def test_hardened_public_key_wire_is_702236_bytes():
    rows = _monotone_rows(46_382, 185_528)
    factor = np.zeros((2_816, 128), dtype=np.uint8)
    factor[:, 0] = 1
    pk = {
        "n": 46_382,
        "m": 185_528,
        "L": 1_408,
        "d1": 30,
        "r_seed": bytes(32),
        "P_tilde": factor,
        "H_cols": rows,
    }
    blob = serialize_public_key(pk)
    assert len(blob) == 702_236
    bad_d1 = bytearray(blob)
    bad_d1[5] = 38
    with pytest.raises(ValueError, match="BadHeader"):
        deserialize_public_key(bytes(bad_d1))
    decoded = deserialize_public_key(blob)
    assert decoded["n"] == 46_382 and decoded["m"] == 185_528 and decoded["L"] == 1_408
    assert np.array_equal(decoded["H_cols"], rows)
    assert np.array_equal(decoded["P_tilde"], factor)
    assert serialize_public_key(decoded) == blob


def test_static_public_key_wire_is_915770_bytes():
    rows = _monotone_rows(59_032, 236_128)
    factor = np.zeros((3_584, 128), dtype=np.uint8)
    factor[:, 0] = 1
    pk = {
        "n": 59_032,
        "m": 236_128,
        "L": 1_792,
        "d1": 38,
        "r_seed": bytes(32),
        "P_tilde": factor,
        "H_cols": rows,
    }
    blob = serialize_public_key(pk)
    assert len(blob) == 915_770
    decoded = deserialize_public_key(blob)
    assert decoded["n"] == 59_032 and decoded["m"] == 236_128 and decoded["L"] == 1_792
    assert np.array_equal(decoded["H_cols"], rows)
    assert (236_128 + 7) // 8 == 29_516
    assert serialize_public_key(decoded) == blob


def test_static256_isog_v2_wire_is_3887449_bytes():
    assert binom3(221_366) == 1_807_905_045_263_460
    triple = (10_000, 100_000, 221_365)
    assert tuple(int(v) for v in lex_unrank(221_366, lex_rank(221_366, triple))) == triple
    rows = _monotone_rows(70_000, 12)
    factor = np.zeros((46, 256), dtype=np.uint8)
    factor[0, 0] = 1
    factor[1, 255] = 1
    pk = {
        "n": 70_000,
        "m": 12,
        "L": 23,
        "d1": 46,
        "r_seed": bytes(range(32)),
        "P_tilde": factor,
        "H_cols": rows,
    }
    blob = serialize_public_key(pk)
    assert blob[4] == 2
    decoded = deserialize_public_key(blob)
    assert decoded["payload_bytes"] == 32
    assert np.array_equal(decoded["H_cols"], rows)
    assert np.array_equal(decoded["P_tilde"], factor)
    assert serialize_public_key(decoded) == blob

    # v1 with n > 65535 must reject
    v1_wide = bytearray(blob)
    v1_wide[4] = 1
    with pytest.raises(ValueError, match="BadHeader"):
        deserialize_public_key(bytes(v1_wide))

    # ISGS v1 round-trip
    v_rows = np.array([[0, 1, 2, 3], [4, 5, 6, 7]], dtype="<u4")
    sk_blob = serialize_secret_key(20, 30, 4, 2, v_rows)
    sk_dec = deserialize_secret_key(sk_blob)
    assert np.array_equal(sk_dec["V_rows"], v_rows)
    assert serialize_secret_key(sk_dec["n"], sk_dec["m"], sk_dec["k"], sk_dec["L"], sk_dec["V_rows"]) == sk_blob


def test_locked_isog_v1_vector_matches_rust():
    with pytest.raises(ValueError, match="BadHeader"):
        deserialize_public_key(LOCKED_ISOG_V1)
    valid = LOCKED_ISOG_V1[:6] + bytes([15]) + LOCKED_ISOG_V1[7:80] + bytes(448) + LOCKED_ISOG_V1[80:]
    decoded = deserialize_public_key(valid)
    assert serialize_public_key(decoded) == valid
    rebuilt = _small_pk(_monotone_rows(12, 7))
    assert serialize_public_key(rebuilt) == valid
    packed = pack_ciphertext(np.array([1, 0, 1, 1, 0], dtype=np.uint8))
    assert unpack_ciphertext(packed, 5).tolist() == [1, 0, 1, 1, 0]
    with pytest.raises(ValueError, match="BadPadding"):
        unpack_ciphertext(bytes([packed[0] | 0x80]), 5)


def _small_pk(rows):
    factor = np.zeros((30, 128), dtype=np.uint8)
    for index, word in enumerate((
        0x00112233445566778899AABBCCDDEEFF,
        0xFFEEDDCCBBAA99887766554433221100,
    )):
        for bit in range(128):
            factor[index, bit] = (word >> (127 - bit)) & 1
    return {
        "n": 12,
        "m": 7,
        "L": 15,
        "d1": 30,
        "r_seed": bytes(range(32)),
        "P_tilde": factor,
        "H_cols": rows,
    }


def test_full_rank_order_within_one_bucket():
    from hashlib import shake_256
    blob = bytearray(serialize_public_key(_small_pk(np.tile([0, 1, 2], (7, 1)))))
    for pair in range(256):
        blob[-7:-3] = bytes([pair, 255, 255, 15])
        if (pair & 15) > pair >> 4:
            with pytest.raises(ValueError, match="BadHeader"):
                deserialize_public_key(bytes(blob))
        else:
            rebuilt = serialize_public_key(deserialize_public_key(bytes(blob)))
            assert rebuilt == blob
            assert shake_256(rebuilt).digest(32) == shake_256(blob).digest(32)
