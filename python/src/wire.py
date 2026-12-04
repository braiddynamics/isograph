"""ISOG v1 Elias–Fano public-key and ciphertext bytes."""

import struct

import numpy as np


def binom3(x: int) -> int:
    """`C(x, 3)`, or 0 when `x < 3`."""
    if x < 3:
        return 0
    return x * (x - 1) * (x - 2) // 6


def binom2(x: int) -> int:
    """`C(x, 2)`, or 0 when `x < 2`."""
    if x < 2:
        return 0
    return x * (x - 1) // 2


def lex_rank(n: int, row) -> int:
    """Lexicographic combinadic rank of one strict triple."""
    c0, c1, c2 = (int(value) for value in row)
    if not (0 <= c0 < c1 < c2 < n):
        raise ValueError("triple is not strictly inside 0..n")
    dual = binom3(n - 1 - c0) + binom2(n - 1 - c1) + (n - 1 - c2)
    return binom3(n) - 1 - dual


def lex_unrank(n: int, rank: int):
    """Inverse of `lex_rank`."""
    universe = binom3(n)
    if not 0 <= rank < universe:
        raise ValueError("RankOutOfRange")
    return lex_unrank_many(n, np.array([rank], dtype=np.uint64))[0]


def encode_ef_graph(n: int, h_cols) -> bytes:
    """Pack sorted combinadic ranks into a fixed Elias–Fano byte string."""
    rows = np.asarray(h_cols, dtype=np.uint16)
    if rows.ndim != 2 or rows.shape[1] != 3:
        raise ValueError("BadHeader")
    m = rows.shape[0]
    universe, low_bits, low_bytes, upper_bits, upper_bytes = _ef_layout(n, m)
    ranks = _lex_ranks(n, rows)
    if m > 1 and np.any(ranks[1:] < ranks[:-1]):
        raise ValueError("unsorted")
    low = _pack_low(ranks, low_bits, low_bytes)
    pos = (ranks >> np.uint64(low_bits)) + np.arange(m, dtype=np.uint64)
    if int(pos.max()) >= upper_bits:
        raise ValueError("RankOutOfRange")
    upper = np.zeros(upper_bytes, dtype=np.uint8)
    if upper_bytes:
        byte_index = (pos // np.uint64(8)).astype(np.int64)
        bit_index = (pos % np.uint64(8)).astype(np.uint8)
        np.bitwise_or.at(upper, byte_index, np.left_shift(np.uint8(1), bit_index))
    return low.tobytes() + upper.tobytes()


def decode_ef_graph(n: int, m: int, data: bytes) -> np.ndarray:
    """Invert `encode_ef_graph`."""
    universe, low_bits, low_bytes, upper_bits, upper_bytes = _ef_layout(n, m)
    if len(data) != low_bytes + upper_bytes:
        raise ValueError("BadLength")
    raw = np.frombuffer(data, dtype=np.uint8)
    low = raw[:low_bytes]
    upper = raw[low_bytes:]
    if not _padding_clear(low, m * low_bits) or not _padding_clear(upper, upper_bits):
        raise ValueError("BadPadding")
    if upper_bytes == 0:
        ones = np.zeros(0, dtype=np.int64)
    else:
        bits = np.unpackbits(upper, bitorder="little", count=upper_bits)
        ones = np.flatnonzero(bits)
    if ones.size != m:
        raise ValueError("BadPopcount")
    hi = ones.astype(np.uint64) - np.arange(m, dtype=np.uint64)
    max_hi = np.uint64((universe - 1) >> low_bits)
    if np.any(hi > max_hi):
        raise ValueError("RankOutOfRange")
    lows = _unpack_low(low, m, low_bits)
    ranks = (hi << np.uint64(low_bits)) | lows
    if np.any(ranks >= np.uint64(universe)):
        raise ValueError("RankOutOfRange")
    return lex_unrank_many(n, ranks)


def serialize_public_key(pk: dict) -> bytes:
    """Encode an `ISOG` v1 public key."""
    n = int(pk["n"])
    m = int(pk["m"])
    length = int(pk["L"])
    d1 = int(pk["d1"])
    seed = bytes(pk["r_seed"])
    factor = np.asarray(pk["P_tilde"], dtype=np.uint8)
    rows = np.asarray(pk["H_cols"])
    if len(seed) != 32 or factor.shape != (2 * length, 128) or rows.shape != (m, 3):
        raise ValueError("BadHeader")
    if d1 != 6 or not 0 < length <= 0xFFFF:
        raise ValueError("BadHeader")
    header = b"ISOG" + struct.pack("<BBHII", 1, d1, length, n, m)
    packed = np.packbits(factor, axis=1, bitorder="big")[:, ::-1]
    return header + seed + packed.tobytes() + encode_ef_graph(n, rows)


def deserialize_public_key(data: bytes) -> dict:
    """Invert `serialize_public_key` into a sparse-factored public-key dict."""
    if len(data) < 16:
        raise ValueError("BadLength")
    if data[:4] != b"ISOG":
        raise ValueError("BadMagic")
    if data[4] != 1:
        raise ValueError("BadVersion")
    d1, length, n, m = struct.unpack_from("<BHII", data, 5)
    if d1 != 6 or length == 0:
        raise ValueError("BadHeader")
    try:
        graph_len = _ef_graph_len(n, m)
    except ValueError as exc:
        raise ValueError("BadHeader") from exc
    factor_bytes = 2 * length * 16
    total = 16 + 32 + factor_bytes + graph_len
    if len(data) != total:
        raise ValueError("BadLength")
    seed = data[16:48]
    factor_raw = np.frombuffer(data[48:48 + factor_bytes], dtype=np.uint8).reshape(2 * length, 16)
    factor = np.unpackbits(factor_raw[:, ::-1], axis=1, bitorder="big")
    rows = decode_ef_graph(n, m, data[48 + factor_bytes:])
    return {
        "injection_mode": "sparse_factored",
        "H_cols": rows.astype(np.int32, copy=False),
        "r_seed": seed,
        "P_tilde": factor,
        "n": n,
        "m": m,
        "d": 3,
        "L": length,
        "d1": d1,
        "U": None,
    }


def pack_ciphertext(ct: np.ndarray) -> bytes:
    """Pack ciphertext bits LSB-first."""
    bits = np.asarray(ct, dtype=np.uint8).ravel()
    if np.any(bits > 1):
        raise ValueError("BadHeader")
    return np.packbits(bits, bitorder="little").tobytes()


def unpack_ciphertext(data: bytes, m: int) -> np.ndarray:
    """Invert `pack_ciphertext`."""
    if len(data) != (m + 7) // 8:
        raise ValueError("BadLength")
    raw = np.frombuffer(data, dtype=np.uint8)
    bits = np.unpackbits(raw, bitorder="little")
    if bits[m:].any():
        raise ValueError("BadPadding")
    return bits[:m].copy()


def lex_unrank_many(n: int, ranks: np.ndarray) -> np.ndarray:
    """Unrank many combinadic indices. `ranks` are `uint64` and each is `< C(n, 3)`."""
    universe = binom3(n)
    dual = np.uint64(universe - 1) - np.asarray(ranks, dtype=np.uint64)
    width = np.uint64(n)
    a = _largest_at_most(np.uint64(2), width - np.uint64(1), dual, _binom3_vec)
    c0 = width - np.uint64(1) - a
    rem1 = dual - _binom3_vec(a)
    b = _largest_at_most(np.uint64(1), a - np.uint64(1), rem1, _binom2_vec)
    c1 = width - np.uint64(1) - b
    rem2 = rem1 - _binom2_vec(b)
    c2 = width - np.uint64(1) - rem2
    return np.stack((c0, c1, c2), axis=1).astype(np.uint16)


def _binom3_vec(x: np.ndarray) -> np.ndarray:
    x = np.asarray(x, dtype=np.uint64)
    out = np.zeros(x.shape, dtype=np.uint64)
    mask = x >= 3
    y = x[mask]
    out[mask] = y * (y - np.uint64(1)) * (y - np.uint64(2)) // np.uint64(6)
    return out


def _binom2_vec(x: np.ndarray) -> np.ndarray:
    x = np.asarray(x, dtype=np.uint64)
    out = np.zeros(x.shape, dtype=np.uint64)
    mask = x >= 2
    y = x[mask]
    out[mask] = y * (y - np.uint64(1)) // np.uint64(2)
    return out


def _lex_ranks(n: int, rows: np.ndarray) -> np.ndarray:
    c0 = rows[:, 0].astype(np.uint64)
    c1 = rows[:, 1].astype(np.uint64)
    c2 = rows[:, 2].astype(np.uint64)
    if np.any(c0 >= c1) or np.any(c1 >= c2) or np.any(c2 >= n):
        raise ValueError("triple is not strictly inside 0..n")
    width = np.uint64(n)
    dual = _binom3_vec(width - np.uint64(1) - c0)
    dual += _binom2_vec(width - np.uint64(1) - c1)
    dual += width - np.uint64(1) - c2
    return np.uint64(binom3(n) - 1) - dual


def _largest_at_most(lo: np.uint64, hi: np.uint64, target: np.ndarray, comb) -> np.ndarray:
    lo = np.broadcast_to(lo, target.shape).copy()
    hi = np.broadcast_to(np.asarray(hi, dtype=np.uint64), target.shape).copy()
    while np.any(lo < hi):
        mid = lo + (hi - lo + np.uint64(1)) // np.uint64(2)
        ok = comb(mid) <= target
        lo = np.where(ok, mid, lo)
        hi = np.where(ok, hi, mid - np.uint64(1))
    return lo


def _ef_layout(n: int, m: int):
    if not 3 <= n <= 65535 or m <= 0:
        raise ValueError("BadHeader")
    universe = binom3(n)
    low_bits = 0 if universe <= m else (universe // m).bit_length() - 1
    low_bytes = (m * low_bits + 7) // 8
    upper_bits = ((universe - 1) >> low_bits) + m + 1
    upper_bytes = (upper_bits + 7) // 8
    return universe, low_bits, low_bytes, upper_bits, upper_bytes


def _ef_graph_len(n: int, m: int) -> int:
    _, _, low_bytes, _, upper_bytes = _ef_layout(n, m)
    return low_bytes + upper_bytes


def _pack_low(ranks: np.ndarray, low_bits: int, low_bytes: int) -> np.ndarray:
    if low_bits == 0:
        return np.zeros(0, dtype=np.uint8)
    shifts = np.arange(low_bits, dtype=np.uint64)
    bits = ((ranks[:, None] >> shifts) & np.uint64(1)).astype(np.uint8).ravel()
    packed = np.packbits(bits, bitorder="little")
    if packed.size != low_bytes:
        raise ValueError("BadLength")
    return packed


def _unpack_low(low: np.ndarray, m: int, low_bits: int) -> np.ndarray:
    if low_bits == 0:
        return np.zeros(m, dtype=np.uint64)
    bits = np.unpackbits(low, bitorder="little", count=m * low_bits)
    weights = np.uint64(1) << np.arange(low_bits, dtype=np.uint64)
    return (bits.reshape(m, low_bits).astype(np.uint64) * weights).sum(axis=1)


def _padding_clear(buf: np.ndarray, used_bits: int) -> bool:
    if buf.size != (used_bits + 7) // 8:
        return False
    if used_bits % 8 == 0:
        return True
    return not bool(np.unpackbits(buf, bitorder="little")[used_bits:].any())
