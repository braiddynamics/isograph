"""RM(1,5)–RS payload codec and exact failure models."""

import math
from dataclasses import dataclass
from functools import lru_cache

import numpy as np
from reedsolo import ReedSolomonError

from .golay import GolayRSCodec
from .rs import _rs_failure, rs_decode, rs_encode

PAYLOAD_BYTES = 16
RM_BITS = 32
RM_PAYLOAD_SYMBOLS = 22

_POINTS = np.arange(RM_BITS, dtype=np.uint8)
_SYMBOLS = np.arange(64, dtype=np.uint8)
_RM_CODEBOOK = (np.bitwise_count(_SYMBOLS[:, None] & _POINTS) & 1) ^ (_SYMBOLS[:, None] >> 5)
_RM_MASKS = np.packbits(_RM_CODEBOOK, axis=1, bitorder="little").view("<u4").ravel()
assert _RM_CODEBOOK[1:].sum(axis=1).min() == 16


def _fwht(values: np.ndarray) -> np.ndarray:
    output = values.copy()
    for width in (1, 2, 4, 8, 16):
        pairs = output.reshape(-1, RM_BITS // (2 * width), 2, width)
        left, right = pairs[:, :, 0].copy(), pairs[:, :, 1].copy()
        pairs[:, :, 0], pairs[:, :, 1] = left + right, left - right
    return output


def _rm_decode_with_distance(bits: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    blocks = np.asarray(bits, dtype=np.uint8).reshape(-1, RM_BITS)
    scores = _fwht(1 - 2 * blocks.astype(np.int16))
    symbols = _POINTS[None, :] + (scores < 0).astype(np.uint8) * RM_BITS
    magnitudes = np.abs(scores)
    received = np.packbits(blocks, axis=1, bitorder="little").view("<u4")
    errors = received ^ _RM_MASKS[symbols]
    tied = magnitudes == magnitudes.max(axis=1, keepdims=True)
    winners = np.argmin(np.where(tied, errors, np.iinfo(np.uint32).max), axis=1)
    return symbols[np.arange(len(blocks)), winners], (RM_BITS - magnitudes.max(axis=1)) // 2


def rm_ml_decode_bits(bits: np.ndarray) -> np.ndarray:
    """Decode 32-bit blocks by Walsh correlation and a coset-stable tie rule."""
    return _rm_decode_with_distance(bits)[0]


@lru_cache(maxsize=1)
def rm_leader_histogram() -> tuple[int, ...]:
    """Enumerate all 2^26 cosets, using zeros at six systematic coordinates."""
    pivots = (0, 1, 2, 4, 8, 16)
    order = (*pivots, *(i for i in range(RM_BITS) if i not in pivots))
    words = np.ascontiguousarray(_RM_CODEBOOK[:32, order])
    packed = np.packbits(words, axis=1, bitorder="little").view("<u4").ravel()
    cosets = 1 << (RM_BITS - 6)
    counts = np.zeros(RM_BITS + 1, dtype=np.int64)
    batch = 1 << 18
    for start in range(0, cosets, batch):
        reps = np.arange(start, min(start + batch, cosets), dtype=np.uint32) << 6
        best = np.full(reps.size, RM_BITS // 2, dtype=np.uint8)
        for leader in packed:
            weight = np.bitwise_count(reps ^ leader)
            # The constant term pairs each codeword with its complement.
            np.minimum(best, np.minimum(weight, RM_BITS - weight), out=best)
        counts += np.bincount(best, minlength=len(counts))
    assert counts.sum() == cosets and counts[0] == 1
    assert all(counts[j] == math.comb(RM_BITS, j) for j in range(8))
    return tuple(int(count) for count in counts)


def rm_symbol_error_rate(ber: float) -> float:
    """Exact BSC ML symbol error by counting non-leader errors of each weight."""
    return math.fsum(
        (math.comb(RM_BITS, weight) - count) * ber**weight * (1 - ber)**(RM_BITS - weight)
        for weight, count in enumerate(rm_leader_histogram())
    )


@lru_cache(maxsize=3)
def _rm_bounded_counts(radius: int) -> tuple[tuple[int, int, int], ...]:
    """Count correct, erased, and wrong patterns at each noise weight."""
    counts = []
    for weight in range(RM_BITS + 1):
        total = math.comb(RM_BITS, weight)
        correct = total if weight <= radius else 0
        wrong = 0
        for distance, multiplicity in ((16, 62), (32, 1)):
            for j in range(max(0, weight - (RM_BITS - distance)), min(distance, weight) + 1):
                if distance + weight - 2 * j <= radius:
                    wrong += multiplicity * math.comb(distance, j) * math.comb(RM_BITS - distance, weight - j)
        erased = total - correct - wrong
        assert erased >= 0
        counts.append((correct, erased, wrong))
    return tuple(counts)


def rm_bounded_erasure_probs(ber: float, radius: int) -> tuple[float, float, float]:
    """Exact BSC probabilities in the order correct, erased, wrong."""
    if radius not in (5, 6, 7) or not 0 <= ber <= 0.5:
        raise ValueError("Expected a radius of 5, 6, or 7 and a BER in [0, 0.5]")
    masses = [ber**w * (1 - ber)**(RM_BITS - w) for w in range(RM_BITS + 1)]
    success, erasure, error = (math.fsum(count * mass for count, mass in zip(category, masses))
                               for category in zip(*_rm_bounded_counts(radius)))
    total = math.fsum((success, erasure, error))
    assert math.isclose(total, 1.0, rel_tol=1e-13)
    # The pattern counts partition the sample space. Remove floating-point drift
    # without subtracting nearly equal probabilities at very low BER.
    return success / total, erasure / total, error / total


@dataclass(frozen=True)
class RMRSCodec:
    n_out: int
    erasure_radius: int | None = None
    blocks: int = 1

    def __post_init__(self) -> None:
        if not RM_PAYLOAD_SYMBOLS < self.n_out <= 63:
            raise ValueError("GF(64) RS length must be between 23 and 63")
        if self.erasure_radius is not None and self.erasure_radius not in (5, 6, 7):
            raise ValueError("Expected a radius of 5, 6, or 7")
        if self.blocks not in (1, 2):
            raise ValueError("Expected 1 or 2 parallel RM-RS blocks")

    @property
    def payload_bytes(self) -> int:
        return PAYLOAD_BYTES * self.blocks

    @property
    def nsym(self) -> int:
        return self.n_out - RM_PAYLOAD_SYMBOLS

    @property
    def block_bits(self) -> int:
        return self.blocks * self.n_out * RM_BITS

    @property
    def name(self) -> str:
        prefix = "" if self.blocks == 1 else f"{self.blocks}x"
        name = f"{prefix}RM(1,5)-RS({self.n_out},22)"
        return name if self.erasure_radius is None else f"{name} R={self.erasure_radius}"

    def _encode_single(self, payload: bytes) -> np.ndarray:
        bits = np.unpackbits(np.frombuffer(payload, dtype=np.uint8))
        grouped = np.pad(bits, (0, 4)).reshape(RM_PAYLOAD_SYMBOLS, 6)
        symbols = np.packbits(grouped, axis=1).ravel() >> 2
        rs_encoded = rs_encode(symbols.tobytes(), self.nsym, c_exp=6, prim=0x43)
        return _RM_CODEBOOK[np.frombuffer(rs_encoded, dtype=np.uint8)].ravel()

    def encode(self, payload: bytes) -> np.ndarray:
        if len(payload) != self.payload_bytes:
            raise ValueError(f"Expected a {self.payload_bytes}-byte payload")
        if self.blocks == 1:
            return self._encode_single(payload)
        return np.concatenate([
            self._encode_single(payload[i * PAYLOAD_BYTES:(i + 1) * PAYLOAD_BYTES])
            for i in range(self.blocks)
        ])

    def generator_matrix(self) -> np.ndarray:
        """Return the cached, read-only binary payload-to-codeword map."""
        return _rmrs_generator(self.n_out, self.blocks)

    def _decode_single(self, bits: np.ndarray) -> tuple[bytes | None, int]:
        symbols, distances = _rm_decode_with_distance(bits)
        erase_pos = None if self.erasure_radius is None else np.flatnonzero(distances > self.erasure_radius).tolist()
        try:
            decoded, corrections = rs_decode(symbols.tobytes(), self.nsym, erase_pos=erase_pos, c_exp=6, prim=0x43)
        except ReedSolomonError:
            return None, -1
        if len(decoded) != RM_PAYLOAD_SYMBOLS:
            return None, -1
        values = np.frombuffer(decoded, dtype=np.uint8)
        if values[-1] & 15:
            return None, -1
        bits = np.unpackbits(values[:, None], axis=1)[:, 2:].ravel()
        return np.packbits(bits[:PAYLOAD_BYTES * 8]).tobytes(), corrections

    def decode(self, bits: np.ndarray) -> tuple[bytes | None, int]:
        arr = np.asarray(bits)
        if arr.size != self.block_bits:
            raise ValueError("Unexpected RM–RS block length")
        if self.blocks == 1:
            return self._decode_single(arr)
        half = self.n_out * RM_BITS
        flat = arr.ravel()
        p0, c0 = self._decode_single(flat[:half])
        p1, c1 = self._decode_single(flat[half:])
        if p0 is None or p1 is None:
            return None, -1
        return p0 + p1, c0 + c1

    def failure_probability(self, ber: float) -> float:
        if self.erasure_radius is None:
            single = _rs_failure(self.n_out, self.nsym, rm_symbol_error_rate(ber))
        else:
            ok, erased, wrong = rm_bounded_erasure_probs(ber, self.erasure_radius)
            n = self.n_out
            single = math.fsum(
                math.comb(n, a) * math.comb(n - a, b) * wrong**a * erased**b * ok**(n - a - b)
                for a in range(n + 1)
                for b in range(max(0, self.nsym + 1 - 2 * a), n - a + 1)
            )
        return single if self.blocks == 1 else single * (2 - single)


@lru_cache
def _rmrs_generator(n_out: int, blocks: int = 1) -> np.ndarray:
    codec = RMRSCodec(n_out)
    basis = np.packbits(np.eye(8 * PAYLOAD_BYTES, dtype=np.uint8), axis=1)
    assert not np.any(codec.encode(bytes(PAYLOAD_BYTES)))
    single = np.column_stack([codec.encode(row.tobytes()) for row in basis])
    if blocks == 1:
        return np.frombuffer(single.tobytes(), dtype=np.uint8).reshape(single.shape)
    rows, cols = single.shape
    dual = np.zeros((rows * blocks, cols * blocks), dtype=np.uint8)
    for b in range(blocks):
        dual[b * rows:(b + 1) * rows, b * cols:(b + 1) * cols] = single
    return np.frombuffer(dual.tobytes(), dtype=np.uint8).reshape(dual.shape)


def majority_ber(p: float, rep: int) -> float:
    """Exact crossover probability after odd-repetition majority decoding."""
    if not 0.0 <= p <= 1.0 or rep < 1 or rep % 2 == 0:
        raise ValueError("Expected a probability and a positive odd repetition count")
    return math.fsum(
        math.comb(rep, j) * p**j * (1 - p)**(rep - j)
        for j in range(rep // 2 + 1, rep + 1)
    )


def rep_rm_rs_failure(
    ber: float, rep: int, n_out: int, radius: int = 7, payload_bits: int = 128,
) -> float:
    """Model failure of independent 128-bit RM–RS blocks after majority decoding."""
    if payload_bits not in (128, 256, 512):
        raise ValueError("Expected a 128-, 256-, or 512-bit payload")
    single = RMRSCodec(n_out, erasure_radius=radius).failure_probability(majority_ber(ber, rep))
    # Expand 1 - (1 - single)**blocks without cancellation in the 2^-40 tail.
    blocks = payload_bits // 128
    return single * math.fsum((1 - single)**j for j in range(blocks))


def ber_at_dfr(codec: GolayRSCodec | RMRSCodec, dfr_bits: int) -> float:
    """Find the largest modeled BSC bit-error rate at the requested DFR."""
    if dfr_bits <= 0:
        raise ValueError("Expected a positive DFR exponent")
    lo, hi = 0.0, 0.5
    for _ in range(46):
        mid = (lo + hi) / 2
        if codec.failure_probability(mid) <= 2.0**-dfr_bits:
            lo = mid
        else:
            hi = mid
    return lo
