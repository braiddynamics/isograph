"""RM(1,5)–RS and CRC-aided Polar experimental payload codecs."""

import binascii
import math
from dataclasses import dataclass
from functools import lru_cache

import numpy as np
from reedsolo import ReedSolomonError

from .coding_gf2 import decode_payload, encode_payload, golay_symbol_error_rate
from .rs import rs_decode, rs_encode

PAYLOAD_BYTES = 16
RM_BITS = 32
RM_PAYLOAD_SYMBOLS = 22
POLAR_BITS = 1024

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


def _rs_failure(n_out: int, nsym: int, symbol_error: float) -> float:
    return math.fsum(math.comb(n_out, j) * symbol_error**j * (1 - symbol_error)**(n_out - j)
                     for j in range(nsym // 2 + 1, n_out + 1))


@dataclass(frozen=True)
class GolayRSCodec:
    n_out: int

    @property
    def nsym(self) -> int:
        return self.n_out - PAYLOAD_BYTES

    @property
    def block_bits(self) -> int:
        return self.n_out * 20

    @property
    def name(self) -> str:
        return f"Golay-RS({self.n_out},16)"

    def encode(self, payload: bytes) -> np.ndarray:
        return encode_payload(payload, self.nsym)

    def decode(self, bits: np.ndarray) -> tuple[bytes | None, int]:
        return decode_payload(bits, self.nsym)

    def failure_probability(self, ber: float) -> float:
        return _rs_failure(self.n_out, self.nsym, golay_symbol_error_rate(ber))


@dataclass(frozen=True)
class RMRSCodec:
    n_out: int
    erasure_radius: int | None = None

    def __post_init__(self) -> None:
        if not RM_PAYLOAD_SYMBOLS < self.n_out <= 63:
            raise ValueError("GF(64) RS length must be between 23 and 63")
        if self.erasure_radius is not None and self.erasure_radius not in (5, 6, 7):
            raise ValueError("Expected a radius of 5, 6, or 7")

    @property
    def nsym(self) -> int:
        return self.n_out - RM_PAYLOAD_SYMBOLS

    @property
    def block_bits(self) -> int:
        return self.n_out * RM_BITS

    @property
    def name(self) -> str:
        name = f"RM(1,5)-RS({self.n_out},22)"
        return name if self.erasure_radius is None else f"{name} R={self.erasure_radius}"

    def encode(self, payload: bytes) -> np.ndarray:
        if len(payload) != PAYLOAD_BYTES:
            raise ValueError("Expected a 16-byte payload")
        bits = np.unpackbits(np.frombuffer(payload, dtype=np.uint8))
        grouped = np.pad(bits, (0, 4)).reshape(RM_PAYLOAD_SYMBOLS, 6)
        symbols = np.packbits(grouped, axis=1).ravel() >> 2
        rs_encoded = rs_encode(symbols.tobytes(), self.nsym, c_exp=6, prim=0x43)
        return _RM_CODEBOOK[np.frombuffer(rs_encoded, dtype=np.uint8)].ravel()

    def generator_matrix(self) -> np.ndarray:
        """Return the cached, read-only binary payload-to-codeword map."""
        return _rmrs_generator(self.n_out)

    def decode(self, bits: np.ndarray) -> tuple[bytes | None, int]:
        if np.asarray(bits).size != self.block_bits:
            raise ValueError("Unexpected RM–RS block length")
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

    def failure_probability(self, ber: float) -> float:
        if self.erasure_radius is None:
            return _rs_failure(self.n_out, self.nsym, rm_symbol_error_rate(ber))
        ok, erased, wrong = rm_bounded_erasure_probs(ber, self.erasure_radius)
        n = self.n_out
        return math.fsum(
            math.comb(n, a) * math.comb(n - a, b) * wrong**a * erased**b * ok**(n - a - b)
            for a in range(n + 1)
            for b in range(max(0, self.nsym + 1 - 2 * a), n - a + 1)
        )


@lru_cache
def _rmrs_generator(n_out: int) -> np.ndarray:
    codec = RMRSCodec(n_out)
    basis = np.packbits(np.eye(8 * PAYLOAD_BYTES, dtype=np.uint8), axis=1)
    assert not np.any(codec.encode(bytes(PAYLOAD_BYTES)))
    matrix = np.column_stack([codec.encode(row.tobytes()) for row in basis])
    return np.frombuffer(matrix.tobytes(), dtype=np.uint8).reshape(matrix.shape)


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


def _polar_transform(bits: np.ndarray) -> np.ndarray:
    output = bits.copy()
    length = output.shape[-1]
    width = 1
    while width < length:
        groups = output.reshape(-1, length // (2 * width), 2, width)
        groups[:, :, 0] ^= groups[:, :, 1]
        width *= 2
    return output


_CRC_TABLE = np.array([binascii.crc_hqx(bytes([i]), 0) for i in range(256)], dtype=np.uint16)


def _crc16(payloads: np.ndarray) -> np.ndarray:
    crc = np.full(payloads.shape[:-1], 0xFFFF, dtype=np.uint16)
    for byte in np.moveaxis(payloads, -1, 0):
        crc = (crc << 8) ^ _CRC_TABLE[(crc >> 8) ^ byte]
    return crc


class PolarSCLCodec:
    """N=1024, K=144 polar code with CRC-16/CCITT-FALSE and LLR-domain SCL."""

    def __init__(self, design_ber: float = 0.15):
        if not 0 < design_ber < 0.5:
            raise ValueError("Expected a BSC crossover rate in (0, 0.5)")
        z = np.array([2 * math.sqrt(design_ber * (1 - design_ber))])
        while z.size < POLAR_BITS:
            z = np.column_stack((2 * z - z**2, z**2)).ravel()
        self.information = np.sort(np.argsort(z, kind="stable")[:144])
        self.frozen = np.ones(POLAR_BITS, dtype=bool)
        self.frozen[self.information] = False

    def encode_many(self, payloads: np.ndarray) -> np.ndarray:
        payloads = np.asarray(payloads, dtype=np.uint8).reshape(-1, PAYLOAD_BYTES)
        crc = _crc16(payloads)
        with_crc = np.column_stack((payloads, crc >> 8, crc & 255)).astype(np.uint8)
        inputs = np.zeros((len(payloads), POLAR_BITS), dtype=np.uint8)
        inputs[:, self.information] = np.unpackbits(with_crc, axis=1)
        return _polar_transform(inputs)

    def encode(self, payload: bytes) -> np.ndarray:
        if len(payload) != PAYLOAD_BYTES:
            raise ValueError("Expected a 16-byte payload")
        return self.encode_many(np.frombuffer(payload, dtype=np.uint8))[0]

    def decode_many(self, received: np.ndarray, ber: float, list_size: int = 16) -> tuple[np.ndarray, np.ndarray]:
        """Return payload bytes and a CRC-valid mask for a batch of hard decisions."""
        if not 0 <= ber < 0.5 or list_size < 1:
            raise ValueError("Invalid Polar channel BER or list size")
        bits = np.asarray(received, dtype=np.uint8).reshape(-1, POLAR_BITS)
        confidence = math.log((1 - ber) / ber) if ber else 40.0
        llr = (1 - 2 * bits.astype(np.float32)) * confidence
        batch = np.arange(len(bits))[:, None]

        def node(channel: np.ndarray, metrics: np.ndarray, start: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
            width = channel.shape[-1]
            if self.frozen[start:start + width].all():
                cost = np.logaddexp(0, -channel).sum(axis=-1)
                identity = np.broadcast_to(np.arange(channel.shape[1]), metrics.shape)
                return np.zeros(channel.shape, dtype=np.uint8), metrics + cost, identity
            if width == 1:
                value = channel[..., 0]
                candidates = np.stack((metrics + np.logaddexp(0, -value),
                                       metrics + np.logaddexp(0, value)), axis=-1).reshape(len(bits), -1)
                order = np.argsort(candidates, axis=1, kind="stable")[:, :list_size]
                return (order[..., None] & 1).astype(np.uint8), candidates[batch, order], order // 2

            half = width // 2
            a, b = channel[..., :half], channel[..., half:]
            # Stable exact box-plus in the LLR domain.
            left_channel = (np.sign(a) * np.sign(b) * np.minimum(np.abs(a), np.abs(b))
                            + np.log1p(np.exp(-np.abs(a + b))) - np.log1p(np.exp(-np.abs(a - b))))
            left, left_metrics, left_parent = node(left_channel, metrics, start)
            right_channel = b[batch, left_parent] + (1 - 2 * left.astype(np.float32)) * a[batch, left_parent]
            right, right_metrics, right_parent = node(right_channel, left_metrics, start + half)
            previous_left = left[batch, right_parent]
            return (np.concatenate((previous_left ^ right, right), axis=2), right_metrics,
                    left_parent[batch, right_parent])

        codewords, metrics, _ = node(llr[:, None, :], np.zeros((len(bits), 1), dtype=np.float32), 0)
        information = _polar_transform(codewords)[..., self.information]
        decoded = np.packbits(information, axis=-1)
        payloads = decoded[..., :PAYLOAD_BYTES]
        stored_crc = (decoded[..., -2].astype(np.uint16) << 8) | decoded[..., -1]
        valid = _crc16(payloads) == stored_crc
        best = np.argmin(np.where(valid, metrics, np.inf), axis=1)
        return payloads[np.arange(len(bits)), best], valid.any(axis=1)

    def decode(self, bits: np.ndarray, ber: float, list_size: int = 16) -> bytes | None:
        payload, valid = self.decode_many(bits, ber, list_size)
        return payload[0].tobytes() if valid[0] else None
