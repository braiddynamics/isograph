"""Shortened extended Golay inner code with an outer Reed–Solomon code."""

from dataclasses import dataclass
from itertools import combinations

import numpy as np
from reedsolo import ReedSolomonError

from .rs import _rs_failure, rs_decode, rs_encode

PAYLOAD_BYTES = 16
INNER_BITS = 20
_SYNDROME_BITS = 12
_SYNDROME_COUNT = 1 << _SYNDROME_BITS
_SYNDROME_WEIGHTS = 1 << np.arange(_SYNDROME_BITS, dtype=np.uint16)

_paley = np.ones((12, 12), dtype=np.uint8)
_paley[0, 0] = 0
_offsets = np.arange(11)[None, :] - np.arange(11)[:, None]
_paley[1:, 1:] = np.isin(_offsets % 11, [0, 2, 6, 7, 8, 10])
_parity = _paley[1:9]
G_20_8 = np.column_stack((np.eye(8, dtype=np.uint8), _parity))
CODEBOOK = (np.unpackbits(np.arange(256, dtype=np.uint8)[:, None], axis=1) @ G_20_8) & 1
assert int(CODEBOOK[1:].sum(axis=1).min()) == 8


def _build_leaders() -> tuple[np.ndarray, np.ndarray]:
    """Pick one minimum-weight error per syndrome with a fixed, translation-invariant tie rule."""
    checks = np.vstack((_parity, np.eye(_SYNDROME_BITS, dtype=np.uint8)))
    syndromes = [int(value) for value in checks @ _SYNDROME_WEIGHTS]
    data_masks = [1 << (7 - col) if col < 8 else 0 for col in range(INNER_BITS)]
    leaders = np.zeros(_SYNDROME_COUNT, dtype=np.uint8)
    weights = np.full(_SYNDROME_COUNT, -1, dtype=np.int8)
    remaining = _SYNDROME_COUNT
    for weight in range(INNER_BITS + 1):
        for positions in combinations(range(INNER_BITS), weight):
            syndrome = 0
            data_mask = 0
            for col in positions:
                syndrome ^= syndromes[col]
                data_mask ^= data_masks[col]
            if weights[syndrome] == -1:
                leaders[syndrome] = data_mask
                weights[syndrome] = weight
                remaining -= 1
                if remaining == 0:
                    return leaders, weights
    raise AssertionError("Incomplete Golay syndrome table")


_LEADER_DATA, _LEADER_WEIGHTS = _build_leaders()
_LEADERS_BY_WEIGHT = np.bincount(_LEADER_WEIGHTS)


def golay_encode_bytes(data: bytes) -> np.ndarray:
    return CODEBOOK[np.frombuffer(data, dtype=np.uint8)].ravel()


def golay_ml_decode_bits(bits: np.ndarray) -> bytes:
    blocks = np.asarray(bits, dtype=np.uint8).reshape(-1, INNER_BITS)
    data = blocks[:, :8]
    check_bits = ((data @ _parity) & 1) ^ blocks[:, 8:]
    syndromes = check_bits @ _SYNDROME_WEIGHTS
    return (np.packbits(data, axis=1).ravel() ^ _LEADER_DATA[syndromes]).tobytes()


def golay_symbol_error_rate(bit_error_rate: float) -> float:
    """Exact BSC error probability, counting non-leader errors by weight."""
    from math import comb, fsum

    return fsum(
        (comb(INNER_BITS, weight) - leaders) * bit_error_rate**weight
        * (1.0 - bit_error_rate)**(INNER_BITS - weight)
        for weight, leaders in enumerate(np.pad(_LEADERS_BY_WEIGHT, (0, INNER_BITS + 1 - len(_LEADERS_BY_WEIGHT))))
    )


def encode_payload(msg_bytes: bytes, nsym: int) -> np.ndarray:
    return golay_encode_bytes(rs_encode(msg_bytes, nsym))


def decode_payload(bits: np.ndarray, nsym: int) -> tuple[bytes | None, int]:
    try:
        return rs_decode(golay_ml_decode_bits(bits), nsym)
    except ReedSolomonError:
        return None, -1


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
