"""CRC-aided Polar payload codec."""

import binascii
import math

import numpy as np

PAYLOAD_BYTES = 16
POLAR_BITS = 1024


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
