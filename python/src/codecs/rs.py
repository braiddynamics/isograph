"""Serialize reedsolo operations that share module-global field tables."""

import math
from threading import Lock

from reedsolo import RSCodec

_FIELD_LOCK = Lock()


def rs_encode(payload: bytes, nsym: int, **field: int) -> bytes:
    with _FIELD_LOCK:
        return bytes(RSCodec(nsym=nsym, **field).encode(payload))


def rs_decode(symbols: bytes, nsym: int, *, erase_pos: list[int] | None = None, **field: int) -> tuple[bytes, int]:
    with _FIELD_LOCK:
        decoded, _, err_pos = RSCodec(nsym=nsym, **field).decode(symbols, erase_pos=erase_pos)
        return bytes(decoded), len(err_pos)


def _rs_failure(n_out: int, nsym: int, symbol_error: float) -> float:
    return math.fsum(math.comb(n_out, j) * symbol_error**j * (1 - symbol_error)**(n_out - j)
                     for j in range(nsym // 2 + 1, n_out + 1))
