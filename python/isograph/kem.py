"""Implicit-rejection Fujisaki–Okamoto KEM parity with Rust `kem.rs`."""

from dataclasses import dataclass
from hashlib import shake_256
import hmac

import numpy as np

from .codecs.rm_rs import RMRSCodec
from .pke import (
    HARDENED_NOISE_WEIGHT,
    STATIC256_NOISE_WEIGHT,
    STATIC_NOISE_WEIGHT,
    decrypt_gf2,
    encrypt_seeded_gf2,
)
from .wire import (
    deserialize_kem_secret_key,
    serialize_kem_secret_key,
    serialize_public_key,
    serialize_secret_key,
    unpack_ciphertext,
)

def derive_keygen_seeds(seed: bytes, preset_id: int) -> tuple[bytes, bytes]:
    """Mirror Rust new_indexed(domain, seed, preset_id)."""
    if len(seed) != 32 or preset_id not in PRESET_BY_ID:
        raise ValueError("BadHeader")
    suffix = seed + preset_id.to_bytes(4, "little")
    return (shake_256(b"Isograph KEM KeyGen PKE v1\x00" + suffix).digest(32),
            shake_256(b"Isograph KEM KeyGen Z v1\x00" + suffix).digest(32))


SHARED_SECRET_BYTES = 32
FO_G_DOMAIN = b"Isograph FO G v1\x00"
FO_H_DOMAIN = b"Isograph FO H v1\x00"
FO_J_DOMAIN = b"Isograph FO J v1\x00"


@dataclass(frozen=True)
class PresetParams:
    id: int
    name: str
    n: int
    m: int
    d: int
    c: int
    k: int
    l: int
    d1: int
    rs_n_out: int
    blocks: int
    payload_bytes: int
    noise_weight: int
    pk_bytes: int
    ct_bytes: int

    def codec(self) -> RMRSCodec:
        return RMRSCodec(self.rs_n_out, erasure_radius=7, blocks=self.blocks)


PRESETS: dict[str, PresetParams] = {
    "ephemeral": PresetParams(
        id=1, name="ephemeral", n=46_382, m=185_528, d=3, c=12, k=112, l=1_408, d1=30,
        rs_n_out=44, blocks=1, payload_bytes=16, noise_weight=HARDENED_NOISE_WEIGHT,
        pk_bytes=702_236, ct_bytes=23_191,
    ),
    "static": PresetParams(
        id=2, name="static", n=59_032, m=236_128, d=3, c=12, k=112, l=1_792, d1=38,
        rs_n_out=56, blocks=1, payload_bytes=16, noise_weight=STATIC_NOISE_WEIGHT,
        pk_bytes=915_770, ct_bytes=29_516,
    ),
    "static256": PresetParams(
        id=3, name="static256", n=221_366, m=885_464, d=3, c=12, k=196, l=3_840, d1=46,
        rs_n_out=60, blocks=2, payload_bytes=32, noise_weight=STATIC256_NOISE_WEIGHT,
        pk_bytes=3_887_449, ct_bytes=110_683,
    ),
}
PRESET_BY_ID: dict[int, PresetParams] = {p.id: p for p in PRESETS.values()}
PRESET_BY_DIMS: dict[tuple[int, int, int, int], PresetParams] = {
    (p.n, p.m, p.l, p.d1): p for p in PRESETS.values()
}


def preset_from_pk(pk: dict) -> PresetParams:
    key = (int(pk["n"]), int(pk["m"]), int(pk["L"]), int(pk["d1"]))
    if key not in PRESET_BY_DIMS:
        raise ValueError("BadHeader")
    preset = PRESET_BY_DIMS[key]
    if int(pk["P_tilde"].shape[1]) != preset.payload_bytes * 8:
        raise ValueError("BadHeader")
    return preset


def encaps_seeded_with_hash(
    pk: dict,
    pk_hash: bytes,
    message: bytes,
    *, sender_cache: np.ndarray | None = None,
) -> tuple[bytes, bytes]:
    preset = preset_from_pk(pk)
    if pk_hash != shake_256(serialize_public_key(pk)).digest(32) or len(message) != preset.payload_bytes:
        raise ValueError("BadHeader")
    squeezed = shake_256(FO_G_DOMAIN + pk_hash + message).digest(64)
    enc_seed, k_bar = squeezed[:32], squeezed[32:]
    ct = encrypt_seeded_gf2(message, pk, preset.noise_weight, enc_seed, sender_cache=sender_cache)
    shared = shake_256(FO_H_DOMAIN + k_bar + ct).digest(SHARED_SECRET_BYTES)
    return ct, shared


def encaps_seeded(
    pk: dict,
    message: bytes,
    *, sender_cache: np.ndarray | None = None,
) -> tuple[bytes, bytes]:
    pk_hash = shake_256(serialize_public_key(pk)).digest(32)
    return encaps_seeded_with_hash(pk, pk_hash, message, sender_cache=sender_cache)


def decaps(
    ciphertext: bytes,
    kem_sk: dict,
    *, sender_cache: np.ndarray | None = None,
) -> bytes:
    preset = PRESET_BY_ID[kem_sk["preset_id"]]
    ss_rej = shake_256(FO_J_DOMAIN + kem_sk["z"] + ciphertext).digest(SHARED_SECRET_BYTES)
    valid = False
    message = bytes(preset.payload_bytes)
    if len(ciphertext) == preset.ct_bytes:
        try:
            ct_bits = unpack_ciphertext(ciphertext, preset.m)
        except ValueError:
            ct_bits = None
        if ct_bits is not None:
            codec = preset.codec()
            decoded, _ = decrypt_gf2(ct_bits, kem_sk["sk"], codec.nsym, codec=codec)
            if decoded is not None:
                valid = True
                message = decoded
    squeezed = shake_256(FO_G_DOMAIN + kem_sk["pk_hash"] + message).digest(64)
    enc_seed, k_bar = squeezed[:32], squeezed[32:]
    if getattr(sender_cache, "digest", None) != kem_sk["pk_hash"]:
        sender_cache = None
    candidate = encrypt_seeded_gf2(message, kem_sk["pk"], preset.noise_weight, enc_seed, sender_cache=sender_cache)
    ss_ok = shake_256(FO_H_DOMAIN + k_bar + ciphertext).digest(SHARED_SECRET_BYTES)
    if valid and hmac.compare_digest(ciphertext, candidate):
        return ss_ok
    return ss_rej


__all__ = [
    "SHARED_SECRET_BYTES",
    "FO_G_DOMAIN",
    "FO_H_DOMAIN",
    "FO_J_DOMAIN",
    "PresetParams",
    "PRESETS",
    "PRESET_BY_ID",
    "PRESET_BY_DIMS",
    "preset_from_pk",
    "encaps_seeded",
    "encaps_seeded_with_hash",
    "decaps",
    "serialize_secret_key",
    "serialize_kem_secret_key",
    "deserialize_kem_secret_key",
]
