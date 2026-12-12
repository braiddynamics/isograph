"""Two-way Rust and Python ISOG v1/v2, ISGS v1, ISGK v1, and FO-KEM interoperability across all presets."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np
import pytest

from isograph import (
    HARDENED_NOISE_WEIGHT,
    PRESETS,
    RMRSCodec,
    STATIC256_NOISE_WEIGHT,
    STATIC_NOISE_WEIGHT,
    compile_sender_cache,
    decaps,
    decrypt_gf2,
    deserialize_kem_secret_key,
    deserialize_public_key,
    deserialize_secret_key,
    encaps_seeded,
    encrypt_gf2,
    encrypt_seeded_gf2,
    pack_ciphertext,
    serialize_kem_secret_key,
    serialize_public_key,
    serialize_secret_key,
    unpack_ciphertext,
)

ROOT = Path(__file__).resolve().parents[2]
PAYLOAD_16 = b"0123456789abcdef"
PYTHON_PAYLOAD_16 = b"fedcba9876543210"
PAYLOAD_32 = b"0123456789abcdef0123456789ABCDEF"
PYTHON_PAYLOAD_32 = b"fedcba9876543210FEDCBA9876543210"

RUN_PRESETS = (
    ("ephemeral", 702_236, 23_191, 44, 1, HARDENED_NOISE_WEIGHT, PAYLOAD_16, PYTHON_PAYLOAD_16),
    ("static", 915_770, 29_516, 56, 1, STATIC_NOISE_WEIGHT, PAYLOAD_16, PYTHON_PAYLOAD_16),
    ("static256", 3_887_449, 110_683, 60, 2, STATIC256_NOISE_WEIGHT, PAYLOAD_32, PYTHON_PAYLOAD_32),
)


@pytest.mark.interop
@pytest.mark.parametrize(
    ("name", "pk_len", "ct_len", "n_out", "blocks", "noise", "rust_payload", "py_payload"),
    RUN_PRESETS,
    ids=[row[0] for row in RUN_PRESETS],
)
def test_rust_python_interop(
    name: str,
    pk_len: int,
    ct_len: int,
    n_out: int,
    blocks: int,
    noise: float,
    rust_payload: bytes,
    py_payload: bytes,
    tmp_path: Path,
) -> None:
    env = os.environ.copy()
    cargo_bin = Path.home() / ".cargo" / "bin"
    env["PATH"] = str(cargo_bin) + os.pathsep + env.get("PATH", "")
    _run_preset(env, tmp_path, name, pk_len, ct_len, n_out, blocks, noise, rust_payload, py_payload)


def main() -> None:
    env = os.environ.copy()
    cargo_bin = Path.home() / ".cargo" / "bin"
    env["PATH"] = str(cargo_bin) + os.pathsep + env.get("PATH", "")
    for name, pk_len, ct_len, n_out, blocks, noise, rust_payload, py_payload in RUN_PRESETS:
        with tempfile.TemporaryDirectory(prefix=f"isograph-interop-{name}-") as tmp:
            _run_preset(env, Path(tmp), name, pk_len, ct_len, n_out, blocks, noise, rust_payload, py_payload)


def _run_preset(
    env, out: Path, name: str, pk_len: int, ct_len: int, n_out: int, blocks: int,
    noise: float, expected_payload: bytes, py_payload: bytes,
) -> None:
    _cargo(env, "generate", name, str(out))
    pk_bytes = (out / "pk.bin").read_bytes()
    if len(pk_bytes) != pk_len:
        raise SystemExit(f"{name} pk.bin is {len(pk_bytes)} bytes, expected {pk_len}")
    pk = deserialize_public_key(pk_bytes)
    if serialize_public_key(pk) != pk_bytes:
        raise SystemExit(f"{name} Python reserialization differs from Rust pk.bin")

    # Verify ISGS v1 SK bit-exact round-trip
    sk_bytes = (out / "sk.bin").read_bytes()
    sk_dec = deserialize_secret_key(sk_bytes)
    if serialize_secret_key(sk_dec["n"], sk_dec["m"], sk_dec["k"], sk_dec["L"], sk_dec["V_rows"]) != sk_bytes:
        raise SystemExit(f"{name} Python ISGS v1 reserialization differs from Rust sk.bin")

    # Verify ISGK v1 KEM SK bit-exact round-trip + FO-KEM encaps/decaps bit-exact parity
    kem_sk_bytes = (out / "kem_sk.bin").read_bytes()
    kem_sk = deserialize_kem_secret_key(kem_sk_bytes)
    from isograph.kem import derive_keygen_seeds
    assert kem_sk["z"] == derive_keygen_seeds(bytes([101])*32, kem_sk["preset_id"])[1]
    re_kem_sk = serialize_kem_secret_key(
        kem_sk["preset_id"],
        kem_sk["z"],
        kem_sk["pk_hash"],
        serialize_public_key(kem_sk["pk"]),
        serialize_secret_key(
            kem_sk["sk"]["n"], kem_sk["sk"]["m"], kem_sk["sk"]["k"], kem_sk["sk"]["L"], kem_sk["sk"]["V_rows"]
        ),
    )
    if re_kem_sk != kem_sk_bytes:
        raise SystemExit(f"{name} Python ISGK v1 reserialization differs from Rust kem_sk.bin")

    v_rows = np.frombuffer((out / "sk_v_rows.bin").read_bytes(), dtype="<u4").reshape(pk["L"], -1)
    codec = RMRSCodec(n_out, erasure_radius=7, blocks=blocks)
    cache = compile_sender_cache(pk)
    _assert_identities(pk, v_rows, codec, cache)

    rust_ct = (out / "rust_ct.bin").read_bytes()
    payload = (out / "payload.bin").read_bytes()
    if len(rust_ct) != ct_len or payload != expected_payload:
        raise SystemExit(f"{name} unexpected Rust ciphertext or payload")

    # Bit-exact deterministic PKE encryption match (Python encrypt_seeded_gf2 == Rust rust_ct.bin)
    py_det_ct = encrypt_seeded_gf2(payload, pk, noise, bytes([42]) * 32, sender_cache=cache)
    if py_det_ct != rust_ct:
        raise SystemExit(f"{name} Python encrypt_seeded_gf2 differs from Rust rust_ct.bin")

    # Bit-exact FO-KEM encaps/decaps match against Rust kem_ct.bin / kem_ss.bin
    rust_kem_ct = (out / "kem_ct.bin").read_bytes()
    rust_kem_ss = (out / "kem_ss.bin").read_bytes()
    kem_cache = compile_sender_cache(kem_sk["pk"])
    py_kem_ct, py_kem_ss = encaps_seeded(kem_sk["pk"], payload, sender_cache=kem_cache)
    if py_kem_ct != rust_kem_ct or py_kem_ss != rust_kem_ss:
        raise SystemExit(f"{name} Python FO-KEM encaps differs from Rust")
    if decaps(rust_kem_ct, kem_sk, sender_cache=kem_cache) != rust_kem_ss:
        raise SystemExit(f"{name} Python FO-KEM decaps differs from Rust shared secret")

    recovered, corrections = decrypt_gf2(
        unpack_ciphertext(rust_ct, pk["m"]),
        {"V_rows": v_rows},
        codec.nsym,
        codec=codec,
    )
    if recovered != expected_payload:
        raise SystemExit(f"{name} Python decrypt recovered {recovered!r}")
    print(f"{name} rust->python payload={recovered.decode()} corrections={corrections}")

    cold = encrypt_gf2(
        py_payload, pk, codec.nsym, noise, np.random.default_rng(7), codec=codec,
    )
    cached = encrypt_gf2(
        py_payload, pk, codec.nsym, noise, np.random.default_rng(7),
        codec=codec, sender_cache=cache,
    )
    if cold.tobytes() != cached.tobytes():
        raise SystemExit(f"{name} Python cold and cached ciphertexts differ")
    py_ct = pack_ciphertext(cold)
    if len(py_ct) != ct_len:
        raise SystemExit(f"{name} packed Python ciphertext is {len(py_ct)} bytes")
    (out / "py_ct.bin").write_bytes(py_ct)
    stdout = _cargo(env, "decrypt", name, str(out / "sk_v_rows.bin"), str(out / "py_ct.bin"))
    hex_payload, corr = stdout.strip().split()
    if bytes.fromhex(hex_payload) != py_payload:
        raise SystemExit(f"{name} Rust decrypt recovered {hex_payload}")
    print(f"{name} python->rust payload={py_payload.decode()} corrections={corr}")
    print(
        f"{name} pk={len(pk_bytes)} sk={len(sk_bytes)} kem_sk={len(kem_sk_bytes)} "
        f"ct={len(rust_ct)} bit_exact_pke=ok bit_exact_kem=ok identities=ok"
    )


def _assert_identities(pk: dict, v_rows: np.ndarray, codec: RMRSCodec, cache: np.ndarray) -> None:
    touched = pk["H_cols"][v_rows].reshape(v_rows.shape[0], -1)
    parity = np.zeros(pk["n"], dtype=np.uint8)
    for block in touched:
        np.bitwise_xor.at(parity, block, np.uint8(1))
        if parity.any():
            raise SystemExit("V @ H != 0 (mod 2)")
        parity.fill(0)
    projected = np.bitwise_xor.reduce(cache[v_rows], axis=1)
    generator = codec.generator_matrix()
    if not np.array_equal(projected, generator):
        raise SystemExit("V @ cache != G_ECC (mod 2)")


def _cargo(env: dict, *args: str) -> str:
    proc = subprocess.run(
        [
            "cargo", "run", "--release", "--manifest-path", "rust/Cargo.toml",
            "--features", "hazmat", "--example", "interop", "--", *args,
        ],
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        raise SystemExit(proc.returncode)
    return proc.stdout


if __name__ == "__main__":
    main()
