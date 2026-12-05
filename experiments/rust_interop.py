"""Two-way Rust and Python ISOG v1 interoperability on both presets."""

import os
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np

from isograph import (
    HARDENED_NOISE_RATE,
    RMRSCodec,
    compile_sender_cache,
    decrypt_gf2,
    deserialize_public_key,
    encrypt_gf2,
    pack_ciphertext,
    serialize_public_key,
    unpack_ciphertext,
)

ROOT = Path(__file__).resolve().parents[1]
PAYLOAD = b"0123456789abcdef"
PYTHON_PAYLOAD = b"fedcba9876543210"
PRESETS = (
    ("ephemeral", 577_095, 19_255, 40, HARDENED_NOISE_RATE),
    ("static", 692_598, 22_747, 48, 0.0015633),
)


def main() -> None:
    env = os.environ.copy()
    cargo_bin = Path.home() / ".cargo" / "bin"
    env["PATH"] = str(cargo_bin) + os.pathsep + env.get("PATH", "")
    for name, pk_len, ct_len, n_out, noise in PRESETS:
        with tempfile.TemporaryDirectory(prefix=f"isograph-interop-{name}-") as tmp:
            _run_preset(env, Path(tmp), name, pk_len, ct_len, n_out, noise)


def _run_preset(env, out: Path, name: str, pk_len: int, ct_len: int, n_out: int, noise: float) -> None:
    _cargo(env, "generate", name, str(out))
    pk_bytes = (out / "pk.bin").read_bytes()
    if len(pk_bytes) != pk_len:
        raise SystemExit(f"{name} pk.bin is {len(pk_bytes)} bytes")
    pk = deserialize_public_key(pk_bytes)
    if serialize_public_key(pk) != pk_bytes:
        raise SystemExit(f"{name} Python reserialization differs from Rust pk.bin")

    v_rows = np.frombuffer((out / "sk_v_rows.bin").read_bytes(), dtype="<u4").reshape(pk["L"], -1)
    codec = RMRSCodec(n_out, erasure_radius=7)
    _assert_identities(pk, v_rows, codec)

    rust_ct = (out / "rust_ct.bin").read_bytes()
    payload = (out / "payload.bin").read_bytes()
    if len(rust_ct) != ct_len or payload != PAYLOAD:
        raise SystemExit(f"{name} unexpected Rust ciphertext or payload")
    recovered, corrections = decrypt_gf2(
        unpack_ciphertext(rust_ct, pk["m"]),
        {"V_rows": v_rows},
        codec.nsym,
        codec=codec,
    )
    if recovered != PAYLOAD:
        raise SystemExit(f"{name} Python decrypt recovered {recovered!r}")
    print(f"{name} rust->python payload={recovered.decode()} corrections={corrections}")

    cache = compile_sender_cache(pk)
    cold = encrypt_gf2(
        PYTHON_PAYLOAD, pk, codec.nsym, noise, np.random.default_rng(7), codec=codec,
    )
    cached = encrypt_gf2(
        PYTHON_PAYLOAD, pk, codec.nsym, noise, np.random.default_rng(7),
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
    if bytes.fromhex(hex_payload) != PYTHON_PAYLOAD:
        raise SystemExit(f"{name} Rust decrypt recovered {hex_payload}")
    print(f"{name} python->rust payload={PYTHON_PAYLOAD.decode()} corrections={corr}")
    print(f"{name} pk bytes={len(pk_bytes)} ct bytes={len(rust_ct)} identities=ok")


def _assert_identities(pk: dict, v_rows: np.ndarray, codec: RMRSCodec) -> None:
    touched = pk["H_cols"][v_rows].reshape(v_rows.shape[0], -1)
    parity = np.zeros(pk["n"], dtype=np.uint8)
    for block in touched:
        np.bitwise_xor.at(parity, block, np.uint8(1))
        if parity.any():
            raise SystemExit("V @ H != 0 (mod 2)")
        parity.fill(0)
    cache = compile_sender_cache(pk)
    projected = np.bitwise_xor.reduce(cache[v_rows], axis=1)
    generator = codec.generator_matrix()
    if not np.array_equal(projected, generator):
        raise SystemExit("V @ cache != G_ECC (mod 2)")


def _cargo(env: dict, *args: str) -> str:
    proc = subprocess.run(
        ["cargo", "run", "--release", "--manifest-path", "rust/Cargo.toml", "--example", "interop", "--", *args],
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
