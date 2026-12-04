"""Two-way Rust and Python ISOG v1 interoperability on one hardened key."""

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


def main() -> None:
    env = os.environ.copy()
    cargo_bin = Path.home() / ".cargo" / "bin"
    env["PATH"] = str(cargo_bin) + os.pathsep + env.get("PATH", "")
    with tempfile.TemporaryDirectory(prefix="isograph-interop-") as tmp:
        out = Path(tmp)
        _cargo(env, "generate", str(out))
        pk_bytes = (out / "pk.bin").read_bytes()
        if len(pk_bytes) != 577_095:
            raise SystemExit(f"pk.bin is {len(pk_bytes)} bytes")
        pk = deserialize_public_key(pk_bytes)
        if serialize_public_key(pk) != pk_bytes:
            raise SystemExit("Python reserialization differs from Rust pk.bin")

        v_rows = np.frombuffer((out / "sk_v_rows.bin").read_bytes(), dtype="<u4").reshape(pk["L"], -1)
        _assert_identities(pk, v_rows)

        rust_ct = (out / "rust_ct.bin").read_bytes()
        payload = (out / "payload.bin").read_bytes()
        if len(rust_ct) != 19_255 or payload != PAYLOAD:
            raise SystemExit("unexpected Rust ciphertext or payload")
        codec = RMRSCodec(40, erasure_radius=7)
        recovered, corrections = decrypt_gf2(
            unpack_ciphertext(rust_ct, pk["m"]),
            {"V_rows": v_rows},
            codec.nsym,
            codec=codec,
        )
        if recovered != PAYLOAD:
            raise SystemExit(f"Python decrypt recovered {recovered!r}")
        print(f"rust->python payload={recovered.decode()} corrections={corrections}")

        cache = compile_sender_cache(pk)
        cold = encrypt_gf2(
            PYTHON_PAYLOAD, pk, codec.nsym, HARDENED_NOISE_RATE, np.random.default_rng(7), codec=codec,
        )
        cached = encrypt_gf2(
            PYTHON_PAYLOAD, pk, codec.nsym, HARDENED_NOISE_RATE, np.random.default_rng(7),
            codec=codec, sender_cache=cache,
        )
        if cold.tobytes() != cached.tobytes():
            raise SystemExit("Python cold and cached ciphertexts differ")
        py_ct = pack_ciphertext(cold)
        if len(py_ct) != 19_255:
            raise SystemExit(f"packed Python ciphertext is {len(py_ct)} bytes")
        (out / "py_ct.bin").write_bytes(py_ct)
        stdout = _cargo(env, "decrypt", str(out / "sk_v_rows.bin"), str(out / "py_ct.bin"))
        hex_payload, corr = stdout.strip().split()
        if bytes.fromhex(hex_payload) != PYTHON_PAYLOAD:
            raise SystemExit(f"Rust decrypt recovered {hex_payload}")
        print(f"python->rust payload={PYTHON_PAYLOAD.decode()} corrections={corr}")
        print(f"pk bytes={len(pk_bytes)} ct bytes={len(rust_ct)} identities=ok")


def _assert_identities(pk: dict, v_rows: np.ndarray) -> None:
    touched = pk["H_cols"][v_rows].reshape(v_rows.shape[0], -1)
    parity = np.zeros(pk["n"], dtype=np.uint8)
    for block in touched:
        np.bitwise_xor.at(parity, block, np.uint8(1))
        if parity.any():
            raise SystemExit("V @ H != 0 (mod 2)")
        parity.fill(0)
    cache = compile_sender_cache(pk)
    projected = np.bitwise_xor.reduce(cache[v_rows], axis=1)
    generator = RMRSCodec(40, erasure_radius=7).generator_matrix()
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
