"""Generate and cross-verify frozen 3-preset KAT vectors in `kat/isograph_kat_v1.json`."""

import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

from isograph import (  # noqa: E402
    PRESETS,
    compile_sender_cache,
    decaps,
    deserialize_kem_secret_key,
    deserialize_public_key,
    deserialize_secret_key,
    encaps_seeded,
    encrypt_seeded_gf2,
    serialize_public_key,
    serialize_secret_key,
)

VECTORS_SPEC = (
    ("ephemeral", 101),
    ("ephemeral", 102),
    ("static", 101),
    ("static", 102),
    ("static256", 101),
)


def _sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _cargo_kat_dump(env: dict[str, str], preset: str, seed_byte: int, out: Path) -> None:
    proc = subprocess.run(
        [
            "cargo", "run", "--release", "--manifest-path", "rust/Cargo.toml",
            "--features", "hazmat", "--example", "interop", "--",
            "kat-dump", preset, str(seed_byte), str(out),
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


def main() -> None:
    env = os.environ.copy()
    cargo_bin = Path.home() / ".cargo" / "bin"
    env["PATH"] = str(cargo_bin) + os.pathsep + env.get("PATH", "")

    vectors = []
    for preset_name, seed_byte in VECTORS_SPEC:
        p = PRESETS[preset_name]
        with tempfile.TemporaryDirectory(prefix=f"isograph-kat-{preset_name}-{seed_byte}-") as tmp:
            out = Path(tmp)
            _cargo_kat_dump(env, preset_name, seed_byte, out)

            kem_seed = (out / "kem_seed.bin").read_bytes()
            enc_seed = (out / "enc_seed.bin").read_bytes()
            message = (out / "message.bin").read_bytes()
            pk_bytes = (out / "pk.bin").read_bytes()
            pke_sk_bytes = (out / "pke_sk.bin").read_bytes()
            kem_sk_bytes = (out / "kem_sk.bin").read_bytes()
            pke_ct = (out / "pke_ct.bin").read_bytes()
            kem_ct = (out / "kem_ct.bin").read_bytes()
            pk_hash = (out / "pk_hash.bin").read_bytes()
            shared_secret = (out / "shared_secret.bin").read_bytes()
            flipped_ss = (out / "flipped_ss.bin").read_bytes()
            truncated_ss = (out / "truncated_ss.bin").read_bytes()

            # Cross-verify bit-exact parity in Python before freezing the KAT
            pk = deserialize_public_key(pk_bytes)
            assert serialize_public_key(pk) == pk_bytes
            sk = deserialize_secret_key(pke_sk_bytes)
            assert serialize_secret_key(sk["n"], sk["m"], sk["k"], sk["L"], sk["V_rows"]) == pke_sk_bytes
            kem_sk = deserialize_kem_secret_key(kem_sk_bytes)
            from isograph.kem import derive_keygen_seeds
            assert kem_sk["z"] == derive_keygen_seeds(kem_seed, p.id)[1]
            assert kem_sk["pk_hash"] == pk_hash

            cache = compile_sender_cache(pk)
            assert encrypt_seeded_gf2(message, pk, p.noise_weight, enc_seed, sender_cache=cache) == pke_ct
            py_kem_ct, py_ss = encaps_seeded(pk, message, sender_cache=cache)
            assert py_kem_ct == kem_ct and py_ss == shared_secret
            assert decaps(kem_ct, kem_sk, sender_cache=cache) == shared_secret
            flipped = bytearray(kem_ct)
            flipped[0] ^= 0x01
            assert decaps(bytes(flipped), kem_sk, sender_cache=cache) == flipped_ss
            assert decaps(kem_ct[:-1], kem_sk, sender_cache=cache) == truncated_ss

            vectors.append({
                "preset": p.name,
                "preset_id": p.id,
                "n": p.n,
                "m": p.m,
                "k": p.k,
                "l": p.l,
                "payload_bytes": p.payload_bytes,
                "noise_weight": p.noise_weight,
                "kem_keygen_seed_hex": kem_seed.hex(),
                "pke_encrypt_seed_hex": enc_seed.hex(),
                "encaps_message_hex": message.hex(),
                "pk_bytes": len(pk_bytes),
                "pke_sk_bytes": len(pke_sk_bytes),
                "kem_sk_bytes": len(kem_sk_bytes),
                "ct_bytes": len(kem_ct),
                "pk_hash_shake256_hex": pk_hash.hex(),
                "shared_secret_hex": shared_secret.hex(),
                "flipped_ct_rejected_ss_hex": flipped_ss.hex(),
                "truncated_ct_rejected_ss_hex": truncated_ss.hex(),
                "pk_sha256": _sha256_hex(pk_bytes),
                "pke_sk_sha256": _sha256_hex(pke_sk_bytes),
                "kem_sk_sha256": _sha256_hex(kem_sk_bytes),
                "pke_ct_sha256": _sha256_hex(pke_ct),
                "kem_ct_sha256": _sha256_hex(kem_ct),
            })
            print(f"verified KAT vector: {p.name} seed={seed_byte}")

    kat_dir = ROOT / "kat"
    kat_dir.mkdir(exist_ok=True)
    kat_path = kat_dir / "isograph_kat_v1.json"
    kat_path.write_text(json.dumps({"format": "isograph_kat_v1", "vectors": vectors}, indent=2) + "\n", encoding="utf-8")
    print(f"wrote {kat_path} ({kat_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
