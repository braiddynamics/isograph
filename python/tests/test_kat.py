"""Cross-language verification of `kat/isograph_kat_v1.json` against `python/isograph/`."""

import hashlib
import json
import shutil
import subprocess
import tempfile
from pathlib import Path

import pytest

from isograph import (
    PRESETS,
    compile_sender_cache,
    decaps,
    decrypt_gf2,
    deserialize_kem_secret_key,
    deserialize_public_key,
    deserialize_secret_key,
    encaps_seeded,
    encrypt_seeded_gf2,
    serialize_public_key,
    serialize_secret_key,
    unpack_ciphertext,
)
from isograph.sizing.packing import projected_ber
from isograph.wire import _ef_graph_len

ROOT = Path(__file__).resolve().parents[2]
KAT_PATH = ROOT / "kat" / "isograph_kat_v1.json"


def _load_kat() -> dict:
    return json.loads(KAT_PATH.read_text(encoding="utf-8"))


def test_kat_v1_schema_presets_wire_sizes_and_codecs():
    kat = _load_kat()
    assert kat["format"] == "isograph_kat_v1"
    vectors = kat["vectors"]
    assert len(vectors) == 5
    seen_presets = {v["preset"] for v in vectors}
    assert seen_presets == {"ephemeral", "static", "static256"}

    for vec in vectors:
        p = PRESETS[vec["preset"]]
        assert vec["preset_id"] == p.id
        assert (vec["n"], vec["m"], vec["k"], vec["l"]) == (p.n, p.m, p.k, p.l)
        assert vec["payload_bytes"] == p.payload_bytes
        assert vec["noise_weight"] == p.noise_weight

        # Exact wire sizes
        expected_pk = 16 + 32 + 2 * p.l * p.payload_bytes + _ef_graph_len(p.n, p.m)
        expected_sk = 16 + 4 * p.l * p.k
        expected_kem_sk = 76 + expected_pk + expected_sk
        expected_ct = (p.m + 7) // 8
        assert vec["pk_bytes"] == expected_pk == p.pk_bytes
        assert vec["pke_sk_bytes"] == expected_sk
        assert vec["kem_sk_bytes"] == expected_kem_sk
        assert vec["ct_bytes"] == expected_ct == p.ct_bytes

        # Codec round-trip and DFR tier check on the KAT message
        msg = bytes.fromhex(vec["encaps_message_hex"])
        assert len(msg) == p.payload_bytes
        codec = p.codec()
        bits = codec.encode(msg)
        assert bits.size == p.l
        decoded, corr = codec.decode(bits)
        assert decoded == msg and corr == 0
        tier = {1: 40, 2: 64, 3: 128}[p.id]
        # Verify exact tilted fixed-weight DFR bound < 2^-tier
        import math
        from isograph.sizing.dumer import _log_comb
        log_c = _log_comb(p.m, p.noise_weight)
        best_log2 = min(
            math.log2(codec.failure_probability(projected_ber(p.k, r * p.noise_weight / p.m)))
            - (log_c + p.noise_weight * math.log2(r * p.noise_weight / p.m)
               + (p.m - p.noise_weight) * math.log2(1.0 - r * p.noise_weight / p.m))
            for r in (0.65, 0.70, 0.72, 0.75, 0.78)
        )
        assert best_log2 < -tier


def test_kat_v1_bit_exact_against_python_when_cargo_available():
    cargo = shutil.which("cargo")
    if cargo is None:
        pytest.skip("cargo not available in this environment")
    kat = _load_kat()
    for vec in kat["vectors"]:
        p = PRESETS[vec["preset"]]
        seed_bytes = bytes.fromhex(vec["kem_keygen_seed_hex"])
        assert len(set(seed_bytes)) == 1
        seed_byte = seed_bytes[0]
        enc_seed = bytes.fromhex(vec["pke_encrypt_seed_hex"])
        msg = bytes.fromhex(vec["encaps_message_hex"])

        with tempfile.TemporaryDirectory(prefix=f"py-kat-{p.name}-") as tmp:
            out = Path(tmp)
            subprocess.run(
                [
                    cargo, "run", "--release", "--manifest-path", str(ROOT / "rust" / "Cargo.toml"),
                    "--features", "hazmat", "--example", "interop", "--",
                    "kat-dump", p.name, str(seed_byte), str(out),
                ],
                cwd=ROOT,
                check=True,
                capture_output=True,
            )
            pk_bytes = (out / "pk.bin").read_bytes()
            pke_sk_bytes = (out / "pke_sk.bin").read_bytes()
            kem_sk_bytes = (out / "kem_sk.bin").read_bytes()

            assert hashlib.sha256(pk_bytes).hexdigest() == vec["pk_sha256"]
            assert hashlib.sha256(pke_sk_bytes).hexdigest() == vec["pke_sk_sha256"]
            assert hashlib.sha256(kem_sk_bytes).hexdigest() == vec["kem_sk_sha256"]

            pk = deserialize_public_key(pk_bytes)
            assert serialize_public_key(pk) == pk_bytes
            sk = deserialize_secret_key(pke_sk_bytes)
            assert serialize_secret_key(sk["n"], sk["m"], sk["k"], sk["L"], sk["V_rows"]) == pke_sk_bytes
            kem_sk = deserialize_kem_secret_key(kem_sk_bytes)
            assert kem_sk["pk_hash"].hex() == vec["pk_hash_shake256_hex"]

            cache = compile_sender_cache(pk)
            pke_ct = encrypt_seeded_gf2(msg, pk, p.noise_weight, enc_seed, sender_cache=cache)
            assert hashlib.sha256(pke_ct).hexdigest() == vec["pke_ct_sha256"]
            codec = p.codec()
            recovered, _ = decrypt_gf2(unpack_ciphertext(pke_ct, p.m), sk, codec.nsym, codec=codec)
            assert recovered == msg

            kem_ct, ss = encaps_seeded(pk, msg, sender_cache=cache)
            assert hashlib.sha256(kem_ct).hexdigest() == vec["kem_ct_sha256"]
            assert ss.hex() == vec["shared_secret_hex"]
            assert decaps(kem_ct, kem_sk, sender_cache=cache) == ss

            flipped = bytearray(kem_ct)
            flipped[0] ^= 0x01
            assert decaps(bytes(flipped), kem_sk, sender_cache=cache).hex() == vec["flipped_ct_rejected_ss_hex"]
            assert decaps(kem_ct[:-1], kem_sk, sender_cache=cache).hex() == vec["truncated_ct_rejected_ss_hex"]
