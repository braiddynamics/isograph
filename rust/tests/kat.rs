//! Known-Answer Test (KAT) verification against `kat/isograph_kat_v1.json`.
//!
//! Zero external crates: includes a minimal FIPS 180-4 SHA-256 and flat-JSON parser.

use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;

use isograph::kem::{decaps, encaps_seeded, keygen_kem_seeded, KemSecretKey};
use isograph::pke::{compile_sender_cache, decrypt, encrypt_seeded, PublicKey, SecretKey};
use isograph::Preset;

#[test]
fn kat_v1_vectors_match_rust_exactly() {
    let kat_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("kat")
        .join("isograph_kat_v1.json");
    let raw = fs::read_to_string(&kat_path).expect("read kat/isograph_kat_v1.json");
    let vectors = parse_kat_vectors(&raw);
    assert_eq!(vectors.len(), 5, "expected 5 KAT vectors across 3 presets");

    for vec in &vectors {
        let preset: Preset = vec["preset"].parse().expect("valid preset");
        let params = preset.params();
        assert_eq!(vec["preset_id"].parse::<u8>().unwrap(), params.id);
        assert_eq!(vec["n"].parse::<usize>().unwrap(), params.n);
        assert_eq!(vec["m"].parse::<usize>().unwrap(), params.m);
        assert_eq!(vec["k"].parse::<usize>().unwrap(), params.k);
        assert_eq!(vec["l"].parse::<usize>().unwrap(), params.l);
        assert_eq!(
            vec["payload_bytes"].parse::<usize>().unwrap(),
            params.payload_bytes
        );
        assert_eq!(
            vec["noise_weight"].parse::<usize>().unwrap(),
            params.noise_weight
        );

        let kem_seed: [u8; 32] = from_hex(&vec["kem_keygen_seed_hex"]).try_into().unwrap();
        let enc_seed: [u8; 32] = from_hex(&vec["pke_encrypt_seed_hex"]).try_into().unwrap();
        let message = from_hex(&vec["encaps_message_hex"]);
        assert_eq!(message.len(), params.payload_bytes);

        let (pk, kem_sk) = keygen_kem_seeded(preset, &kem_seed);
        let mut z = [0; 32];
        isograph::xof::XofRng::new_indexed(
            isograph::kem::KEM_KEYGEN_Z_DOMAIN,
            &kem_seed,
            params.id.into(),
        )
        .fill_bytes(&mut z);
        assert_eq!(kem_sk.z, z);
        let pk_bytes = pk.to_bytes();
        let pke_sk_bytes = kem_sk.sk.to_bytes();
        let kem_sk_bytes = kem_sk.to_bytes();

        // Exact byte lengths
        assert_eq!(pk_bytes.len(), vec["pk_bytes"].parse::<usize>().unwrap());
        assert_eq!(
            pke_sk_bytes.len(),
            vec["pke_sk_bytes"].parse::<usize>().unwrap()
        );
        assert_eq!(
            kem_sk_bytes.len(),
            vec["kem_sk_bytes"].parse::<usize>().unwrap()
        );

        // Wire round-trips
        assert_eq!(PublicKey::from_bytes(&pk_bytes).expect("ISOG"), pk);
        assert_eq!(
            SecretKey::from_bytes(&pke_sk_bytes).expect("ISGS"),
            kem_sk.sk
        );
        assert_eq!(
            KemSecretKey::from_bytes(&kem_sk_bytes).expect("ISGK"),
            kem_sk
        );

        // SHA-256 and SHAKE-256 digests
        assert_eq!(hex_lower(&kem_sk.pk_hash), vec["pk_hash_shake256_hex"]);
        assert_eq!(hex_lower(&sha256(&pk_bytes)), vec["pk_sha256"]);
        assert_eq!(hex_lower(&sha256(&pke_sk_bytes)), vec["pke_sk_sha256"]);
        assert_eq!(hex_lower(&sha256(&kem_sk_bytes)), vec["kem_sk_sha256"]);

        // PKE cold vs cached equivalence + decrypt
        let cache = compile_sender_cache(&pk);
        let pke_ct_cold = encrypt_seeded(&message, &pk, params.noise_weight, &enc_seed, None);
        let pke_ct_cached =
            encrypt_seeded(&message, &pk, params.noise_weight, &enc_seed, Some(&cache));
        assert_eq!(pke_ct_cold, pke_ct_cached);
        assert_eq!(pke_ct_cold.len(), vec["ct_bytes"].parse::<usize>().unwrap());
        assert_eq!(hex_lower(&sha256(&pke_ct_cold)), vec["pke_ct_sha256"]);
        assert_eq!(
            decrypt(&pke_ct_cold, &kem_sk.sk).expect("decrypt").0,
            message
        );

        // FO-KEM cold vs cached equivalence + decaps
        let (kem_ct_cold, ss_cold) = encaps_seeded(&pk, &message, None).expect("cold encaps");
        let (kem_ct_cached, ss_cached) =
            encaps_seeded(&pk, &message, Some(&cache)).expect("cached encaps");
        assert_eq!(kem_ct_cold, kem_ct_cached);
        assert_eq!(ss_cold, ss_cached);
        assert_eq!(hex_lower(&sha256(&kem_ct_cold)), vec["kem_ct_sha256"]);
        assert_eq!(hex_lower(&ss_cold), vec["shared_secret_hex"]);
        assert_eq!(decaps(&kem_ct_cold, &kem_sk, None), ss_cold);
        assert_eq!(decaps(&kem_ct_cold, &kem_sk, Some(&cache)), ss_cold);

        // Implicit rejection on flipped bit 0 of byte 0 and truncated ciphertext
        let mut flipped = kem_ct_cold.clone();
        flipped[0] ^= 0x01;
        let flipped_ss = decaps(&flipped, &kem_sk, Some(&cache));
        assert_eq!(hex_lower(&flipped_ss), vec["flipped_ct_rejected_ss_hex"]);
        assert_ne!(flipped_ss, ss_cold);

        let truncated = &kem_ct_cold[..kem_ct_cold.len() - 1];
        let truncated_ss = decaps(truncated, &kem_sk, Some(&cache));
        assert_eq!(
            hex_lower(&truncated_ss),
            vec["truncated_ct_rejected_ss_hex"]
        );
        assert_ne!(truncated_ss, ss_cold);
    }
}

/// Minimal flat-JSON parser for `{"format": ..., "vectors": [ { ... }, ... ]}`.
fn parse_kat_vectors(text: &str) -> Vec<HashMap<String, String>> {
    let start = text.find("\"vectors\"").expect("vectors key");
    let array_start = text[start..].find('[').expect("array start") + start + 1;
    let body = &text[array_start..];
    let mut out = Vec::new();
    let mut rest = body;
    while let Some(obj_start) = rest.find('{') {
        let after = &rest[obj_start + 1..];
        let obj_end = after.find('}').expect("object end");
        let obj = &after[..obj_end];
        let mut map = HashMap::new();
        for line in obj.lines() {
            let line = line.trim().trim_end_matches(',');
            if line.is_empty() {
                continue;
            }
            let (k, v) = line.split_once(':').expect("key: value");
            let key = k.trim().trim_matches('"').to_owned();
            let val = v.trim().trim_matches('"').to_owned();
            map.insert(key, val);
        }
        if !map.is_empty() {
            out.push(map);
        }
        rest = &after[obj_end + 1..];
    }
    out
}

fn from_hex(s: &str) -> Vec<u8> {
    assert!(s.len().is_multiple_of(2));
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex"))
        .collect()
}

fn hex_lower(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Standard FIPS 180-4 SHA-256 (zero external dependencies).
fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut padded = data.to_vec();
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());
    for block in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes(block[4 * i..4 * i + 4].try_into().unwrap());
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (slot, delta) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *slot = slot.wrapping_add(delta);
        }
    }
    let mut digest = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        digest[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
    }
    digest
}
