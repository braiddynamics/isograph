//! Linux-only Valgrind Timecop constant-time audit harness for Isograph.
//!
//! Run on Linux (WSL Ubuntu) with:
//!   CARGO_TARGET_DIR=/tmp/isograph-target RUSTFLAGS="-C debuginfo=2" \
//!     cargo build --release --example ct_valgrind
//!   valgrind --tool=memcheck --error-exitcode=1 --track-origins=yes \
//!     /tmp/isograph-target/release/examples/ct_valgrind --self-test
//!   valgrind --tool=memcheck --error-exitcode=1 --track-origins=yes \
//!     /tmp/isograph-target/release/examples/ct_valgrind

#[cfg(not(target_os = "linux"))]
fn main() {
    println!("ct_valgrind: Valgrind Timecop requires Linux (skipping on this target).");
}

#[cfg(target_os = "linux")]
mod support;
#[cfg(target_os = "linux")]
mod linux_audit {
    use std::hint::black_box;

    use crabgrind::memcheck::{mark_memory, MemState};
    use isograph::kem::{self, KemSecretKey};
    use isograph::pke::{self, SecretKey};
    use isograph::xof::XofRng;
    use isograph::{Preset, MAX_PAYLOAD_BYTES};

    fn poison_slice<T>(slice: &[T]) {
        let len = std::mem::size_of_val(slice);
        if len > 0 {
            mark_memory(slice.as_ptr().cast(), len, MemState::Undefined).unwrap();
        }
    }

    fn unpoison_slice<T>(slice: &[T]) {
        let len = std::mem::size_of_val(slice);
        if len > 0 {
            mark_memory(slice.as_ptr().cast(), len, MemState::Defined).unwrap();
        }
    }

    fn unpoison_val<T: Copy>(mut val: T) -> T {
        let ptr = black_box(&mut val as *mut T);
        mark_memory(ptr.cast(), std::mem::size_of::<T>(), MemState::Defined).unwrap();
        // SAFETY: `ptr` points to the live local `val` just marked defined.
        unsafe { ptr.read_volatile() }
    }

    fn poison_secret_key(sk: &SecretKey) {
        poison_slice(&sk.owner_word);
        poison_slice(&sk.owner_bit);
        for row_vec in &sk.v_rows {
            poison_slice(row_vec);
        }
    }

    fn unpoison_secret_key(sk: &SecretKey) {
        unpoison_slice(&sk.owner_word);
        unpoison_slice(&sk.owner_bit);
        for row_vec in &sk.v_rows {
            unpoison_slice(row_vec);
        }
    }

    fn poison_kem_secret_key(kem_sk: &KemSecretKey) {
        poison_slice(&kem_sk.z);
        poison_secret_key(&kem_sk.sk);
    }

    fn unpoison_kem_secret_key(kem_sk: &KemSecretKey) {
        unpoison_slice(&kem_sk.z);
        unpoison_secret_key(&kem_sk.sk);
    }

    pub fn run_self_test() {
        let secret = black_box([0x42u8; 1]);
        poison_slice(&secret);
        let val = black_box(secret[0]);
        if val == 0x42 {
            black_box(1u8);
        } else {
            black_box(2u8);
        }
        unpoison_slice(&secret);
        println!("ct_valgrind --self-test: finished (should have triggered Memcheck error).");
    }

    type DecryptOut = ([u8; MAX_PAYLOAD_BYTES], usize, u8);

    fn make_high_noise_ct(
        preset: Preset,
        payload: &[u8],
        pk: &pke::PublicKey,
        sk: &SecretKey,
        cache: &pke::SenderCache,
    ) -> (Vec<u8>, DecryptOut) {
        let params = preset.params();
        let nsym = params.rs_n_out - 22;
        let blocks = params.payload_bytes / 16;
        let target_min_corr = (nsym / 2) * blocks;
        for mult_idx in 0..30u8 {
            let weight = ((params.noise_weight as f64) * (1.4 + 0.06 * f64::from(mult_idx))).round()
                as usize;
            let weight = weight.min(params.m - 1);
            for trial in 0..16u8 {
                let mut seed = [0u8; 32];
                seed[0] = 0xB0u8.wrapping_add(mult_idx);
                seed[1] = trial;
                seed[31] = params.id;
                let ct = pke::encrypt_seeded(payload, pk, weight, &seed, Some(cache));
                let res = pke::decrypt_ct(&ct, sk);
                if res.2 == 0xFF
                    && &res.0[..params.payload_bytes] == payload
                    && res.1 >= target_min_corr
                {
                    return (ct, res);
                }
            }
        }
        panic!("failed to construct high-noise boundary valid ciphertext for {preset:?}");
    }

    fn make_random_garbage_ct(preset: Preset, sk: &SecretKey) -> (Vec<u8>, DecryptOut) {
        let params = preset.params();
        let mut rng = XofRng::new(b"Isograph CT Valgrind Garbage v1\x00", &[params.id; 32]);
        let mut ct = vec![0u8; params.ct_bytes];
        rng.fill_bytes(&mut ct);
        let rem = params.m % 8;
        if rem != 0 {
            let mask = (1u8 << rem) - 1;
            if let Some(last) = ct.last_mut() {
                *last &= mask;
            }
        }
        let res = pke::decrypt_ct(&ct, sk);
        assert_eq!(res.2, 0x00, "random ciphertext unexpectedly decoded");
        (ct, res)
    }

    fn audit_preset(preset: Preset) {
        let params = preset.params();
        println!("=== Valgrind Timecop Audit: {preset:?} ===");

        // Offline keygen and reference outputs (clean, unpoisoned).
        let seed = [100u8 + params.id; 32];
        let (pk, kem_sk) = kem::keygen_kem_seeded(preset, &seed);
        let cache = pke::compile_sender_cache(&pk);
        let payload: Vec<u8> = if params.payload_bytes == 16 {
            b"isograph-ct-test".to_vec()
        } else {
            b"isograph-ct-test-static256-audit".to_vec()
        };
        let enc_seed = [0x5Au8; 32];

        // Reference outputs for 1. pke::encrypt_seeded
        let expected_ct_cold =
            pke::encrypt_seeded(&payload, &pk, params.noise_weight, &enc_seed, None);
        let expected_ct_cached =
            pke::encrypt_seeded(&payload, &pk, params.noise_weight, &enc_seed, Some(&cache));
        assert_eq!(expected_ct_cold, expected_ct_cached);

        // Reference ciphertexts & outputs for 2. pke::decrypt_ct
        let ct_noiseless = pke::encrypt_seeded(&payload, &pk, 0, &enc_seed, Some(&cache));
        let ref_dec_noiseless = pke::decrypt_ct(&ct_noiseless, &kem_sk.sk);
        assert_eq!(ref_dec_noiseless.2, 0xFF);
        assert_eq!(
            &ref_dec_noiseless.0[..params.payload_bytes],
            payload.as_slice()
        );
        assert_eq!(ref_dec_noiseless.1, 0);

        let ref_dec_normal = pke::decrypt_ct(&expected_ct_cached, &kem_sk.sk);
        assert_eq!(ref_dec_normal.2, 0xFF);
        assert_eq!(
            &ref_dec_normal.0[..params.payload_bytes],
            payload.as_slice()
        );

        let (ct_high_noise, ref_dec_high_noise) =
            make_high_noise_ct(preset, &payload, &pk, &kem_sk.sk, &cache);
        println!(
            "  [{preset:?}] high-noise boundary ciphertext corrections = {}",
            ref_dec_high_noise.1
        );

        let (ct_garbage, ref_dec_garbage) = make_random_garbage_ct(preset, &kem_sk.sk);

        // Reference outputs for 3. kem::encaps_seeded_with_hash
        let kem_msg: Vec<u8> = if params.payload_bytes == 16 {
            b"kem-encaps-audit".to_vec()
        } else {
            b"kem-encaps-audit-static256-check".to_vec()
        };
        let (ref_kem_ct, ref_kem_ss) =
            kem::encaps_seeded_with_hash(&pk, &kem_sk.pk_hash, &kem_msg, None)
                .expect("cold encaps");
        let (ref_kem_ct_c, ref_kem_ss_c) =
            kem::encaps_seeded_with_hash(&pk, &kem_sk.pk_hash, &kem_msg, Some(&cache))
                .expect("cached encaps");
        assert_eq!(ref_kem_ct, ref_kem_ct_c);
        assert_eq!(ref_kem_ss, ref_kem_ss_c);

        // Reference ciphertexts & outputs for 4. kem::decaps
        let mut ct_flipped = ref_kem_ct.clone();
        ct_flipped[17] ^= 0x01;
        let ct_truncated = &ref_kem_ct[..ref_kem_ct.len() - 1];

        let ref_decaps_valid = kem::decaps(&ref_kem_ct, &kem_sk, Some(&cache));
        assert_eq!(ref_decaps_valid, ref_kem_ss);
        let ref_decaps_flipped = kem::decaps(&ct_flipped, &kem_sk, Some(&cache));
        assert_ne!(ref_decaps_flipped, ref_kem_ss);
        let ref_decaps_garbage = kem::decaps(&ct_garbage, &kem_sk, Some(&cache));
        let ref_decaps_trunc = kem::decaps(ct_truncated, &kem_sk, Some(&cache));

        // -----------------------------------------------------------------
        // Check 1: pke::encrypt_seeded (cold & cached)
        // -----------------------------------------------------------------
        for (label, opt_cache) in [("cold", None), ("cached", Some(&cache))] {
            let p_buf = black_box(payload.clone());
            let s_buf = black_box(enc_seed);
            poison_slice(&p_buf);
            poison_slice(&s_buf);

            let ct = pke::encrypt_seeded(&p_buf, &pk, params.noise_weight, &s_buf, opt_cache);

            unpoison_slice(&ct);
            unpoison_slice(&p_buf);
            unpoison_slice(&s_buf);
            assert_eq!(
                ct, expected_ct_cold,
                "{preset:?} encrypt_seeded ({label}) mismatch"
            );
            println!("  [PASS] {preset:?} pke::encrypt_seeded ({label})");
        }

        // -----------------------------------------------------------------
        // Check 2: pke::decrypt_ct (five classes and a second key)
        // -----------------------------------------------------------------
        {
            let mixed = super::support::mixed_boundary(preset, &kem_sk.sk, &ct_noiseless);
            let mixed_ref = pke::decrypt_ct(&mixed, &kem_sk.sk);
            let (_, other) = kem::keygen_kem_seeded(preset, &[params.id; 32]);
            let expected = pke::decrypt_ct(&ct_garbage, &other.sk);
            poison_secret_key(&other.sk);
            let got = pke::decrypt_ct(&ct_garbage, &other.sk);
            unpoison_secret_key(&other.sk);
            assert_eq!(unpoison_val(got), expected);
            println!("  [PASS] {preset:?} pke::decrypt_ct (second key)");
            let sk_poisoned = kem_sk.sk.clone();
            poison_secret_key(&sk_poisoned);

            let dec_cases: [(&str, &[u8], DecryptOut); 5] = [
                ("mixed-boundary", &mixed, mixed_ref),
                ("noiseless", &ct_noiseless, ref_dec_noiseless),
                ("normal-noisy", &expected_ct_cached, ref_dec_normal),
                ("high-noise-boundary", &ct_high_noise, ref_dec_high_noise),
                ("uncorrectable-garbage", &ct_garbage, ref_dec_garbage),
            ];
            for (label, ct, expected) in dec_cases {
                let (out_payload, out_corr, out_valid) = pke::decrypt_ct(ct, &sk_poisoned);
                let out_payload = unpoison_val(out_payload);
                let out_corr = unpoison_val(out_corr);
                let out_valid = unpoison_val(out_valid);
                assert_eq!(
                    (out_payload, out_corr, out_valid),
                    expected,
                    "{preset:?} decrypt_ct ({label}) mismatch"
                );
                println!("  [PASS] {preset:?} pke::decrypt_ct ({label})");
            }
            unpoison_secret_key(&sk_poisoned);
        }

        // -----------------------------------------------------------------
        // Check 3: kem::encaps_seeded_with_hash (cold & cached)
        // -----------------------------------------------------------------
        for (label, opt_cache) in [("cold", None), ("cached", Some(&cache))] {
            let m_buf = black_box(kem_msg.clone());
            poison_slice(&m_buf);

            let (ct, ss) = kem::encaps_seeded_with_hash(&pk, &kem_sk.pk_hash, &m_buf, opt_cache)
                .expect("encaps");

            unpoison_slice(&ct);
            let ss = unpoison_val(ss);
            unpoison_slice(&m_buf);
            assert_eq!(ct, ref_kem_ct, "{preset:?} encaps ({label}) ct mismatch");
            assert_eq!(ss, ref_kem_ss, "{preset:?} encaps ({label}) ss mismatch");
            println!("  [PASS] {preset:?} kem::encaps_seeded_with_hash ({label})");
        }

        // -----------------------------------------------------------------
        // Check 4: kem::decaps (cold & cached, 4 ciphertext classes)
        // -----------------------------------------------------------------
        {
            let kem_sk_poisoned = kem_sk.clone();
            poison_kem_secret_key(&kem_sk_poisoned);

            let decaps_cases: [(&str, &[u8], [u8; 32]); 4] = [
                ("valid", &ref_kem_ct, ref_decaps_valid),
                ("1-bit-flipped", &ct_flipped, ref_decaps_flipped),
                ("random-garbage", &ct_garbage, ref_decaps_garbage),
                ("truncated", ct_truncated, ref_decaps_trunc),
            ];
            for (cache_label, opt_cache) in [("cold", None), ("cached", Some(&cache))] {
                for (case_label, ct, expected_ss) in decaps_cases {
                    let ss = kem::decaps(ct, &kem_sk_poisoned, opt_cache);
                    let ss = unpoison_val(ss);
                    assert_eq!(
                        ss, expected_ss,
                        "{preset:?} kem::decaps ({cache_label}, {case_label}) mismatch"
                    );
                    println!("  [PASS] {preset:?} kem::decaps ({cache_label}, {case_label})");
                }
            }
            unpoison_kem_secret_key(&kem_sk_poisoned);
        }
    }

    pub fn run() {
        let args: Vec<String> = std::env::args().collect();
        if args.iter().any(|a| a == "--self-test") {
            run_self_test();
            return;
        }
        audit_preset(Preset::Ephemeral);
        audit_preset(Preset::Static);
        audit_preset(Preset::Static256);
        println!("All 54 Valgrind Timecop checks completed.");
    }
}

#[cfg(target_os = "linux")]
fn main() {
    linux_audit::run();
}
