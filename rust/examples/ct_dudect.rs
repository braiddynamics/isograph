//! Zero-dependency DudeCT-style statistical timing verification harness.
//!
//! Implements interleaved class sampling with Welch's t-test across raw
//! measurements and upper-tail percentile crops (Reparaz–Balasch–Verbauwhede).
//!
//! Run in release mode:
//!   cargo run --release --example ct_dudect

use std::env;
use std::hint::black_box;
use std::time::Instant;

use isograph::kem;
use isograph::pke;
use isograph::xof::XofRng;
use isograph::Preset;

const DEFAULT_N_PER_CLASS: usize = 4_000;
const WARMUP_ITERS: usize = 64;
const DUDECT_THRESHOLD: f64 = 4.5;

/// Upper-tail crop quantiles (fraction of lowest samples retained).
const CROP_QUANTILES: &[f64] = &[0.99, 0.95, 0.90, 0.80, 0.70, 0.60, 0.50];

struct XorShift64(u64);

impl XorShift64 {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = (self.next_u64() as usize) % (i + 1);
            slice.swap(i, j);
        }
    }
}

struct WelchStats {
    n0: usize,
    n1: usize,
    mean0_us: f64,
    mean1_us: f64,
    t_raw: f64,
    max_abs_t: f64,
    worst_crop: &'static str,
}

fn welch_t(a: &[f64], b: &[f64]) -> f64 {
    if a.len() < 2 || b.len() < 2 {
        return 0.0;
    }
    let n0 = a.len() as f64;
    let n1 = b.len() as f64;
    let m0 = a.iter().sum::<f64>() / n0;
    let m1 = b.iter().sum::<f64>() / n1;
    let v0 = a.iter().map(|x| (x - m0).powi(2)).sum::<f64>() / (n0 - 1.0);
    let v1 = b.iter().map(|x| (x - m1).powi(2)).sum::<f64>() / (n1 - 1.0);
    let denom = (v0 / n0 + v1 / n1).sqrt();
    if denom == 0.0 {
        0.0
    } else {
        (m0 - m1) / denom
    }
}

fn analyze_samples(class0_ns: &[f64], class1_ns: &[f64]) -> WelchStats {
    let mean0_us = (class0_ns.iter().sum::<f64>() / class0_ns.len() as f64) / 1_000.0;
    let mean1_us = (class1_ns.iter().sum::<f64>() / class1_ns.len() as f64) / 1_000.0;
    let t_raw = welch_t(class0_ns, class1_ns);

    let mut combined: Vec<f64> = Vec::with_capacity(class0_ns.len() + class1_ns.len());
    combined.extend_from_slice(class0_ns);
    combined.extend_from_slice(class1_ns);
    combined.sort_by(|a, b| a.total_cmp(b));

    let mut max_abs_t = t_raw.abs();
    let mut worst_crop = "raw";

    let crop_labels = ["p99", "p95", "p90", "p80", "p70", "p60", "p50"];
    for (&q, &label) in CROP_QUANTILES.iter().zip(crop_labels.iter()) {
        let idx = ((combined.len() as f64 * q) as usize).min(combined.len() - 1);
        let cutoff = combined[idx];
        let c0: Vec<f64> = class0_ns.iter().copied().filter(|&x| x <= cutoff).collect();
        let c1: Vec<f64> = class1_ns.iter().copied().filter(|&x| x <= cutoff).collect();
        let t = welch_t(&c0, &c1).abs();
        if t > max_abs_t {
            max_abs_t = t;
            worst_crop = label;
        }
    }

    WelchStats {
        n0: class0_ns.len(),
        n1: class1_ns.len(),
        mean0_us,
        mean1_us,
        t_raw,
        max_abs_t,
        worst_crop,
    }
}

fn run_interleaved<F0, F1>(n_per_class: usize, seed: u64, mut op0: F0, mut op1: F1) -> WelchStats
where
    F0: FnMut(usize),
    F1: FnMut(usize),
{
    for i in 0..WARMUP_ITERS {
        op0(i);
        op1(i);
    }

    let mut schedule = Vec::with_capacity(2 * n_per_class);
    for i in 0..n_per_class {
        schedule.push((0u8, i));
        schedule.push((1u8, i));
    }
    let mut rng = XorShift64(seed);
    rng.shuffle(&mut schedule);

    let mut times0 = Vec::with_capacity(n_per_class);
    let mut times1 = Vec::with_capacity(n_per_class);

    for (cls, idx) in schedule {
        let t0 = Instant::now();
        if cls == 0 {
            op0(idx);
            times0.push(t0.elapsed().as_nanos() as f64);
        } else {
            op1(idx);
            times1.push(t0.elapsed().as_nanos() as f64);
        }
    }

    analyze_samples(&times0, &times1)
}

fn make_garbage_ct(preset: Preset, domain_tag: u8) -> Vec<u8> {
    let params = preset.params();
    let mut rng = XofRng::new(
        b"Isograph DudeCT Garbage v1\x00",
        &[params.id.wrapping_add(domain_tag); 32],
    );
    let mut ct = vec![0u8; params.ct_bytes];
    rng.fill_bytes(&mut ct);
    let rem = params.m % 8;
    if rem != 0 {
        let mask = (1u8 << rem) - 1;
        if let Some(last) = ct.last_mut() {
            *last &= mask;
        }
    }
    ct
}

fn print_row(preset: Preset, test_name: &str, stats: &WelchStats) {
    let verdict = if stats.max_abs_t < DUDECT_THRESHOLD {
        "PASS"
    } else {
        "FAIL (>=4.5)"
    };
    println!(
        "{:<10} {:<38} {:>6} {:>10.2} {:>10.2} {:>+7.2} {:>7.2} ({:<3}) {:<12}",
        format!("{preset:?}"),
        test_name,
        stats.n0.min(stats.n1),
        stats.mean0_us,
        stats.mean1_us,
        stats.t_raw,
        stats.max_abs_t,
        stats.worst_crop,
        verdict,
    );
}

fn audit_preset(preset: Preset, n_per_class: usize) {
    let params = preset.params();
    let seed = [100u8 + params.id; 32];
    let (pk, kem_sk) = kem::keygen_kem_seeded(preset, &seed);
    let cache = pke::compile_sender_cache(&pk);

    // Prepare inputs for Test 1: pke::decrypt_ct (noiseless valid vs uncorrectable garbage)
    let payload: Vec<u8> = if params.payload_bytes == 16 {
        b"dudect-payload01".to_vec()
    } else {
        b"dudect-payload01-static256-audit".to_vec()
    };
    let enc_seed = [0x3Cu8; 32];
    let ct_noiseless = pke::encrypt_seeded(&payload, &pk, 0, &enc_seed, Some(&cache));
    let ct_garbage = make_garbage_ct(preset, 11);
    assert_eq!(pke::decrypt_ct(&ct_noiseless, &kem_sk.sk).2, 0xFF);
    assert_eq!(pke::decrypt_ct(&ct_garbage, &kem_sk.sk).2, 0x00);

    let s1 = run_interleaved(
        n_per_class,
        0xD100_0001u64 ^ u64::from(params.id),
        |_| {
            let res = pke::decrypt_ct(black_box(&ct_noiseless), black_box(&kem_sk.sk));
            black_box(res);
        },
        |_| {
            let res = pke::decrypt_ct(black_box(&ct_garbage), black_box(&kem_sk.sk));
            black_box(res);
        },
    );
    print_row(preset, "pke::decrypt_ct (valid vs garbage)", &s1);

    // Prepare inputs for Test 2: kem::decaps (cached)
    let (ct_kem_valid, ss_valid) =
        kem::encaps_seeded_with_hash(&pk, &kem_sk.pk_hash, &payload, Some(&cache)).expect("encaps");
    let mut ct_kem_flipped = ct_kem_valid.clone();
    ct_kem_flipped[42] ^= 0x01;
    assert_eq!(kem::decaps(&ct_kem_valid, &kem_sk, Some(&cache)), ss_valid);
    assert_ne!(
        kem::decaps(&ct_kem_flipped, &kem_sk, Some(&cache)),
        ss_valid
    );

    let s2a = run_interleaved(
        n_per_class,
        0xD200_0002u64 ^ u64::from(params.id),
        |_| {
            let ss = kem::decaps(
                black_box(&ct_kem_valid),
                black_box(&kem_sk),
                Some(black_box(&cache)),
            );
            black_box(ss);
        },
        |_| {
            let ss = kem::decaps(
                black_box(&ct_kem_flipped),
                black_box(&kem_sk),
                Some(black_box(&cache)),
            );
            black_box(ss);
        },
    );
    print_row(preset, "kem::decaps (valid vs 1-bit-flip)", &s2a);

    let s2b = run_interleaved(
        n_per_class,
        0xD200_0003u64 ^ u64::from(params.id),
        |_| {
            let ss = kem::decaps(
                black_box(&ct_kem_valid),
                black_box(&kem_sk),
                Some(black_box(&cache)),
            );
            black_box(ss);
        },
        |_| {
            let ss = kem::decaps(
                black_box(&ct_garbage),
                black_box(&kem_sk),
                Some(black_box(&cache)),
            );
            black_box(ss);
        },
    );
    print_row(preset, "kem::decaps (valid vs garbage)", &s2b);

    // Prepare inputs for Test 3: pke::encrypt_seeded (cached) — all-zero vs random.
    // Both classes use identically sized Vecs so input-fetch cache behavior matches.
    let zero_payloads = vec![vec![0u8; params.payload_bytes]; n_per_class];
    let zero_seeds = vec![[0u8; 32]; n_per_class];
    let mut xof = XofRng::new(b"Isograph DudeCT EncRand v1\x00", &[params.id; 32]);
    let mut rand_payloads = vec![vec![0u8; params.payload_bytes]; n_per_class];
    let mut rand_seeds = vec![[0u8; 32]; n_per_class];
    for i in 0..n_per_class {
        xof.fill_bytes(&mut rand_payloads[i]);
        xof.fill_bytes(&mut rand_seeds[i]);
    }

    let s3 = run_interleaved(
        n_per_class,
        0xD300_0004u64 ^ u64::from(params.id),
        |idx| {
            let i = idx % n_per_class;
            let ct = pke::encrypt_seeded(
                black_box(&zero_payloads[i]),
                black_box(&pk),
                params.noise_weight,
                black_box(&zero_seeds[i]),
                Some(black_box(&cache)),
            );
            black_box(ct);
        },
        |idx| {
            let i = idx % n_per_class;
            let ct = pke::encrypt_seeded(
                black_box(&rand_payloads[i]),
                black_box(&pk),
                params.noise_weight,
                black_box(&rand_seeds[i]),
                Some(black_box(&cache)),
            );
            black_box(ct);
        },
    );
    print_row(preset, "pke::encrypt_seeded (zero vs rand)", &s3);
}

fn main() {
    let mut presets = vec![Preset::Ephemeral, Preset::Static, Preset::Static256];
    let mut n_per_class = DEFAULT_N_PER_CLASS;
    let mut args = env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--preset" => {
                let value = args.next().expect("missing --preset value");
                presets = match value.as_str() {
                    "ephemeral" => vec![Preset::Ephemeral],
                    "static" => vec![Preset::Static],
                    "static256" => vec![Preset::Static256],
                    "all" => vec![Preset::Ephemeral, Preset::Static, Preset::Static256],
                    other => panic!("unknown preset: {other}"),
                };
            }
            "--samples" => {
                let value = args.next().expect("missing --samples value");
                n_per_class = value.parse().expect("invalid --samples count");
            }
            other => panic!("unknown flag: {other}"),
        }
    }
    println!(
        "DudeCT Statistical Timing Verification (N_PER_CLASS = {}, threshold |t| < {:.1})",
        n_per_class, DUDECT_THRESHOLD
    );
    println!(
        "{:<10} {:<38} {:>6} {:>10} {:>10} {:>7} {:>13} {:<12}",
        "Preset", "Test", "n/cls", "Mean 0(us)", "Mean 1(us)", "Raw t", "Peak|t|(crop)", "Result"
    );
    println!("{}", "-".repeat(112));
    for preset in presets {
        audit_preset(preset, n_per_class);
    }
}
