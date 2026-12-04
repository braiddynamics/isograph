//! Release timings for hardened key generation and `ISOG` v1 operations.

use std::hint::black_box;
use std::time::{Duration, Instant};

use isograph::pke::{
    compile_sender_cache, decrypt, encrypt_seeded, keygen_hardened_seeded, PublicKey,
};
use isograph::HARDENED_NOISE_RATE;

fn main() {
    let seed = [101u8; 32];
    let mut keygen = Vec::with_capacity(3);
    let mut pk = None;
    let mut sk = None;
    for _ in 0..3 {
        let started = Instant::now();
        let (public, secret) = keygen_hardened_seeded(black_box(&seed));
        keygen.push(started.elapsed());
        pk = Some(public);
        sk = Some(secret);
    }
    let pk = pk.unwrap();
    let sk = sk.unwrap();
    let payload = *b"0123456789abcdef";

    let to_bytes = time_median(10, || black_box(pk.to_bytes()).len());
    let wire = pk.to_bytes();
    let from_bytes = time_median(10, || {
        black_box(
            PublicKey::from_bytes(black_box(&wire))
                .expect("public key")
                .m,
        )
    });
    let cache_time = time_median(10, || black_box(compile_sender_cache(black_box(&pk))).m);
    let cache = compile_sender_cache(&pk);

    let mut cold = Vec::with_capacity(30);
    for trial in 0..30u8 {
        let trial_seed = [trial; 32];
        let started = Instant::now();
        let ct = encrypt_seeded(
            black_box(&payload),
            black_box(&pk),
            HARDENED_NOISE_RATE,
            black_box(&trial_seed),
            None,
        );
        cold.push(started.elapsed());
        black_box(ct.len());
    }
    let mut cached = Vec::with_capacity(30);
    for trial in 0..30u8 {
        let trial_seed = [trial.wrapping_add(100); 32];
        let started = Instant::now();
        let ct = encrypt_seeded(
            black_box(&payload),
            black_box(&pk),
            HARDENED_NOISE_RATE,
            black_box(&trial_seed),
            Some(black_box(&cache)),
        );
        cached.push(started.elapsed());
        black_box(ct.len());
    }
    let ct = encrypt_seeded(&payload, &pk, HARDENED_NOISE_RATE, &[7u8; 32], Some(&cache));
    let decrypt_time = time_median(100, || {
        black_box(decrypt(black_box(&ct), black_box(&sk)).expect("decrypt").1)
    });

    println!("| Operation | Trials | Median | Min |\n| :--- | ---: | ---: | ---: |");
    print_row("keygen_hardened_seeded", &mut keygen);
    print_median("PublicKey::to_bytes", 10, to_bytes);
    print_median("PublicKey::from_bytes", 10, from_bytes);
    print_median("compile_sender_cache", 10, cache_time);
    print_row("encrypt_seeded cold", &mut cold);
    print_row("encrypt_seeded cached", &mut cached);
    print_median("decrypt", 100, decrypt_time);
}

fn time_median(trials: usize, mut body: impl FnMut() -> usize) -> Duration {
    let mut samples = Vec::with_capacity(trials);
    for _ in 0..trials {
        let started = Instant::now();
        black_box(body());
        samples.push(started.elapsed());
    }
    median(&mut samples)
}

fn print_row(name: &str, samples: &mut [Duration]) {
    let low = samples.iter().copied().min().unwrap_or_default();
    let mid = median(samples);
    println!(
        "| `{name}` | {} | {} | {} |",
        samples.len(),
        fmt_duration(mid),
        fmt_duration(low)
    );
}

fn print_median(name: &str, trials: usize, median: Duration) {
    println!("| `{name}` | {trials} | {} | — |", fmt_duration(median));
}

fn median(samples: &mut [Duration]) -> Duration {
    samples.sort();
    let mid = samples.len() / 2;
    if samples.len().is_multiple_of(2) {
        (samples[mid - 1] + samples[mid]) / 2
    } else {
        samples[mid]
    }
}

fn fmt_duration(duration: Duration) -> String {
    let micros = duration.as_secs_f64() * 1_000_000.0;
    if micros >= 1_000_000.0 {
        format!("{:.3} s", micros / 1_000_000.0)
    } else if micros >= 1_000.0 {
        format!("{:.3} ms", micros / 1_000.0)
    } else {
        format!("{:.1} µs", micros)
    }
}
