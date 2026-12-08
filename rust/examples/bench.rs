//! Release timings for both presets: key generation, wire codec, and FO-KEM.

use std::hint::black_box;
use std::time::{Duration, Instant};

use isograph::kem::{self, KemPublicKey, KemSecretKey};
use isograph::pke::{compile_sender_cache, decrypt_ct, keygen_preset_seeded, PublicKey};
use isograph::xof::shake256_32;
use isograph::Preset;

fn main() {
    bench_preset(Preset::Ephemeral);
    bench_preset(Preset::Static);
    bench_preset(Preset::Static256);
}

fn bench_preset(preset: Preset) {
    let params = preset.params();
    let name = params.name;
    println!(
        "\n## {name} preset  n={} m={} k={} L={} pk={} ct={}",
        params.n, params.m, params.k, params.l, params.pk_bytes, params.ct_bytes
    );
    let seed = [101u8; 32];
    let mut keygen = Vec::with_capacity(10);
    let mut pk = None;
    let mut sk = None;
    for _ in 0..10 {
        let started = Instant::now();
        let (public, secret) = keygen_preset_seeded(preset, black_box(&seed));
        keygen.push(started.elapsed());
        pk = Some(public);
        sk = Some(secret);
    }
    let pk = pk.unwrap();
    let sk = sk.unwrap();
    let kem_sk = KemSecretKey {
        preset,
        pk_hash: shake256_32(&pk.to_bytes()),
        pk: pk.clone(),
        sk,
        z: [9u8; 32],
    };
    let message: Vec<u8> = if params.payload_bytes == 16 {
        b"0123456789abcdef".to_vec()
    } else {
        b"0123456789abcdef0123456789ABCDEF".to_vec()
    };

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
    let cold_pk = KemPublicKey::new(pk.clone());
    let cached_pk = KemPublicKey::new(pk).with_cache();

    let mut encaps_cold = Vec::with_capacity(30);
    for trial in 0..30u8 {
        let mut payload = message.clone();
        payload[0] = trial;
        let started = Instant::now();
        let (ct, ss) = cold_pk.encaps_seeded(black_box(&payload)).expect("encaps");
        encaps_cold.push(started.elapsed());
        black_box(ct.len() + ss[0] as usize);
    }
    let mut encaps_cached = Vec::with_capacity(30);
    for trial in 0..30u8 {
        let mut payload = message.clone();
        payload[0] = trial.wrapping_add(100);
        let started = Instant::now();
        let (ct, ss) = cached_pk
            .encaps_seeded(black_box(&payload))
            .expect("encaps");
        encaps_cached.push(started.elapsed());
        black_box(ct.len() + ss[0] as usize);
    }
    let (ct, _) = cached_pk.encaps_seeded(&message).expect("encaps");
    let decaps_cold = time_median(100, || {
        black_box(kem::decaps(black_box(&ct), black_box(&kem_sk), None)[0] as usize)
    });
    let decaps_cached = time_median(100, || {
        black_box(
            kem::decaps(black_box(&ct), black_box(&kem_sk), cached_pk.cache.as_ref())[0] as usize,
        )
    });
    let decrypt_time = time_median(100, || {
        black_box(decrypt_ct(black_box(&ct), black_box(&kem_sk.sk)).2 as usize)
    });

    println!("| Operation | Trials | Median | Min |\n| :--- | ---: | ---: | ---: |");
    print_row("keygen", &mut keygen);
    print_median("PublicKey::to_bytes", 10, to_bytes);
    print_median("PublicKey::from_bytes", 10, from_bytes);
    print_median("compile_sender_cache", 10, cache_time);
    print_row("kem::encaps cold", &mut encaps_cold);
    print_row("kem::encaps cached", &mut encaps_cached);
    print_median("kem::decaps cold", 100, decaps_cold);
    print_median("kem::decaps cached", 100, decaps_cached);
    print_median("pke::decrypt_ct", 100, decrypt_time);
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
