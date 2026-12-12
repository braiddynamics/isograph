//! Zero-dependency CLI for Isograph KEM keygen, encaps, decaps, inspect, and bench.

use std::env;
use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use isograph::pke::decrypt_ct;
use isograph::wire;
use isograph::xof::shake256_32;
use isograph::{compile_sender_cache, decaps, encaps, keygen_kem, KemSecretKey, Preset, PublicKey};

const VERSION: &str = env!("CARGO_PKG_VERSION");

use zeroize::Zeroizing;
fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), String> {
    let mut args = env::args().skip(1);
    let Some(cmd) = args.next() else {
        print_usage();
        return Err("missing subcommand".to_owned());
    };
    let rest: Vec<String> = args.collect();
    match cmd.as_str() {
        "--help" | "-h" | "help" => {
            print_usage();
            Ok(())
        }
        "--version" | "-V" | "version" => {
            println!("isograph {VERSION}");
            Ok(())
        }
        "keygen" => cmd_keygen(&rest),
        "encaps" => cmd_encaps(&rest),
        "decaps" => cmd_decaps(&rest),
        "inspect" => cmd_inspect(&rest),
        "bench" => cmd_bench(&rest),
        other => {
            print_usage();
            Err(format!("unknown subcommand {other:?}"))
        }
    }
}

fn print_usage() {
    println!(
        "isograph {VERSION} — experimental zero-algebra post-quantum KEM CLI\n\n\
         USAGE:\n\
         \x20 isograph keygen --preset <ephemeral|static|static256> --pk <path> --sk <path> [--pke-sk <path>]\n\
         \x20 isograph encaps --pk <path> --ct <path> [--ss-out <path>] [--cache]\n\
         \x20 isograph decaps --sk <path> --ct <path> [--ss-out <path>]\n\
         \x20 isograph inspect <path>\n\
         \x20 isograph bench [--preset <ephemeral|static|static256|all>] [--trials <N>]\n\
         \x20 isograph --help | --version"
    );
}

fn cmd_keygen(args: &[String]) -> Result<(), String> {
    let mut preset: Option<Preset> = None;
    let mut pk_path: Option<String> = None;
    let mut sk_path: Option<String> = None;
    let mut pke_sk_path: Option<String> = None;
    let mut idx = 0;
    while idx < args.len() {
        match args[idx].as_str() {
            "--preset" => {
                let val = next_val(args, &mut idx, "--preset")?;
                preset = Some(val.parse::<Preset>().map_err(|e| e.to_string())?);
            }
            "--pk" => pk_path = Some(next_val(args, &mut idx, "--pk")?),
            "--sk" => sk_path = Some(next_val(args, &mut idx, "--sk")?),
            "--pke-sk" => pke_sk_path = Some(next_val(args, &mut idx, "--pke-sk")?),
            "--help" | "-h" => {
                print_usage();
                return Ok(());
            }
            other => return Err(format!("unexpected argument {other:?}")),
        }
        idx += 1;
    }
    let preset = preset.ok_or("keygen requires --preset <ephemeral|static|static256>")?;
    let pk_path = pk_path.ok_or("keygen requires --pk <path>")?;
    let sk_path = sk_path.ok_or("keygen requires --sk <path>")?;

    let (pk, kem_sk) = keygen_kem(preset).map_err(|e| format!("OS RNG error: {e}"))?;
    let pk_bytes = pk.to_bytes();
    let kem_sk_bytes = Zeroizing::new(kem_sk.to_bytes());
    write_file(&pk_path, &pk_bytes)?;
    write_file(&sk_path, &kem_sk_bytes)?;
    let pke_sk_len = if let Some(path) = &pke_sk_path {
        let sk_bytes = Zeroizing::new(kem_sk.sk.to_bytes());
        write_file(path, &sk_bytes)?;
        Some(sk_bytes.len())
    } else {
        None
    };

    println!("preset:   {preset}");
    println!("pk_bytes: {}", pk_bytes.len());
    println!("sk_bytes: {}", kem_sk_bytes.len());
    if let Some(len) = pke_sk_len {
        println!("pke_sk_bytes: {len}");
    }
    println!("pk_hash:  {}", hex_lower(&kem_sk.pk_hash));
    Ok(())
}

fn cmd_encaps(args: &[String]) -> Result<(), String> {
    let mut pk_path: Option<String> = None;
    let mut ct_path: Option<String> = None;
    let mut ss_out: Option<String> = None;
    let mut use_cache = false;
    let mut idx = 0;
    while idx < args.len() {
        match args[idx].as_str() {
            "--pk" => pk_path = Some(next_val(args, &mut idx, "--pk")?),
            "--ct" => ct_path = Some(next_val(args, &mut idx, "--ct")?),
            "--ss-out" => ss_out = Some(next_val(args, &mut idx, "--ss-out")?),
            "--cache" => use_cache = true,
            "--help" | "-h" => {
                print_usage();
                return Ok(());
            }
            other => return Err(format!("unexpected argument {other:?}")),
        }
        idx += 1;
    }
    let pk_path = pk_path.ok_or("encaps requires --pk <path>")?;
    let ct_path = ct_path.ok_or("encaps requires --ct <path>")?;

    let pk_bytes = read_file(&pk_path, 3_887_449)?;
    let pk = PublicKey::from_bytes(&pk_bytes).map_err(|e| format!("invalid public key: {e}"))?;
    if Preset::from_dims(pk.n, pk.m, pk.l, pk.d1).is_none() {
        return Err("Unsupported preset".into());
    }
    let cache = use_cache.then(|| compile_sender_cache(&pk));
    let (ct, ss) = encaps(&pk, cache.as_ref()).map_err(|e| format!("encaps failed: {e}"))?;
    let ss = Zeroizing::new(ss);
    write_file(&ct_path, &ct)?;
    emit_shared_secret(&ss, ss_out.as_deref())
}

fn cmd_decaps(args: &[String]) -> Result<(), String> {
    let mut sk_path: Option<String> = None;
    let mut ct_path: Option<String> = None;
    let mut ss_out: Option<String> = None;
    let mut idx = 0;
    while idx < args.len() {
        match args[idx].as_str() {
            "--sk" => sk_path = Some(next_val(args, &mut idx, "--sk")?),
            "--ct" => ct_path = Some(next_val(args, &mut idx, "--ct")?),
            "--ss-out" => ss_out = Some(next_val(args, &mut idx, "--ss-out")?),
            "--help" | "-h" => {
                print_usage();
                return Ok(());
            }
            other => return Err(format!("unexpected argument {other:?}")),
        }
        idx += 1;
    }
    let sk_path = sk_path.ok_or("decaps requires --sk <path>")?;
    let ct_path = ct_path.ok_or("decaps requires --ct <path>")?;

    let sk_bytes = read_file(&sk_path, 6_898_101)?;
    let kem_sk =
        KemSecretKey::from_bytes(&sk_bytes).map_err(|e| format!("invalid KEM secret key: {e}"))?;
    let ct = read_file(&ct_path, 110_683)?;
    let ss = Zeroizing::new(decaps(&ct, &kem_sk, None));
    emit_shared_secret(&ss, ss_out.as_deref())
}

fn cmd_inspect(args: &[String]) -> Result<(), String> {
    if args.len() != 1 || args[0] == "--help" || args[0] == "-h" {
        if args.len() == 1 && (args[0] == "--help" || args[0] == "-h") {
            print_usage();
            return Ok(());
        }
        return Err("inspect requires exactly one <path> argument".to_owned());
    }
    let bytes = read_file(&args[0], 6_898_101)?;
    if bytes.len() < 5 {
        return Err("file too short to contain an Isograph magic header".to_owned());
    }
    let fingerprint = hex_lower(&shake256_32(&bytes));
    match &bytes[..4] {
        b"ISOG" => {
            let pk = wire::deserialize_public_key(&bytes)
                .map_err(|e| format!("invalid ISOG public key: {e}"))?;
            let preset = Preset::from_dims(pk.n, pk.m, pk.l, pk.d1)
                .map_or_else(|| "custom".to_owned(), |p| p.to_string());
            println!("format:        ISOG v{}", bytes[4]);
            println!("preset:        {preset}");
            println!("n:             {}", pk.n);
            println!("m:             {}", pk.m);
            println!("l:             {}", pk.l);
            println!("d1:            {}", pk.d1);
            println!("payload_bytes: {}", pk.payload_bytes);
            println!("bytes:         {}", bytes.len());
            println!("shake256_256:  {fingerprint}");
            Ok(())
        }
        b"ISGS" => {
            let sk = wire::deserialize_secret_key(&bytes)
                .map_err(|e| format!("invalid ISGS secret key: {e}"))?;
            let preset = Preset::from_nml(sk.n, sk.m, sk.l)
                .filter(|p| p.params().k == sk.k)
                .map_or_else(|| "custom".to_owned(), |p| p.to_string());
            println!("format:        ISGS v{}", bytes[4]);
            println!("preset:        {preset}");
            println!("n:             {}", sk.n);
            println!("m:             {}", sk.m);
            println!("k:             {}", sk.k);
            println!("l:             {}", sk.l);
            println!("bytes:         {}", bytes.len());
            println!("shake256_256:  {fingerprint}");
            Ok(())
        }
        b"ISGK" => {
            let kem = wire::deserialize_kem_secret_key(&bytes)
                .map_err(|e| format!("invalid ISGK KEM secret key: {e}"))?;
            println!("format:        ISGK v{}", bytes[4]);
            println!("preset:        {}", kem.preset);
            println!("n:             {}", kem.pk.n);
            println!("m:             {}", kem.pk.m);
            println!("k:             {}", kem.sk.k);
            println!("l:             {}", kem.pk.l);
            println!("payload_bytes: {}", kem.pk.payload_bytes);
            println!("pk_hash:       {}", hex_lower(&kem.pk_hash));
            println!("bytes:         {}", bytes.len());
            println!("shake256_256:  {fingerprint}");
            Ok(())
        }
        magic => Err(format!(
            "unrecognized magic header {:?} (expected ISOG, ISGS, or ISGK)",
            String::from_utf8_lossy(magic)
        )),
    }
}

fn cmd_bench(args: &[String]) -> Result<(), String> {
    let mut presets = vec![Preset::Ephemeral, Preset::Static, Preset::Static256];
    let mut trials = 10usize;
    let mut idx = 0;
    while idx < args.len() {
        match args[idx].as_str() {
            "--preset" => {
                let val = next_val(args, &mut idx, "--preset")?;
                presets = if val.eq_ignore_ascii_case("all") {
                    vec![Preset::Ephemeral, Preset::Static, Preset::Static256]
                } else {
                    vec![val.parse::<Preset>().map_err(|e| e.to_string())?]
                };
            }
            "--trials" => {
                let val = next_val(args, &mut idx, "--trials")?;
                trials = val
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --trials value {val:?}"))?;
                if trials == 0 {
                    return Err("--trials must be positive".to_owned());
                }
            }
            "--help" | "-h" => {
                print_usage();
                return Ok(());
            }
            other => return Err(format!("unexpected argument {other:?}")),
        }
        idx += 1;
    }

    println!(
        "{:<10} {:>10} {:>10} {:>11} {:>11} {:>11} {:>11}",
        "Preset", "PK (B)", "CT (B)", "keygen", "encaps", "decaps", "decrypt_ct"
    );
    println!("{}", "-".repeat(80));
    for preset in presets {
        let params = preset.params();
        let kg_trials = trials.min(3);
        let mut kg_samples = Vec::with_capacity(kg_trials);
        let mut pair = None;
        for _ in 0..kg_trials {
            let t0 = Instant::now();
            let generated = keygen_kem(preset).map_err(|e| format!("OS RNG error: {e}"))?;
            kg_samples.push(t0.elapsed());
            pair = Some(generated);
        }
        let (pk, kem_sk) = pair.unwrap();
        let cache = compile_sender_cache(&pk);

        let mut enc_samples = Vec::with_capacity(trials);
        let mut sample_ct = Vec::new();
        for _ in 0..trials {
            let t0 = Instant::now();
            let (ct, ss) =
                encaps(black_box(&pk), Some(black_box(&cache))).map_err(|e| e.to_string())?;
            enc_samples.push(t0.elapsed());
            drop(black_box(Zeroizing::new(ss)));
            sample_ct = ct;
        }
        let mut dec_samples = Vec::with_capacity(trials);
        for _ in 0..trials {
            let t0 = Instant::now();
            let ss = decaps(
                black_box(&sample_ct),
                black_box(&kem_sk),
                Some(black_box(&cache)),
            );
            dec_samples.push(t0.elapsed());
            drop(black_box(Zeroizing::new(ss)));
        }
        let mut pke_samples = Vec::with_capacity(trials);
        for _ in 0..trials {
            let t0 = Instant::now();
            let res = decrypt_ct(black_box(&sample_ct), black_box(&kem_sk.sk));
            pke_samples.push(t0.elapsed());
            drop(black_box(Zeroizing::new(res.0)));
        }

        println!(
            "{:<10} {:>10} {:>10} {:>11} {:>11} {:>11} {:>11}",
            preset.to_string(),
            params.pk_bytes,
            params.ct_bytes,
            fmt_duration(median(&mut kg_samples)),
            fmt_duration(median(&mut enc_samples)),
            fmt_duration(median(&mut dec_samples)),
            fmt_duration(median(&mut pke_samples)),
        );
    }
    Ok(())
}

fn next_val(args: &[String], idx: &mut usize, flag: &str) -> Result<String, String> {
    *idx += 1;
    args.get(*idx)
        .cloned()
        .ok_or_else(|| format!("missing value for {flag}"))
}

fn read_file(path: &str, limit: usize) -> Result<Zeroizing<Vec<u8>>, String> {
    use std::io::Read;
    let mut input = fs::File::open(path)
        .map_err(|e| e.to_string())?
        .take(limit as u64 + 1);
    let mut data = Zeroizing::new(Vec::with_capacity(limit + 1));
    input.read_to_end(&mut data).map_err(|e| e.to_string())?;
    if data.len() > limit {
        return Err("Input exceeds supported size".into());
    }
    Ok(data)
}

fn write_file(path: &str, bytes: &[u8]) -> Result<(), String> {
    fs::write(Path::new(path), bytes).map_err(|e| format!("failed to write {path:?}: {e}"))
}

fn emit_shared_secret(ss: &[u8; 32], ss_out: Option<&str>) -> Result<(), String> {
    let mut hex = Zeroizing::new(hex_lower(ss));
    if let Some(path) = ss_out {
        hex.push('\n');
        write_file(path, hex.as_bytes())
    } else {
        println!("{}", hex.as_str());
        Ok(())
    }
}

fn hex_lower(bytes: &[u8]) -> String {
    fn digit(n: u8) -> char {
        char::from(b'0' + n + ((9u8.wrapping_sub(n) >> 7) * 39))
    }
    let mut out = String::with_capacity(bytes.len() * 2 + 1);
    for &b in bytes {
        out.push(digit(b >> 4));
        out.push(digit(b & 15));
    }
    out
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
        format!("{:.1} us", micros)
    }
}
