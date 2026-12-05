//! Cross-language `ISOG` v1 key and ciphertext exchange for both presets.

use std::env;
use std::fs;
use std::path::Path;
use std::process::exit;

use isograph::pke::{decrypt, encrypt_seeded, keygen_preset_seeded, SecretKey};
use isograph::{Preset, PAYLOAD_BYTES};

fn main() {
    let mut args = env::args().skip(1);
    match args.next().as_deref() {
        Some("generate") => {
            let preset = preset_arg(args.next());
            let out_dir = args.next().unwrap_or_else(|| usage());
            generate(preset, Path::new(&out_dir));
        }
        Some("decrypt") => {
            let preset = preset_arg(args.next());
            let sk_path = args.next().unwrap_or_else(|| usage());
            let ct_path = args.next().unwrap_or_else(|| usage());
            decrypt_file(preset, Path::new(&sk_path), Path::new(&ct_path));
        }
        Some("dump") => {
            let seed_byte = args.next().unwrap_or_else(|| usage());
            let Ok(seed_byte) = seed_byte.parse::<u8>() else {
                usage();
            };
            let out_dir = args.next().unwrap_or_else(|| usage());
            dump(seed_byte, Path::new(&out_dir));
        }
        Some("dump-batch") => {
            let preset = preset_arg(args.next());
            let start = parse_u16(args.next());
            let count = parse_u16(args.next());
            let out_dir = args.next().unwrap_or_else(|| usage());
            dump_batch(preset, start, count, Path::new(&out_dir));
        }
        _ => usage(),
    }
}

fn usage() -> ! {
    eprintln!(
        "usage: interop generate <ephemeral|static> <out_dir> | interop decrypt <ephemeral|static> <sk_v_rows.bin> <ct.bin> | interop dump <seed_byte> <out_dir> | interop dump-batch <ephemeral|static> <start_seed> <count> <out_dir>"
    );
    exit(2);
}

fn preset_arg(name: Option<String>) -> Preset {
    match name.as_deref() {
        Some("ephemeral") => Preset::Ephemeral,
        Some("static") => Preset::Static,
        _ => usage(),
    }
}

fn parse_u16(raw: Option<String>) -> u16 {
    match raw.and_then(|text| text.parse().ok()) {
        Some(value) => value,
        None => usage(),
    }
}

fn dump_batch(preset: Preset, start: u16, count: u16, out_dir: &Path) {
    if count == 0 || u32::from(start) + u32::from(count) > 256 {
        eprintln!("seed range must stay inside 0..256");
        exit(2);
    }
    fs::create_dir_all(out_dir).unwrap_or_else(|err| {
        eprintln!("create {out_dir:?}: {err}");
        exit(1);
    });
    let params = preset.params();
    for seed_byte in start..start + count {
        let seed_byte = seed_byte as u8;
        let (pk, sk) = keygen_preset_seeded(preset, &[seed_byte; 32]);
        let pk_bytes = pk.to_bytes();
        assert_eq!(pk_bytes.len(), params.pk_bytes);
        write(out_dir.join(format!("pk_{seed_byte}.bin")), &pk_bytes);
        write(
            out_dir.join(format!("sk_{seed_byte}.bin")),
            &secret_rows(&sk),
        );
        println!("dumped {seed_byte}");
    }
}

fn dump(seed_byte: u8, out_dir: &Path) {
    fs::create_dir_all(out_dir).unwrap_or_else(|err| {
        eprintln!("create {out_dir:?}: {err}");
        exit(1);
    });
    let params = Preset::Ephemeral.params();
    let (pk, sk) = keygen_preset_seeded(Preset::Ephemeral, &[seed_byte; 32]);
    let pk_bytes = pk.to_bytes();
    assert_eq!(pk_bytes.len(), params.pk_bytes);
    write(out_dir.join("pk.bin"), &pk_bytes);
    write(out_dir.join("sk_v_rows.bin"), &secret_rows(&sk));
}

fn generate(preset: Preset, out_dir: &Path) {
    fs::create_dir_all(out_dir).unwrap_or_else(|err| {
        eprintln!("create {out_dir:?}: {err}");
        exit(1);
    });
    let params = preset.params();
    let (pk, sk) = keygen_preset_seeded(preset, &[101u8; 32]);
    let pk_bytes = pk.to_bytes();
    assert_eq!(pk_bytes.len(), params.pk_bytes);
    let payload = *b"0123456789abcdef";
    let ct = encrypt_seeded(&payload, &pk, params.noise_rate, &[42u8; 32], None);
    assert_eq!(ct.len(), params.ct_bytes);
    write(out_dir.join("pk.bin"), &pk_bytes);
    write(out_dir.join("sk_v_rows.bin"), &secret_rows(&sk));
    write(out_dir.join("rust_ct.bin"), &ct);
    write(out_dir.join("payload.bin"), &payload);
}

fn decrypt_file(preset: Preset, sk_path: &Path, ct_path: &Path) {
    let params = preset.params();
    let sk_bytes = fs::read(sk_path).unwrap_or_else(|err| {
        eprintln!("read {sk_path:?}: {err}");
        exit(1);
    });
    let ct = fs::read(ct_path).unwrap_or_else(|err| {
        eprintln!("read {ct_path:?}: {err}");
        exit(1);
    });
    if sk_bytes.len() != params.l * params.k * 4 || ct.len() != params.ct_bytes {
        eprintln!("unexpected secret or ciphertext length");
        exit(1);
    }
    let mut v_rows = Vec::with_capacity(params.l);
    for block in 0..params.l {
        let mut rows = Vec::with_capacity(params.k);
        for index in 0..params.k {
            let offset = (block * params.k + index) * 4;
            let word = u32::from_le_bytes(sk_bytes[offset..offset + 4].try_into().unwrap());
            rows.push(word);
        }
        v_rows.push(rows);
    }
    let sk = SecretKey::from_rows(params.n, params.m, params.k, params.l, v_rows);
    match decrypt(&ct, &sk) {
        Some((payload, corrections)) => {
            println!("{} {corrections}", hex_bytes(&payload));
            assert_eq!(payload.len(), PAYLOAD_BYTES);
        }
        None => {
            eprintln!("decrypt failed");
            exit(1);
        }
    }
}

fn secret_rows(sk: &SecretKey) -> Vec<u8> {
    let mut sk_bytes = Vec::with_capacity(sk.l * sk.k * 4);
    for block in &sk.v_rows {
        assert_eq!(block.len(), sk.k);
        for &row in block {
            sk_bytes.extend_from_slice(&row.to_le_bytes());
        }
    }
    assert_eq!(sk_bytes.len(), sk.l * sk.k * 4);
    sk_bytes
}

fn write(path: std::path::PathBuf, bytes: &[u8]) {
    fs::write(&path, bytes).unwrap_or_else(|err| {
        eprintln!("write {path:?}: {err}");
        exit(1);
    });
}

fn hex_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        out.push(HEX[(byte >> 4) as usize] as char);
        out.push(HEX[(byte & 0x0f) as usize] as char);
    }
    out
}
