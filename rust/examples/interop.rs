//! Cross-language `ISOG` v1 key and ciphertext exchange.

use std::env;
use std::fs;
use std::path::Path;
use std::process::exit;

use isograph::pke::{decrypt, encrypt_seeded, keygen_hardened_seeded};
use isograph::{HARDENED_NOISE_RATE, K, L, M, N, PAYLOAD_BYTES};

fn main() {
    let mut args = env::args().skip(1);
    match args.next().as_deref() {
        Some("generate") => {
            let out_dir = args.next().unwrap_or_else(|| usage());
            generate(Path::new(&out_dir));
        }
        Some("decrypt") => {
            let sk_path = args.next().unwrap_or_else(|| usage());
            let ct_path = args.next().unwrap_or_else(|| usage());
            decrypt_file(Path::new(&sk_path), Path::new(&ct_path));
        }
        _ => usage(),
    }
}

fn usage() -> ! {
    eprintln!("usage: interop generate <out_dir> | interop decrypt <sk_v_rows.bin> <ct.bin>");
    exit(2);
}

fn generate(out_dir: &Path) {
    fs::create_dir_all(out_dir).unwrap_or_else(|err| {
        eprintln!("create {out_dir:?}: {err}");
        exit(1);
    });
    let (pk, sk) = keygen_hardened_seeded(&[101u8; 32]);
    let pk_bytes = pk.to_bytes();
    assert_eq!(pk_bytes.len(), 577_095);
    let payload = *b"0123456789abcdef";
    let ct = encrypt_seeded(&payload, &pk, HARDENED_NOISE_RATE, &[42u8; 32], None);
    assert_eq!(ct.len(), 19_255);
    let mut sk_bytes = Vec::with_capacity(L * K * 4);
    for block in &sk.v_rows {
        assert_eq!(block.len(), K);
        for &row in block {
            sk_bytes.extend_from_slice(&row.to_le_bytes());
        }
    }
    assert_eq!(sk_bytes.len(), L * K * 4);
    write(out_dir.join("pk.bin"), &pk_bytes);
    write(out_dir.join("sk_v_rows.bin"), &sk_bytes);
    write(out_dir.join("rust_ct.bin"), &ct);
    write(out_dir.join("payload.bin"), &payload);
}

fn decrypt_file(sk_path: &Path, ct_path: &Path) {
    let sk_bytes = fs::read(sk_path).unwrap_or_else(|err| {
        eprintln!("read {sk_path:?}: {err}");
        exit(1);
    });
    let ct = fs::read(ct_path).unwrap_or_else(|err| {
        eprintln!("read {ct_path:?}: {err}");
        exit(1);
    });
    if sk_bytes.len() != L * K * 4 || ct.len() != M.div_ceil(8) {
        eprintln!("unexpected secret or ciphertext length");
        exit(1);
    }
    let mut v_rows = Vec::with_capacity(L);
    for block in 0..L {
        let mut rows = Vec::with_capacity(K);
        for index in 0..K {
            let offset = (block * K + index) * 4;
            let word = u32::from_le_bytes(sk_bytes[offset..offset + 4].try_into().unwrap());
            rows.push(word);
        }
        v_rows.push(rows);
    }
    let sk = isograph::pke::SecretKey {
        n: N,
        m: M,
        k: K,
        l: L,
        v_rows,
    };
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
