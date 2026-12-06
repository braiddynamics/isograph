//! Seeded key generation, encryption, and decryption.

use zeroize::Zeroize;

use crate::codec::{self, generator_matrix_dual_for, generator_matrix_for};
use crate::gf2::{compute_vr1, solve_underdetermined_gf2, solve_underdetermined_gf2_256};
use crate::graphs::sample_planted_graph;
use crate::wire::{self, pack_bits, DecodedPublicKey, WireError};
use crate::xof::{R1Cursor, XofRng};
use crate::{Preset, D1, MAX_PAYLOAD_BYTES, PAYLOAD_BYTES};

const GRAPH_DOMAIN: &[u8] = b"Isograph KeyGen Graph v1\x00";
const R1_SEED_DOMAIN: &[u8] = b"Isograph KeyGen R1Seed v1\x00";
const AFFINE_DOMAIN: &[u8] = b"Isograph KeyGen Affine v1\x00";
const ENCRYPT_DOMAIN: &[u8] = b"Isograph Encrypt v1\x00";

/// Sparse-factored public key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublicKey {
    pub n: usize,
    pub m: usize,
    pub l: usize,
    pub d1: usize,
    pub payload_bytes: usize,
    pub h_cols: Vec<[u32; 3]>,
    pub r_seed: [u8; 32],
    /// Flat row-major words: `2 * l` `u128`s for 16-byte presets, `4 * l` `u128`s (`[w0, w1]` per row) for 32-byte presets.
    pub p_tilde: Vec<u128>,
}

impl PublicKey {
    pub fn to_bytes(&self) -> Vec<u8> {
        wire::serialize_public_key(
            self.n,
            self.m,
            self.l,
            self.d1,
            self.payload_bytes,
            &self.r_seed,
            &self.p_tilde,
            &self.h_cols,
        )
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let DecodedPublicKey {
            n,
            m,
            l,
            d1,
            payload_bytes,
            r_seed,
            p_tilde,
            h_cols,
        } = wire::deserialize_public_key(bytes)?;
        Ok(Self {
            n,
            m,
            l,
            d1,
            payload_bytes,
            h_cols,
            r_seed,
            p_tilde,
        })
    }
}

/// Planted secret checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SecretKey {
    pub n: usize,
    pub m: usize,
    pub k: usize,
    pub l: usize,
    pub v_rows: Vec<Vec<u32>>,
    /// `block / 64` for a planted row, `0xFF` for a background row. Not part of `ISGS`.
    pub owner_word: Vec<u8>,
    /// `1 << (block % 64)` for a planted row, `0` for a background row. Not part of `ISGS`.
    pub owner_bit: Vec<u64>,
}

impl SecretKey {
    pub fn from_rows(n: usize, m: usize, k: usize, l: usize, v_rows: Vec<Vec<u32>>) -> Self {
        let (owner_word, owner_bit) = row_owners(m, &v_rows);
        Self {
            n,
            m,
            k,
            l,
            v_rows,
            owner_word,
            owner_bit,
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        wire::serialize_secret_key(self.n, self.m, self.k, self.l, &self.v_rows)
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let decoded = wire::deserialize_secret_key(bytes)?;
        Ok(Self::from_rows(
            decoded.n,
            decoded.m,
            decoded.k,
            decoded.l,
            decoded.v_rows,
        ))
    }
}

impl Zeroize for SecretKey {
    fn zeroize(&mut self) {
        self.v_rows.zeroize();
        self.owner_word.zeroize();
        self.owner_bit.zeroize();
    }
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        self.zeroize();
    }
}

fn row_owners(m: usize, v_rows: &[Vec<u32>]) -> (Vec<u8>, Vec<u64>) {
    let mut owner_word = vec![0xFFu8; m];
    let mut owner_bit = vec![0u64; m];
    for (block, rows) in v_rows.iter().enumerate() {
        let word = (block / 64) as u8;
        let bit = 1u64 << (block % 64);
        for &row in rows {
            owner_word[row as usize] = word;
            owner_bit[row as usize] = bit;
        }
    }
    (owner_word, owner_bit)
}

/// XOR of the six `P_tilde` columns selected by each row of `R1`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SenderCache {
    pub m: usize,
    pub payload_bytes: usize,
    /// Flat row-major words: `m` `u128`s for 16-byte presets, `2 * m` `u128`s for 32-byte presets.
    pub rows: Vec<u128>,
}

/// Sample a planted key for `Preset::Ephemeral`, `Preset::Static`, or `Preset::Static256`.
pub(crate) fn keygen_seeded_inner(
    n: usize,
    m: usize,
    k: usize,
    l: usize,
    min_host_girth: usize,
    seed: &[u8; 32],
) -> (PublicKey, SecretKey) {
    let preset = Preset::from_dims(n, m, l, D1).expect("n, m, l must name a preset");
    let params = preset.params();
    assert_eq!(k, params.k, "block size does not match the preset");
    let mut graph_rng = XofRng::new(GRAPH_DOMAIN, seed);
    let planted = sample_planted_graph(n, m, k, l, min_host_girth, &mut graph_rng);
    let mut seed_rng = XofRng::new(R1_SEED_DOMAIN, seed);
    let mut affine_rng = XofRng::new(AFFINE_DOMAIN, seed);
    let t = 2 * l;
    let target_128 = if params.payload_bytes == PAYLOAD_BYTES {
        Some(generator_matrix_for(params.rs_n_out))
    } else {
        None
    };
    let target_256 = if params.payload_bytes == MAX_PAYLOAD_BYTES {
        Some(generator_matrix_dual_for(params.rs_n_out))
    } else {
        None
    };
    for _ in 0..16 {
        let mut r_seed = [0u8; 32];
        seed_rng.fill_bytes(&mut r_seed);
        let r1 = crate::xof::expand_r1_sparse(&r_seed, m, t, D1);
        let flat = compute_vr1(&planted.v_rows, &r1, t);
        let stride = t.div_ceil(64);
        let system: Vec<Vec<u64>> = flat.chunks(stride).map(<[u64]>::to_vec).collect();
        let solved = if let Some(target) = target_128.as_deref() {
            solve_underdetermined_gf2(&system, t, target, &mut affine_rng)
        } else {
            let target = target_256.as_deref().unwrap();
            solve_underdetermined_gf2_256(&system, t, target, &mut affine_rng).map(|rows| {
                let mut flat_p = Vec::with_capacity(rows.len() * 2);
                for pair in rows {
                    flat_p.push(pair[0]);
                    flat_p.push(pair[1]);
                }
                flat_p
            })
        };
        if let Some(p_tilde) = solved {
            let pk = PublicKey {
                n,
                m,
                l,
                d1: D1,
                payload_bytes: params.payload_bytes,
                h_cols: planted.h_cols,
                r_seed,
                p_tilde,
            };
            let sk = SecretKey::from_rows(n, m, k, l, planted.v_rows);
            return (pk, sk);
        }
    }
    panic!("sparse factor did not have full projected row rank after 16 seeds");
}

#[cfg(any(test, feature = "hazmat"))]
pub fn keygen_seeded(
    n: usize,
    m: usize,
    k: usize,
    l: usize,
    min_host_girth: usize,
    seed: &[u8; 32],
) -> (PublicKey, SecretKey) {
    keygen_seeded_inner(n, m, k, l, min_host_girth, seed)
}

pub(crate) fn keygen_preset_seeded_inner(
    preset: Preset,
    seed: &[u8; 32],
) -> (PublicKey, SecretKey) {
    let params = preset.params();
    keygen_seeded_inner(params.n, params.m, params.k, params.l, 8, seed)
}

#[cfg(any(test, feature = "hazmat"))]
pub fn keygen_preset_seeded(preset: Preset, seed: &[u8; 32]) -> (PublicKey, SecretKey) {
    keygen_preset_seeded_inner(preset, seed)
}

pub fn keygen_preset(preset: Preset) -> Result<(PublicKey, SecretKey), getrandom::Error> {
    let mut seed = [0u8; 32];
    getrandom::fill(&mut seed)?;
    let pair = keygen_preset_seeded_inner(preset, &seed);
    seed.zeroize();
    Ok(pair)
}

#[cfg(any(test, feature = "hazmat"))]
pub fn keygen_hardened_seeded(seed: &[u8; 32]) -> (PublicKey, SecretKey) {
    keygen_preset_seeded_inner(Preset::Ephemeral, seed)
}

pub fn keygen_hardened() -> Result<(PublicKey, SecretKey), getrandom::Error> {
    keygen_preset(Preset::Ephemeral)
}

#[cfg(any(test, feature = "hazmat"))]
pub fn keygen_static_seeded(seed: &[u8; 32]) -> (PublicKey, SecretKey) {
    keygen_preset_seeded_inner(Preset::Static, seed)
}

pub fn keygen_static() -> Result<(PublicKey, SecretKey), getrandom::Error> {
    keygen_preset(Preset::Static)
}

#[cfg(any(test, feature = "hazmat"))]
pub fn keygen_static256_seeded(seed: &[u8; 32]) -> (PublicKey, SecretKey) {
    keygen_preset_seeded_inner(Preset::Static256, seed)
}

pub fn keygen_static256() -> Result<(PublicKey, SecretKey), getrandom::Error> {
    keygen_preset(Preset::Static256)
}

pub fn compile_sender_cache(pk: &PublicKey) -> SenderCache {
    assert_eq!(pk.d1, D1);
    let t = 2 * pk.l;
    match pk.payload_bytes {
        PAYLOAD_BYTES => {
            assert_eq!(pk.p_tilde.len(), t);
            let mut rows = Vec::with_capacity(pk.m);
            for support in R1Cursor::new(&pk.r_seed, pk.m, t, pk.d1) {
                let mut acc = 0u128;
                for &col in &support {
                    acc ^= pk.p_tilde[col as usize];
                }
                rows.push(acc);
            }
            SenderCache {
                m: pk.m,
                payload_bytes: PAYLOAD_BYTES,
                rows,
            }
        }
        MAX_PAYLOAD_BYTES => {
            assert_eq!(pk.p_tilde.len(), 2 * t);
            let mut rows = Vec::with_capacity(2 * pk.m);
            for support in R1Cursor::new(&pk.r_seed, pk.m, t, pk.d1) {
                let mut acc0 = 0u128;
                let mut acc1 = 0u128;
                for &col in &support {
                    let base = (col as usize) * 2;
                    acc0 ^= pk.p_tilde[base];
                    acc1 ^= pk.p_tilde[base + 1];
                }
                rows.push(acc0);
                rows.push(acc1);
            }
            SenderCache {
                m: pk.m,
                payload_bytes: MAX_PAYLOAD_BYTES,
                rows,
            }
        }
        other => panic!("unsupported payload width: {other}"),
    }
}

pub(crate) fn encrypt_seeded_inner(
    payload: &[u8],
    pk: &PublicKey,
    noise_rate: f64,
    seed: &[u8; 32],
    cache: Option<&SenderCache>,
) -> Vec<u8> {
    assert_eq!(pk.h_cols.len(), pk.m);
    assert_eq!(payload.len(), pk.payload_bytes);
    let t = 2 * pk.l;
    let words_per_row = pk.payload_bytes / 16;
    assert_eq!(pk.p_tilde.len(), t * words_per_row);
    let mut rng = XofRng::new(ENCRYPT_DOMAIN, seed);
    let mut x = uniform_bits(&mut rng, pk.n);
    let mut errors = bernoulli_bits(&mut rng, pk.m, noise_rate);
    let mut syndrome = Vec::with_capacity(pk.m);
    let mut y = Vec::new();
    match pk.payload_bytes {
        PAYLOAD_BYTES => {
            let mu = u128::from_be_bytes(payload.try_into().unwrap());
            if let Some(cache) = cache {
                assert_eq!(cache.payload_bytes, PAYLOAD_BYTES);
                assert_eq!(cache.rows.len(), pk.m);
                for (index, row) in pk.h_cols.iter().enumerate() {
                    let hx = x[row[0] as usize] ^ x[row[1] as usize] ^ x[row[2] as usize];
                    let um = ((cache.rows[index] & mu).count_ones() & 1) as u8;
                    syndrome.push(hx ^ um ^ errors[index]);
                }
            } else {
                y = pk
                    .p_tilde
                    .iter()
                    .map(|column| ((column & mu).count_ones() & 1) as u8)
                    .collect();
                for (index, (row, support)) in pk
                    .h_cols
                    .iter()
                    .zip(R1Cursor::new(&pk.r_seed, pk.m, t, pk.d1))
                    .enumerate()
                {
                    let hx = x[row[0] as usize] ^ x[row[1] as usize] ^ x[row[2] as usize];
                    let mut um = 0u8;
                    for &col in &support {
                        um ^= y[col as usize];
                    }
                    syndrome.push(hx ^ um ^ errors[index]);
                }
            }
        }
        MAX_PAYLOAD_BYTES => {
            let mu0 = u128::from_be_bytes(payload[..16].try_into().unwrap());
            let mu1 = u128::from_be_bytes(payload[16..32].try_into().unwrap());
            if let Some(cache) = cache {
                assert_eq!(cache.payload_bytes, MAX_PAYLOAD_BYTES);
                assert_eq!(cache.rows.len(), 2 * pk.m);
                for (index, row) in pk.h_cols.iter().enumerate() {
                    let hx = x[row[0] as usize] ^ x[row[1] as usize] ^ x[row[2] as usize];
                    let base = index * 2;
                    let um = (((cache.rows[base] & mu0).count_ones()
                        ^ (cache.rows[base + 1] & mu1).count_ones())
                        & 1) as u8;
                    syndrome.push(hx ^ um ^ errors[index]);
                }
            } else {
                y = pk
                    .p_tilde
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .map(|pair| {
                        (((pair[0] & mu0).count_ones() ^ (pair[1] & mu1).count_ones()) & 1) as u8
                    })
                    .collect();
                for (index, (row, support)) in pk
                    .h_cols
                    .iter()
                    .zip(R1Cursor::new(&pk.r_seed, pk.m, t, pk.d1))
                    .enumerate()
                {
                    let hx = x[row[0] as usize] ^ x[row[1] as usize] ^ x[row[2] as usize];
                    let mut um = 0u8;
                    for &col in &support {
                        um ^= y[col as usize];
                    }
                    syndrome.push(hx ^ um ^ errors[index]);
                }
            }
        }
        other => panic!("unsupported payload width: {other}"),
    }
    let packed = pack_bits(&syndrome);
    x.zeroize();
    errors.zeroize();
    y.zeroize();
    syndrome.zeroize();
    packed
}

#[cfg(any(test, feature = "hazmat"))]
pub fn encrypt_seeded(
    payload: &[u8],
    pk: &PublicKey,
    noise_rate: f64,
    seed: &[u8; 32],
    cache: Option<&SenderCache>,
) -> Vec<u8> {
    encrypt_seeded_inner(payload, pk, noise_rate, seed, cache)
}

pub fn encrypt(
    payload: &[u8],
    pk: &PublicKey,
    noise_rate: f64,
    cache: Option<&SenderCache>,
) -> Result<Vec<u8>, getrandom::Error> {
    let mut seed = [0u8; 32];
    getrandom::fill(&mut seed)?;
    let ct = encrypt_seeded_inner(payload, pk, noise_rate, &seed, cache);
    seed.zeroize();
    Ok(ct)
}

pub fn decrypt(ct_bytes: &[u8], sk: &SecretKey) -> Option<(Vec<u8>, usize)> {
    let preset = Preset::from_dims(sk.n, sk.m, sk.l, D1)?;
    let (payload, corrections, valid_mask) = decrypt_ct(ct_bytes, sk);
    if valid_mask == 0xFF {
        Some((
            payload[..preset.params().payload_bytes].to_vec(),
            corrections,
        ))
    } else {
        None
    }
}

/// Oblivious projection of the ciphertext onto the planted checks, then constant-time decode.
///
/// For 16-byte presets (`Ephemeral` and `Static`), bytes `0..16` hold the payload and `16..32` are zero.
/// For 32-byte presets (`Static256`), all 32 bytes hold the decoded payload.
pub fn decrypt_ct(ct_bytes: &[u8], sk: &SecretKey) -> ([u8; MAX_PAYLOAD_BYTES], usize, u8) {
    let Some(preset) = Preset::from_dims(sk.n, sk.m, sk.l, D1) else {
        return ([0; MAX_PAYLOAD_BYTES], 0, 0);
    };
    let params = preset.params();
    if ct_bytes.len() != sk.m.div_ceil(8) || !ciphertext_padding_clear(ct_bytes, sk.m) {
        return ([0; MAX_PAYLOAD_BYTES], 0, 0);
    }
    let mut raw = project_planted(ct_bytes, sk);
    let result = match params.payload_bytes {
        PAYLOAD_BYTES => {
            let (p16, corr, valid) = codec::decode_for_ct(params.rs_n_out, &raw);
            let mut out = [0u8; MAX_PAYLOAD_BYTES];
            out[..PAYLOAD_BYTES].copy_from_slice(&p16);
            (out, corr, valid)
        }
        MAX_PAYLOAD_BYTES => codec::decode_dual_for_ct(params.rs_n_out, &raw),
        _ => ([0; MAX_PAYLOAD_BYTES], 0, 0),
    };
    raw.zeroize();
    result
}

fn project_planted(ct_bytes: &[u8], sk: &SecretKey) -> Vec<u8> {
    let num_words = sk.l / 64;
    let mut raw_words = vec![0u64; num_words];
    for row in 0..sk.m {
        let ct_bit = (ct_bytes[row / 8] >> (row % 8)) & 1;
        let ct_mask = 0u64.wrapping_sub(u64::from(ct_bit));
        let b_mask = sk.owner_bit[row] & ct_mask;
        let target_w = u32::from(sk.owner_word[row]);
        for (word, slot) in raw_words.iter_mut().enumerate() {
            *slot ^= b_mask & ct_eq_u32_mask(word as u32, target_w);
        }
    }
    let mut raw = vec![0u8; sk.l];
    for word in 0..num_words {
        for bit in 0..64 {
            raw[word * 64 + bit] = ((raw_words[word] >> bit) & 1) as u8;
        }
    }
    raw_words.zeroize();
    raw
}

fn ct_eq_u32_mask(left: u32, right: u32) -> u64 {
    let diff = u64::from(left ^ right);
    let nonzero = (diff | diff.wrapping_neg()) >> 63;
    core::hint::black_box(nonzero.wrapping_sub(1))
}

fn ciphertext_padding_clear(bytes: &[u8], nbits: usize) -> bool {
    let rem = nbits % 8;
    if rem == 0 {
        return true;
    }
    let mask = !((1u8 << rem) - 1);
    bytes[bytes.len() - 1] & mask == 0
}

fn uniform_bits(rng: &mut XofRng, nbits: usize) -> Vec<u8> {
    let mut packed = vec![0u8; nbits.div_ceil(8)];
    rng.fill_bytes(&mut packed);
    (0..nbits)
        .map(|index| (packed[index / 8] >> (index % 8)) & 1)
        .collect()
}

fn bernoulli_bits(rng: &mut XofRng, nbits: usize, rate: f64) -> Vec<u8> {
    let threshold = if rate <= 0.0 {
        0
    } else if rate >= 1.0 {
        u32::MAX
    } else {
        (rate * ((1u64 << 32) as f64)).floor() as u32
    };
    let mut bits = vec![0u8; nbits];
    for bit in &mut bits {
        let draw = rng.next_u32_le();
        *bit = ((u64::from(draw).wrapping_sub(u64::from(threshold))) >> 63) as u8;
    }
    bits
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::unpack_bits;
    use crate::{HARDENED_NOISE_RATE, L, M, N};
    use std::time::Instant;

    fn median(samples: &mut [std::time::Duration]) -> std::time::Duration {
        samples.sort();
        let mid = samples.len() / 2;
        if samples.len().is_multiple_of(2) {
            (samples[mid - 1] + samples[mid]) / 2
        } else {
            samples[mid]
        }
    }

    #[test]
    fn hardened_key_round_trips_through_the_wire() {
        let started = Instant::now();
        let (original, sk) = keygen_hardened_seeded(&[101u8; 32]);
        eprintln!("keygen_hardened_seeded: {:?}", started.elapsed());
        assert_eq!(
            (original.n, original.m, original.l, original.d1),
            (N, M, L, D1)
        );

        let started = Instant::now();
        let bytes = original.to_bytes();
        eprintln!("PublicKey::to_bytes: {:?}", started.elapsed());
        assert_eq!(bytes.len(), 577_095);

        let started = Instant::now();
        let pk = PublicKey::from_bytes(&bytes).expect("public key");
        eprintln!("PublicKey::from_bytes: {:?}", started.elapsed());
        assert_eq!(pk.h_cols, original.h_cols);
        assert_eq!(pk.r_seed, original.r_seed);
        assert_eq!(pk.p_tilde, original.p_tilde);

        let started = Instant::now();
        let cache = compile_sender_cache(&pk);
        eprintln!("compile_sender_cache: {:?}", started.elapsed());
        assert_eq!(cache.rows.len(), M);
        assert_eq!(cache.m, M);

        let mut cold_times = Vec::new();
        let mut cached_times = Vec::new();
        let mut decrypt_times = Vec::new();
        for trial in 0..21 {
            let noise = if trial == 0 { 0.0 } else { HARDENED_NOISE_RATE };
            let mut payload = [0u8; PAYLOAD_BYTES];
            payload[0] = trial as u8;
            payload[15] = 0x5A;
            let seed = [trial as u8; 32];

            let started = Instant::now();
            let cold = encrypt_seeded(&payload, &pk, noise, &seed, None);
            let cold_elapsed = started.elapsed();
            let started = Instant::now();
            let cached = encrypt_seeded(&payload, &pk, noise, &seed, Some(&cache));
            let cached_elapsed = started.elapsed();
            assert_eq!(cold, cached);
            assert_eq!(cold.len(), 19_255);

            let started = Instant::now();
            let decoded = decrypt(&cold, &sk).expect("decrypt");
            let decrypt_elapsed = started.elapsed();
            assert_eq!(decoded.0.as_slice(), &payload);
            if trial > 0 {
                cold_times.push(cold_elapsed);
                cached_times.push(cached_elapsed);
                decrypt_times.push(decrypt_elapsed);
            }
        }
        eprintln!("encrypt_seeded cold median: {:?}", median(&mut cold_times));
        eprintln!(
            "encrypt_seeded cached median: {:?}",
            median(&mut cached_times)
        );
        eprintln!("decrypt median: {:?}", median(&mut decrypt_times));

        let mut os_payload = [0x11u8; PAYLOAD_BYTES];
        os_payload[0] = 0xA5;
        let os_ct = encrypt(&os_payload, &pk, 0.0, Some(&cache)).expect("os encrypt");
        assert_eq!(
            decrypt(&os_ct, &sk).expect("os decrypt").0.as_slice(),
            &os_payload
        );
    }

    #[test]
    fn seeded_key_bytes_match_the_locked_digests() {
        use crate::xof::shake256_32;
        let seed = [101u8; 32];
        let cases = [
            (
                Preset::Ephemeral,
                "a788f6e997c698249dbf5282ab00242bd8a69cf5cdd79efda31ff3e5a1a1ac6a",
                "ddf7d629e6c5f95c63adeec8b3e6fd8241e3763405bd1b4cb846126f7fcc362c",
            ),
            (
                Preset::Static,
                "2e4ffe1c8365bbe90923e779ff4aeb5b9c1b71e691fcf514b58e46400a4c163e",
                "d4c1513b43970fab59eb79e6d7bc5b8c8ab4dae43c15dad1b882316e249ae6f0",
            ),
        ];
        for (preset, pk_digest, sk_digest) in cases {
            let (pk, sk) = keygen_preset_seeded(preset, &seed);
            assert_eq!(hex32(&shake256_32(&pk.to_bytes())), pk_digest);
            assert_eq!(hex32(&shake256_32(&sk.to_bytes())), sk_digest);
        }
    }

    #[test]
    fn oblivious_projection_matches_the_secret_xor() {
        let seed = [101u8; 32];
        let message = *b"0123456789abcdef";
        let enc_seed = [7u8; 32];
        for preset in [Preset::Ephemeral, Preset::Static] {
            let (pk, sk) = keygen_preset_seeded(preset, &seed);
            let ct = encrypt_seeded(&message, &pk, preset.params().noise_rate, &enc_seed, None);
            let projected = project_planted(&ct, &sk);
            let bits = unpack_bits(&ct, sk.m).expect("ciphertext");
            let mut naive = vec![0u8; sk.l];
            for (block, rows) in sk.v_rows.iter().enumerate() {
                let mut acc = 0u8;
                for &row in rows {
                    acc ^= bits[row as usize];
                }
                naive[block] = acc;
            }
            assert_eq!(projected, naive);
            assert_eq!(decrypt(&ct, &sk).expect("decrypt").0.as_slice(), &message);
        }
    }

    #[test]
    fn static256_pke_wire_and_projection_round_trip() {
        let params = Preset::Static256.params();
        let seed = [101u8; 32];
        let (pk, sk) = keygen_static256_seeded(&seed);
        let pk_bytes = pk.to_bytes();
        let sk_bytes = sk.to_bytes();
        assert_eq!(pk_bytes.len(), params.pk_bytes);
        assert_eq!(sk_bytes.len(), 3_010_576);
        let restored_pk = PublicKey::from_bytes(&pk_bytes).expect("isog v2");
        assert_eq!(restored_pk, pk);
        let restored_sk = SecretKey::from_bytes(&sk_bytes).expect("isgs v1");
        assert_eq!(restored_sk, sk);

        let cache = compile_sender_cache(&pk);
        assert_eq!(cache.rows.len() * 16, 28_334_848);

        let message = *b"0123456789abcdef0123456789ABCDEF";
        let enc_seed = [42u8; 32];
        let ct_cold = encrypt_seeded(&message, &pk, params.noise_rate, &enc_seed, None);
        let ct_cached = encrypt_seeded(&message, &pk, params.noise_rate, &enc_seed, Some(&cache));
        assert_eq!(ct_cold, ct_cached);
        assert_eq!(ct_cold.len(), params.ct_bytes);

        let projected = project_planted(&ct_cold, &sk);
        let bits = unpack_bits(&ct_cold, sk.m).expect("ciphertext");
        let mut naive = vec![0u8; sk.l];
        for (block, rows) in sk.v_rows.iter().enumerate() {
            let mut acc = 0u8;
            for &row in rows {
                acc ^= bits[row as usize];
            }
            naive[block] = acc;
        }
        assert_eq!(projected, naive);
        let (decoded, _corr) = decrypt(&ct_cold, &sk).expect("static256 decrypt");
        assert_eq!(decoded.as_slice(), &message);
    }

    fn hex32(bytes: &[u8; 32]) -> String {
        bytes.iter().map(|byte| format!("{byte:02x}")).collect()
    }
}
