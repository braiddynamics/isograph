//! Seeded key generation, encryption, and decryption.

use zeroize::Zeroize;

use crate::codec::{self, generator_matrix_for};
use crate::gf2::{compute_vr1, solve_underdetermined_gf2};
use crate::graphs::sample_planted_graph;
use crate::wire::{self, pack_bits, DecodedPublicKey, WireError};
use crate::xof::{R1Cursor, XofRng};
use crate::{Preset, D1, PAYLOAD_BYTES};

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
    pub h_cols: Vec<[u16; 3]>,
    pub r_seed: [u8; 32],
    pub p_tilde: Vec<u128>,
}

impl PublicKey {
    pub fn to_bytes(&self) -> Vec<u8> {
        wire::serialize_public_key(
            self.n,
            self.m,
            self.l,
            self.d1,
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
            r_seed,
            p_tilde,
            h_cols,
        } = wire::deserialize_public_key(bytes)?;
        Ok(Self {
            n,
            m,
            l,
            d1,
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
    pub rows: Vec<u128>,
}

/// Sample a planted key for `Preset::Ephemeral` or `Preset::Static`.
pub fn keygen_seeded(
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
    let target = generator_matrix_for(params.rs_n_out);
    let t = 2 * l;
    for _ in 0..16 {
        let mut r_seed = [0u8; 32];
        seed_rng.fill_bytes(&mut r_seed);
        let r1 = crate::xof::expand_r1_sparse(&r_seed, m, t, D1);
        let flat = compute_vr1(&planted.v_rows, &r1, t);
        let stride = t.div_ceil(64);
        let system: Vec<Vec<u64>> = flat.chunks(stride).map(<[u64]>::to_vec).collect();
        if let Some(p_tilde) = solve_underdetermined_gf2(&system, t, &target, &mut affine_rng) {
            let pk = PublicKey {
                n,
                m,
                l,
                d1: D1,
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

pub fn keygen_preset_seeded(preset: Preset, seed: &[u8; 32]) -> (PublicKey, SecretKey) {
    let params = preset.params();
    keygen_seeded(params.n, params.m, params.k, params.l, 8, seed)
}

pub fn keygen_preset(preset: Preset) -> Result<(PublicKey, SecretKey), getrandom::Error> {
    let mut seed = [0u8; 32];
    getrandom::fill(&mut seed)?;
    Ok(keygen_preset_seeded(preset, &seed))
}

pub fn keygen_hardened_seeded(seed: &[u8; 32]) -> (PublicKey, SecretKey) {
    keygen_preset_seeded(Preset::Ephemeral, seed)
}

pub fn keygen_hardened() -> Result<(PublicKey, SecretKey), getrandom::Error> {
    keygen_preset(Preset::Ephemeral)
}

pub fn keygen_static_seeded(seed: &[u8; 32]) -> (PublicKey, SecretKey) {
    keygen_preset_seeded(Preset::Static, seed)
}

pub fn keygen_static() -> Result<(PublicKey, SecretKey), getrandom::Error> {
    keygen_preset(Preset::Static)
}

pub fn compile_sender_cache(pk: &PublicKey) -> SenderCache {
    assert_eq!(pk.d1, D1);
    assert_eq!(pk.p_tilde.len(), 2 * pk.l);
    let mut rows = Vec::with_capacity(pk.m);
    for support in R1Cursor::new(&pk.r_seed, pk.m, pk.p_tilde.len(), pk.d1) {
        let mut acc = 0u128;
        for &col in &support {
            acc ^= pk.p_tilde[col as usize];
        }
        rows.push(acc);
    }
    SenderCache { m: pk.m, rows }
}

pub fn encrypt_seeded(
    payload: &[u8; PAYLOAD_BYTES],
    pk: &PublicKey,
    noise_rate: f64,
    seed: &[u8; 32],
    cache: Option<&SenderCache>,
) -> Vec<u8> {
    assert_eq!(pk.h_cols.len(), pk.m);
    assert_eq!(pk.p_tilde.len(), 2 * pk.l);
    let mu = u128::from_be_bytes(*payload);
    let mut rng = XofRng::new(ENCRYPT_DOMAIN, seed);
    let mut x = uniform_bits(&mut rng, pk.n);
    let mut errors = bernoulli_bits(&mut rng, pk.m, noise_rate);
    let mut syndrome = Vec::with_capacity(pk.m);
    let mut y = Vec::new();
    if let Some(cache) = cache {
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
            .zip(R1Cursor::new(&pk.r_seed, pk.m, pk.p_tilde.len(), pk.d1))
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
    let packed = pack_bits(&syndrome);
    x.zeroize();
    errors.zeroize();
    y.zeroize();
    syndrome.zeroize();
    packed
}

pub fn encrypt(
    payload: &[u8; PAYLOAD_BYTES],
    pk: &PublicKey,
    noise_rate: f64,
    cache: Option<&SenderCache>,
) -> Result<Vec<u8>, getrandom::Error> {
    let mut seed = [0u8; 32];
    getrandom::fill(&mut seed)?;
    Ok(encrypt_seeded(payload, pk, noise_rate, &seed, cache))
}

pub fn decrypt(ct_bytes: &[u8], sk: &SecretKey) -> Option<([u8; PAYLOAD_BYTES], usize)> {
    let (payload, corrections, valid_mask) = decrypt_ct(ct_bytes, sk);
    if valid_mask == 0xFF {
        Some((payload, corrections))
    } else {
        None
    }
}

/// Oblivious projection of the ciphertext onto the planted checks, then constant-time decode.
pub fn decrypt_ct(ct_bytes: &[u8], sk: &SecretKey) -> ([u8; PAYLOAD_BYTES], usize, u8) {
    if sk.l == 0 || !sk.l.is_multiple_of(32) || Preset::from_dims(sk.n, sk.m, sk.l, D1).is_none() {
        return ([0; PAYLOAD_BYTES], 0, 0);
    }
    if ct_bytes.len() != sk.m.div_ceil(8) || !ciphertext_padding_clear(ct_bytes, sk.m) {
        return ([0; PAYLOAD_BYTES], 0, 0);
    }
    let rs_n_out = sk.l / 32;
    let mut raw = project_planted(ct_bytes, sk);
    let decoded = codec::decode_for_ct(rs_n_out, &raw);
    raw.zeroize();
    decoded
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
    nonzero.wrapping_sub(1)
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
            assert_eq!(decoded.0, payload);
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
        assert_eq!(decrypt(&os_ct, &sk).expect("os decrypt").0, os_payload);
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
            assert_eq!(decrypt(&ct, &sk).expect("decrypt").0, message);
        }
    }

    fn hex32(bytes: &[u8; 32]) -> String {
        bytes.iter().map(|byte| format!("{byte:02x}")).collect()
    }
}
