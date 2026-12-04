//! Seeded key generation, encryption, and decryption.

use crate::codec::{self, generator_matrix};
use crate::gf2::{compute_vr1, solve_underdetermined_gf2};
use crate::graphs::sample_planted_graph;
use crate::wire::{self, pack_bits, unpack_bits, DecodedPublicKey, WireError};
use crate::xof::{R1Cursor, XofRng};
use crate::{D1, K, L, M, N, PAYLOAD_BYTES};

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
}

/// XOR of the six `P_tilde` columns selected by each row of `R1`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SenderCache {
    pub m: usize,
    pub rows: Vec<u128>,
}

/// Sample a planted key. `l` must be the hardened check count so `P_tilde` matches `G_ECC`.
pub fn keygen_seeded(
    n: usize,
    m: usize,
    k: usize,
    l: usize,
    min_host_girth: usize,
    seed: &[u8; 32],
) -> (PublicKey, SecretKey) {
    assert_eq!(l, L, "the generator matrix has L rows");
    let mut graph_rng = XofRng::new(GRAPH_DOMAIN, seed);
    let planted = sample_planted_graph(n, m, k, l, min_host_girth, &mut graph_rng);
    let mut seed_rng = XofRng::new(R1_SEED_DOMAIN, seed);
    let mut affine_rng = XofRng::new(AFFINE_DOMAIN, seed);
    let target = generator_matrix();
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
            let sk = SecretKey {
                n,
                m,
                k,
                l,
                v_rows: planted.v_rows,
            };
            return (pk, sk);
        }
    }
    panic!("sparse factor did not have full projected row rank after 16 seeds");
}

pub fn keygen_hardened_seeded(seed: &[u8; 32]) -> (PublicKey, SecretKey) {
    keygen_seeded(N, M, K, L, 8, seed)
}

pub fn keygen_hardened() -> Result<(PublicKey, SecretKey), getrandom::Error> {
    let mut seed = [0u8; 32];
    getrandom::fill(&mut seed)?;
    Ok(keygen_hardened_seeded(&seed))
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
    let x = uniform_bits(&mut rng, pk.n);
    let errors = bernoulli_bits(&mut rng, pk.m, noise_rate);
    let mut syndrome = Vec::with_capacity(pk.m);
    if let Some(cache) = cache {
        assert_eq!(cache.rows.len(), pk.m);
        for (index, row) in pk.h_cols.iter().enumerate() {
            let hx = x[row[0] as usize] ^ x[row[1] as usize] ^ x[row[2] as usize];
            let um = ((cache.rows[index] & mu).count_ones() & 1) as u8;
            syndrome.push(hx ^ um ^ errors[index]);
        }
    } else {
        let y: Vec<u8> = pk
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
    pack_bits(&syndrome)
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
    if sk.l != L || sk.v_rows.len() != sk.l {
        return None;
    }
    let bits = unpack_bits(ct_bytes, sk.m).ok()?;
    let mut raw = [0u8; L];
    for (block, rows) in sk.v_rows.iter().enumerate() {
        let mut acc = 0u8;
        for &row in rows {
            acc ^= *bits.get(row as usize)?;
        }
        raw[block] = acc;
    }
    codec::decode(&raw)
}

fn uniform_bits(rng: &mut XofRng, nbits: usize) -> Vec<u8> {
    let mut packed = vec![0u8; nbits.div_ceil(8)];
    rng.fill_bytes(&mut packed);
    (0..nbits)
        .map(|index| (packed[index / 8] >> (index % 8)) & 1)
        .collect()
}

fn bernoulli_bits(rng: &mut XofRng, nbits: usize, rate: f64) -> Vec<u8> {
    let mut bits = vec![0u8; nbits];
    if rate <= 0.0 {
        return bits;
    }
    for bit in &mut bits {
        if rng.next_f64_unit() < rate {
            *bit = 1;
        }
    }
    bits
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::HARDENED_NOISE_RATE;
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
}
