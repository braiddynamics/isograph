//! Seeded key generation, encryption, and decryption.

use zeroize::{Zeroize, Zeroizing};

use crate::codec::{self, generator_matrix_dual_for, generator_matrix_for};
use crate::gf2::{compute_vr1, solve_underdetermined_gf2, solve_underdetermined_gf2_256};
use crate::graphs::sample_planted_graph;
use crate::wire::{self, pack_bits, DecodedPublicKey, WireError};
use crate::xof::{R1Cursor, XofRng};
use crate::{Preset, MAX_PAYLOAD_BYTES, PAYLOAD_BYTES};

const GRAPH_DOMAIN: &[u8] = b"Isograph KeyGen Graph v1\x00";
const R1_SEED_DOMAIN: &[u8] = b"Isograph KeyGen R1Seed v1\x00";
const AFFINE_DOMAIN: &[u8] = b"Isograph KeyGen Affine v1\x00";
const ENCRYPT_DOMAIN: &[u8] = b"Isograph Encrypt v2\x00";

/// Sparse-factored public key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PublicKey {
    fields: DecodedPublicKey,
    pub(crate) digest: [u8; 32],
}
impl std::ops::Deref for PublicKey {
    type Target = DecodedPublicKey;
    fn deref(&self) -> &Self::Target {
        &self.fields
    }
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
        Ok(Self {
            fields: wire::deserialize_public_key(bytes)?,
            digest: crate::xof::shake256_32(bytes),
        })
    }
    pub(crate) fn generated(fields: DecodedPublicKey) -> Self {
        let mut pk = Self {
            fields,
            digest: [0; 32],
        };
        pk.digest = crate::xof::shake256_32(&pk.to_bytes());
        pk
    }
}

/// Planted secret checks.
#[derive(Clone, PartialEq, Eq)]
pub struct SecretKey(SecretFields);

/// Read-only access preserves the checked row and owner invariants.
#[derive(Clone, PartialEq, Eq, zeroize::ZeroizeOnDrop)]
#[non_exhaustive]
pub struct SecretFields {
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

impl std::ops::Deref for SecretKey {
    type Target = SecretFields;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
impl SecretKey {
    pub fn from_rows(
        n: usize,
        m: usize,
        k: usize,
        l: usize,
        v_rows: Vec<Vec<u32>>,
    ) -> Result<Self, WireError> {
        let mut rows = Zeroizing::new(v_rows);
        if !(3..=wire::MAX_COLUMNS).contains(&n)
            || m > 4 * wire::MAX_COLUMNS
            || !(1..=255).contains(&k)
            || !(1..=16320).contains(&l)
            || k * l >= m
            || rows.len() != l
            || Preset::from_nml(n, m, l).is_some_and(|p| p.params().k != k)
        {
            return Err(WireError::BadHeader);
        }
        let mut seen = Zeroizing::new(vec![false; m]);
        for block in rows.iter() {
            if block.len() != k {
                return Err(WireError::BadHeader);
            }
            for &row in block {
                if row as usize >= m || std::mem::replace(&mut seen[row as usize], true) {
                    return Err(WireError::BadHeader);
                }
            }
        }
        let v_rows = std::mem::take(&mut *rows);
        let (owner_word, owner_bit) = row_owners(m, &v_rows);
        Ok(Self(SecretFields {
            n,
            m,
            k,
            l,
            v_rows,
            owner_word,
            owner_bit,
        }))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        wire::serialize_secret_key(self.n, self.m, self.k, self.l, &self.v_rows)
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut decoded = wire::deserialize_secret_key(bytes)?;
        Self::from_rows(
            decoded.n,
            decoded.m,
            decoded.k,
            decoded.l,
            std::mem::take(&mut decoded.v_rows),
        )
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

/// XOR of the variable-parity `P_tilde` columns selected by each row of `R1`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SenderCache {
    pub(crate) digest: [u8; 32],
    pub m: usize,
    pub payload_bytes: usize,
    /// Flat row-major words: `m` `u128`s for 16-byte presets, `2 * m` `u128`s for 32-byte presets.
    pub(crate) rows: Vec<u128>,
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
    let preset = Preset::from_nml(n, m, l).expect("n, m, l must name a preset");
    let params = preset.params();
    assert_eq!(k, params.k, "block size does not match the preset");
    let mut graph_rng = XofRng::new_indexed(GRAPH_DOMAIN, seed, params.id.into());
    let mut planted = sample_planted_graph(n, m, k, l, min_host_girth, &mut graph_rng);
    let mut seed_rng = XofRng::new_indexed(R1_SEED_DOMAIN, seed, params.id.into());
    let mut affine_rng = XofRng::new_indexed(AFFINE_DOMAIN, seed, params.id.into());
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
        let r1 = crate::xof::expand_r1_sparse(&r_seed, m, t, params.d1);
        let flat = Zeroizing::new(compute_vr1(&planted.v_rows, &r1, t));
        let stride = t.div_ceil(64);
        let system: Vec<Vec<u64>> = flat.chunks(stride).map(<[u64]>::to_vec).collect();
        let system = Zeroizing::new(system);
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
            let pk = PublicKey::generated(DecodedPublicKey {
                n,
                m,
                l,
                d1: params.d1,
                payload_bytes: params.payload_bytes,
                h_cols: std::mem::take(&mut planted.h_cols),
                r_seed,
                p_tilde,
            });
            let sk = SecretKey::from_rows(n, m, k, l, std::mem::take(&mut planted.v_rows))
                .expect("validated graph");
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
    let mut seed = Zeroizing::new([0u8; 32]);
    getrandom::fill(&mut *seed)?;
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
    assert!(wire::supported_weight(pk.n, pk.m, pk.l, pk.d1));
    let t = 2 * pk.l;
    match pk.payload_bytes {
        PAYLOAD_BYTES => {
            assert_eq!(pk.p_tilde.len(), t);
            let mut rows = Vec::with_capacity(pk.m);
            for (support, len) in R1Cursor::new(&pk.r_seed, pk.m, t, pk.d1) {
                let mut acc = 0u128;
                for &col in &support[..len as usize] {
                    acc ^= pk.p_tilde[col as usize];
                }
                rows.push(acc);
            }
            SenderCache {
                digest: pk.digest,
                m: pk.m,
                payload_bytes: PAYLOAD_BYTES,
                rows,
            }
        }
        MAX_PAYLOAD_BYTES => {
            assert_eq!(pk.p_tilde.len(), 2 * t);
            let mut rows = Vec::with_capacity(2 * pk.m);
            for (support, len) in R1Cursor::new(&pk.r_seed, pk.m, t, pk.d1) {
                let mut acc0 = 0u128;
                let mut acc1 = 0u128;
                for &col in &support[..len as usize] {
                    let base = (col as usize) * 2;
                    acc0 ^= pk.p_tilde[base];
                    acc1 ^= pk.p_tilde[base + 1];
                }
                rows.push(acc0);
                rows.push(acc1);
            }
            SenderCache {
                digest: pk.digest,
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
    noise_weight: usize,
    seed: &[u8; 32],
    cache: Option<&SenderCache>,
) -> Vec<u8> {
    let cache = cache.filter(|c| c.digest == pk.digest);
    assert_eq!(pk.h_cols.len(), pk.m);
    assert_eq!(payload.len(), pk.payload_bytes);
    assert!(noise_weight <= pk.m, "noise_weight exceeds m");
    let t = 2 * pk.l;
    let words_per_row = pk.payload_bytes / 16;
    assert_eq!(pk.p_tilde.len(), t * words_per_row);
    let mut rng = XofRng::new(ENCRYPT_DOMAIN, seed);
    let x = Zeroizing::new(uniform_bits(&mut rng, pk.n));
    let err_words = Zeroizing::new(fixed_weight_words_ct(&mut rng, pk.m, noise_weight));
    let mut syndrome = Zeroizing::new(Vec::with_capacity(pk.m));
    let mut y = Zeroizing::new(Vec::new());
    match pk.payload_bytes {
        PAYLOAD_BYTES => {
            let mu = u128::from_be_bytes(payload.try_into().unwrap());
            if let Some(cache) = cache {
                assert_eq!(cache.payload_bytes, PAYLOAD_BYTES);
                assert_eq!(cache.rows.len(), pk.m);
                for (index, row) in pk.h_cols.iter().enumerate() {
                    let hx = x[row[0] as usize] ^ x[row[1] as usize] ^ x[row[2] as usize];
                    let um = ((cache.rows[index] & mu).count_ones() & 1) as u8;
                    let err = ((err_words[index / 64] >> (index % 64)) & 1) as u8;
                    syndrome.push(hx ^ um ^ err);
                }
            } else {
                *y = pk
                    .p_tilde
                    .iter()
                    .map(|column| ((column & mu).count_ones() & 1) as u8)
                    .collect();
                for (index, (row, (support, len))) in pk
                    .h_cols
                    .iter()
                    .zip(R1Cursor::new(&pk.r_seed, pk.m, t, pk.d1))
                    .enumerate()
                {
                    let hx = x[row[0] as usize] ^ x[row[1] as usize] ^ x[row[2] as usize];
                    let mut um = 0u8;
                    for &col in &support[..len as usize] {
                        um ^= y[col as usize];
                    }
                    let err = ((err_words[index / 64] >> (index % 64)) & 1) as u8;
                    syndrome.push(hx ^ um ^ err);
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
                    let err = ((err_words[index / 64] >> (index % 64)) & 1) as u8;
                    syndrome.push(hx ^ um ^ err);
                }
            } else {
                *y = pk
                    .p_tilde
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .map(|pair| {
                        (((pair[0] & mu0).count_ones() ^ (pair[1] & mu1).count_ones()) & 1) as u8
                    })
                    .collect();
                for (index, (row, (support, len))) in pk
                    .h_cols
                    .iter()
                    .zip(R1Cursor::new(&pk.r_seed, pk.m, t, pk.d1))
                    .enumerate()
                {
                    let hx = x[row[0] as usize] ^ x[row[1] as usize] ^ x[row[2] as usize];
                    let mut um = 0u8;
                    for &col in &support[..len as usize] {
                        um ^= y[col as usize];
                    }
                    let err = ((err_words[index / 64] >> (index % 64)) & 1) as u8;
                    syndrome.push(hx ^ um ^ err);
                }
            }
        }
        other => panic!("unsupported payload width: {other}"),
    }
    pack_bits(&syndrome)
}

#[cfg(any(test, feature = "hazmat"))]
pub fn encrypt_seeded(
    payload: &[u8],
    pk: &PublicKey,
    noise_weight: usize,
    seed: &[u8; 32],
    cache: Option<&SenderCache>,
) -> Vec<u8> {
    encrypt_seeded_inner(payload, pk, noise_weight, seed, cache)
}

pub fn encrypt(
    payload: &[u8],
    pk: &PublicKey,
    noise_weight: usize,
    cache: Option<&SenderCache>,
) -> Result<Vec<u8>, getrandom::Error> {
    let mut seed = Zeroizing::new([0u8; 32]);
    getrandom::fill(&mut *seed)?;
    let ct = encrypt_seeded_inner(payload, pk, noise_weight, &seed, cache);
    seed.zeroize();
    Ok(ct)
}

pub fn decrypt(ct_bytes: &[u8], sk: &SecretKey) -> Option<(Vec<u8>, usize)> {
    let preset = Preset::from_nml(sk.n, sk.m, sk.l)?;
    let (payload, corrections, valid_mask) = decrypt_ct(ct_bytes, sk);
    let payload = Zeroizing::new(payload);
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
    let Some(preset) = Preset::from_nml(sk.n, sk.m, sk.l) else {
        return ([0; MAX_PAYLOAD_BYTES], 0, 0);
    };
    let params = preset.params();
    if sk.owner_word.len() != sk.m
        || sk.owner_bit.len() != sk.m
        || ct_bytes.len() != sk.m.div_ceil(8)
        || !ciphertext_padding_clear(ct_bytes, sk.m)
    {
        return ([0; MAX_PAYLOAD_BYTES], 0, 0);
    }
    let raw = Zeroizing::new(project_planted(ct_bytes, sk));
    let result = match params.payload_bytes {
        PAYLOAD_BYTES => {
            let (mut p16, corr, valid) = codec::decode_for_ct(params.rs_n_out, &raw);
            let mut out = [0u8; MAX_PAYLOAD_BYTES];
            out[..PAYLOAD_BYTES].copy_from_slice(&p16);
            p16.zeroize();
            (out, corr, valid)
        }
        MAX_PAYLOAD_BYTES => codec::decode_dual_for_ct(params.rs_n_out, &raw),
        _ => ([0; MAX_PAYLOAD_BYTES], 0, 0),
    };
    result
}

fn project_planted(ct_bytes: &[u8], sk: &SecretKey) -> Vec<u8> {
    let num_words = sk.l / 64;
    let mut raw_words = Zeroizing::new(vec![0u64; num_words]);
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

fn ct_eq_u32_mask_u32(left: u32, right: u32) -> u32 {
    let diff = left ^ right;
    let nonzero = (diff | diff.wrapping_neg()) >> 31;
    core::hint::black_box(nonzero.wrapping_sub(1))
}

fn select_u32(mask: u32, if_true: u32, if_false: u32) -> u32 {
    (if_true & mask) | (if_false & !mask)
}

/// Pure 192-bit multiply-shift step: `((u0 + u1*2^64 + u2*2^128) * bound) >> 192`.
fn mul_shift_192(u0: u64, u1: u64, u2: u64, bound: u32) -> u32 {
    let b = u128::from(bound);
    let c0 = (u128::from(u0) * b) >> 64;
    let c1 = (u128::from(u1) * b + c0) >> 64;
    ((u128::from(u2) * b + c1) >> 64) as u32
}

/// 192-bit multiply-shift uniform draw in `[0, bound)` (zero `DIV`, TV distance `< 2^-172`).
fn sample_uniform_192(rng: &mut XofRng, bound: u32) -> u32 {
    let u0 = rng.next_u64_le();
    let u1 = rng.next_u64_le();
    let u2 = rng.next_u64_le();
    mul_shift_192(u0, u1, u2, bound)
}

/// Branchless 6-step barrel-shift computing `1u64 << (bit & 63)` with no secret variable shift.
fn ct_bit_u64(bit: u32) -> u64 {
    let mut v = 1u64;
    for step in 0u32..6 {
        let shift = 1u32 << step;
        let flag = u64::from((bit >> step) & 1);
        let mask = core::hint::black_box(0u64.wrapping_sub(flag));
        let shifted = v << shift;
        v = (shifted & mask) | (v & !mask);
    }
    v
}

/// Pure backward Floyd/Sendrier `w`-subset selection + oblivious scatter from pre-drawn offsets
/// `offsets[i] < (m - i)` (consumed in reverse order `i = w-1 ..= 0`).
fn backward_floyd_scatter(offsets: &[u32], m: usize) -> (Vec<u32>, Vec<u64>) {
    let w = offsets.len();
    let mut err_words = vec![0u64; m.div_ceil(64)];
    if w == 0 {
        return (Vec::new(), err_words);
    }
    let mut pos = vec![0u32; w];
    for i in (0..w).rev() {
        let cand = (i as u32) + offsets[i];
        let mut dup_mask = 0u32;
        for &prev in &pos[(i + 1)..w] {
            dup_mask |= ct_eq_u32_mask_u32(cand, prev);
        }
        pos[i] = select_u32(dup_mask, i as u32, cand);
    }
    let mut target_words = Vec::with_capacity(w);
    let mut bit_masks = Vec::with_capacity(w);
    for &p in &pos {
        target_words.push(p >> 6);
        bit_masks.push(ct_bit_u64(p & 63));
    }
    for (word_idx, slot) in err_words.iter_mut().enumerate() {
        let w_idx = word_idx as u32;
        let mut acc = 0u64;
        for i in 0..w {
            acc ^= bit_masks[i] & ct_eq_u32_mask(w_idx, target_words[i]);
        }
        *slot = acc;
    }
    #[cfg(not(kani))]
    {
        target_words.zeroize();
        bit_masks.zeroize();
    }
    (pos, err_words)
}

/// Branchless, division-free, secret-index-free constant-time fixed-weight `w`-subset sampler.
pub(crate) fn fixed_weight_words_ct(rng: &mut XofRng, m: usize, w: usize) -> Vec<u64> {
    assert!(w <= m && m <= u32::MAX as usize);
    if w == 0 {
        return vec![0u64; m.div_ceil(64)];
    }
    let mut offsets = vec![0u32; w];
    for i in (0..w).rev() {
        offsets[i] = sample_uniform_192(rng, (m - i) as u32);
    }
    let (mut pos, err_words) = backward_floyd_scatter(&offsets, m);
    offsets.zeroize();
    pos.zeroize();
    err_words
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
    let mut packed = Zeroizing::new(vec![0u8; nbits.div_ceil(8)]);
    rng.fill_bytes(&mut packed);
    (0..nbits)
        .map(|index| (packed[index / 8] >> (index % 8)) & 1)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::unpack_bits;
    use crate::{D1, HARDENED_NOISE_WEIGHT, L, M, N};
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
        assert_eq!(bytes.len(), 702_236);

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
            let noise = if trial == 0 { 0 } else { HARDENED_NOISE_WEIGHT };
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
            assert_eq!(cold.len(), 23_191);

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
        let os_ct = encrypt(&os_payload, &pk, 0, Some(&cache)).expect("os encrypt");
        assert_eq!(
            decrypt(&os_ct, &sk).expect("os decrypt").0.as_slice(),
            &os_payload
        );
    }

    #[test]
    fn fixed_weight_sampler_has_exact_weight_distinct_indices_and_uniform_marginals() {
        // Exact Hamming weight across 50 seeds on Ephemeral dimensions
        let m = 1_000usize;
        let w = 25usize;
        let mut counts = vec![0u32; m];
        let trials = 2_000u32;
        for seed_idx in 0..trials {
            let mut seed = Zeroizing::new([0u8; 32]);
            seed[..4].copy_from_slice(&seed_idx.to_le_bytes());
            let mut rng = XofRng::new(b"Isograph FixedWeight Test\x00", &seed);
            let words = fixed_weight_words_ct(&mut rng, m, w);
            let total_ones: u32 = words.iter().map(|word| word.count_ones()).sum();
            assert_eq!(total_ones as usize, w);
            // Verify no bits set at index >= m
            for idx in m..(words.len() * 64) {
                assert_eq!((words[idx / 64] >> (idx % 64)) & 1, 0);
            }
            for (idx, slot) in counts.iter_mut().enumerate() {
                *slot += ((words[idx / 64] >> (idx % 64)) & 1) as u32;
            }
        }
        // Expected count per coordinate = trials * w / m = 50; check reasonable range
        let min_c = *counts.iter().min().unwrap();
        let max_c = *counts.iter().max().unwrap();
        assert!(
            min_c >= 20 && max_c <= 85,
            "marginal counts out of range: min={min_c}, max={max_c}"
        );

        // Exact weight on full Ephemeral (m=185_528, w=302) across 50 seeds
        for s in 0u8..50 {
            let mut rng = XofRng::new(ENCRYPT_DOMAIN, &[s; 32]);
            let words = fixed_weight_words_ct(&mut rng, M, HARDENED_NOISE_WEIGHT);
            let total_ones: u32 = words.iter().map(|word| word.count_ones()).sum();
            assert_eq!(total_ones as usize, HARDENED_NOISE_WEIGHT);
        }
        // Edge case w = 0
        let mut rng0 = XofRng::new(ENCRYPT_DOMAIN, &[0u8; 32]);
        let words0 = fixed_weight_words_ct(&mut rng0, M, 0);
        assert!(words0.iter().all(|&word| word == 0));
    }

    #[test]
    fn public_online_entrypoints_never_panic_on_malformed_inputs() {
        assert!(PublicKey::from_bytes(&[]).is_err());
        assert!(
            PublicKey::from_bytes(b"ISOG\x01\x10\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00").is_err()
        );
        assert!(SecretKey::from_bytes(&[]).is_err());
        assert!(SecretKey::from_rows(3, 5, 2, 1, vec![vec![1, 5]]).is_err());
        assert!(SecretKey::from_rows(3, 5, 2, 1, vec![vec![1, 1]]).is_err());
        assert!(SecretKey::from_rows(3, 300, 256, 1, vec![vec![]]).is_err());
        assert!(crate::kem::KemSecretKey::from_bytes(&[]).is_err());
        let bad_pk = PublicKey {
            digest: [0; 32],
            fields: wire::DecodedPublicKey {
                n: N,
                m: M,
                l: L,
                d1: D1,
                payload_bytes: 99,
                h_cols: Vec::new(),
                r_seed: [0u8; 32],
                p_tilde: Vec::new(),
            },
        };
        assert!(crate::kem::encaps(&bad_pk, None).is_err());
        let bad_sk = SecretKey(SecretFields {
            n: N,
            m: M,
            k: crate::K,
            l: L,
            v_rows: Vec::new(),
            owner_word: Vec::new(),
            owner_bit: Vec::new(),
        });
        assert_eq!(decrypt(&[0u8; 10], &bad_sk), None);
        assert_eq!(decrypt_ct(&[0u8; 23_191], &bad_sk).2, 0);
    }

    #[test]
    fn seeded_key_bytes_are_deterministic() {
        use crate::xof::shake256_32;
        let seed = [101u8; 32];
        for preset in [Preset::Ephemeral, Preset::Static] {
            let (pk1, sk1) = keygen_preset_seeded(preset, &seed);
            let (pk2, sk2) = keygen_preset_seeded(preset, &seed);
            assert_eq!(shake256_32(&pk1.to_bytes()), shake256_32(&pk2.to_bytes()));
            assert_eq!(shake256_32(&sk1.to_bytes()), shake256_32(&sk2.to_bytes()));
        }
    }

    #[test]
    fn oblivious_projection_matches_the_secret_xor() {
        let seed = [101u8; 32];
        let message = *b"0123456789abcdef";
        let enc_seed = [7u8; 32];
        for preset in [Preset::Ephemeral, Preset::Static] {
            let (pk, sk) = keygen_preset_seeded(preset, &seed);
            let ct = encrypt_seeded(&message, &pk, preset.params().noise_weight, &enc_seed, None);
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
        let ct_cold = encrypt_seeded(&message, &pk, params.noise_weight, &enc_seed, None);
        let ct_cached = encrypt_seeded(&message, &pk, params.noise_weight, &enc_seed, Some(&cache));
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
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    #[kani::proof]
    fn kani_ct_bit_u64_spec() {
        let bit: u32 = kani::any();
        assert_eq!(ct_bit_u64(bit), 1u64 << (bit & 63));
    }

    #[kani::proof]
    fn kani_ct_eq_and_select_u32() {
        let a: u32 = kani::any();
        let b: u32 = kani::any();
        let m64 = ct_eq_u32_mask(a, b);
        assert_eq!(m64, if a == b { u64::MAX } else { 0 });
        let m32 = ct_eq_u32_mask_u32(a, b);
        assert_eq!(m32, if a == b { u32::MAX } else { 0 });
        let x: u32 = kani::any();
        let y: u32 = kani::any();
        assert_eq!(select_u32(m32, x, y), if a == b { x } else { y });
    }

    #[kani::proof]
    fn kani_multiply_shift_192_bounds() {
        // 1. Symbolic bound in 1..=255 with arbitrary u: u64 and carry < bound:
        //    proves zero u128 overflow and ((u * bound + carry) >> 64) < bound.
        let u: u64 = kani::any();
        let bound_s: u8 = kani::any();
        let carry_s: u8 = kani::any();
        kani::assume(bound_s > 0 && carry_s < bound_s);
        let b = u128::from(bound_s);
        let prod = u128::from(u) * b + u128::from(carry_s);
        assert!(((prod >> 64) as u32) < u32::from(bound_s));

        // 2. Full 3-word mul_shift_192(u0, u1, u2, bound) < bound for arbitrary 192-bit draws
        //    across all v0.8 preset bounds and u32 extremes (1, 185_528, 236_128, 885_464, u32::MAX).
        let u0: u64 = kani::any();
        let u1: u64 = kani::any();
        let u2: u64 = kani::any();
        let b_preset: u32 = kani::any();
        kani::assume(
            b_preset == 1
                || b_preset == 185_528
                || b_preset == 236_128
                || b_preset == 885_464
                || b_preset == u32::MAX,
        );
        assert!(mul_shift_192(u0, u1, u2, b_preset) < b_preset);
    }

    #[kani::proof]
    #[kani::unwind(8)]
    fn kani_backward_floyd_distinct_and_bounded() {
        const M_SMALL: usize = 16;
        const W_SMALL: usize = 4;
        let offsets: [u32; W_SMALL] = kani::any();
        for i in 0..W_SMALL {
            kani::assume(offsets[i] < (M_SMALL - i) as u32);
        }
        let (pos, err_words) = backward_floyd_scatter(&offsets, M_SMALL);
        assert_eq!(pos.len(), W_SMALL);
        for i in 0..W_SMALL {
            assert!((pos[i] as usize) < M_SMALL);
            for j in (i + 1)..W_SMALL {
                assert_ne!(pos[i], pos[j]);
            }
        }
        let pop: u32 = err_words.iter().map(|w| w.count_ones()).sum();
        assert_eq!(pop as usize, W_SMALL);
    }
}

impl std::fmt::Debug for SecretKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("SecretKey(REDACTED)")
    }
}
impl zeroize::ZeroizeOnDrop for SecretKey {}
