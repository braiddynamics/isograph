//! Implicit-rejection Fujisaki–Okamoto KEM over all three presets:
//! `Ephemeral` (`RS(40,22)`), `Static` (`RS(48,22)`), and `Static256` (dual `RS(60,22)`).

use zeroize::Zeroize;

use crate::pke::{self, PublicKey, SecretKey, SenderCache};
use crate::wire::{self, WireError};
use crate::xof::{self, XofRng};
use crate::{Preset, MAX_PAYLOAD_BYTES};

pub const SHARED_SECRET_BYTES: usize = 32;
pub const FO_G_DOMAIN: &[u8] = b"Isograph FO G v1\x00";
pub const FO_H_DOMAIN: &[u8] = b"Isograph FO H v1\x00";
pub const FO_J_DOMAIN: &[u8] = b"Isograph FO J v1\x00";
pub const KEM_KEYGEN_PKE_DOMAIN: &[u8] = b"Isograph KEM KeyGen PKE v1\x00";
pub const KEM_KEYGEN_Z_DOMAIN: &[u8] = b"Isograph KEM KeyGen Z v1\x00";

#[derive(Debug)]
pub enum KemError {
    Random(getrandom::Error),
    Wire(WireError),
}

impl std::fmt::Display for KemError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Random(err) => write!(f, "OS randomness failure: {err}"),
            Self::Wire(err) => write!(f, "wire error: {err}"),
        }
    }
}

impl std::error::Error for KemError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Random(_) => None,
            Self::Wire(err) => Some(err),
        }
    }
}

impl From<WireError> for KemError {
    fn from(err: WireError) -> Self {
        Self::Wire(err)
    }
}

/// Public key, its SHAKE-256 digest, and an optional sender cache.
#[derive(Debug, Clone)]
pub struct KemPublicKey {
    pub pk: PublicKey,
    pub pk_hash: [u8; 32],
    pub cache: Option<SenderCache>,
}

impl KemPublicKey {
    pub fn new(pk: PublicKey) -> Self {
        let pk_hash = xof::shake256_32(&pk.to_bytes());
        Self {
            pk,
            pk_hash,
            cache: None,
        }
    }

    pub fn with_cache(mut self) -> Self {
        self.cache = Some(pke::compile_sender_cache(&self.pk));
        self
    }

    #[cfg(any(test, feature = "hazmat"))]
    pub fn encaps_seeded(
        &self,
        message: &[u8],
    ) -> Result<(Vec<u8>, [u8; SHARED_SECRET_BYTES]), WireError> {
        encaps_seeded_with_hash_inner(&self.pk, &self.pk_hash, message, self.cache.as_ref())
    }

    pub fn encaps(&self) -> Result<(Vec<u8>, [u8; SHARED_SECRET_BYTES]), KemError> {
        let preset = Preset::from_dims(self.pk.n, self.pk.m, self.pk.l, self.pk.d1)
            .ok_or(WireError::BadHeader)?;
        let payload_bytes = preset.params().payload_bytes;
        if self.pk.payload_bytes != payload_bytes {
            return Err(KemError::Wire(WireError::BadHeader));
        }
        let mut message = [0u8; MAX_PAYLOAD_BYTES];
        getrandom::fill(&mut message[..payload_bytes]).map_err(KemError::Random)?;
        let result = encaps_seeded_with_hash_inner(
            &self.pk,
            &self.pk_hash,
            &message[..payload_bytes],
            self.cache.as_ref(),
        )
        .map_err(KemError::Wire);
        message.zeroize();
        result
    }
}

/// Expanded KEM secret key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KemSecretKey {
    pub preset: Preset,
    pub pk: PublicKey,
    pub sk: SecretKey,
    pub pk_hash: [u8; 32],
    pub z: [u8; 32],
}

impl KemSecretKey {
    pub fn to_bytes(&self) -> Vec<u8> {
        wire::serialize_kem_secret_key(
            self.preset.params().id,
            &self.z,
            &self.pk_hash,
            &self.pk.to_bytes(),
            &self.sk.to_bytes(),
        )
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let decoded = wire::deserialize_kem_secret_key(bytes)?;
        Ok(Self {
            preset: decoded.preset,
            pk: PublicKey {
                n: decoded.pk.n,
                m: decoded.pk.m,
                l: decoded.pk.l,
                d1: decoded.pk.d1,
                payload_bytes: decoded.pk.payload_bytes,
                h_cols: decoded.pk.h_cols,
                r_seed: decoded.pk.r_seed,
                p_tilde: decoded.pk.p_tilde,
            },
            sk: SecretKey::from_rows(
                decoded.sk.n,
                decoded.sk.m,
                decoded.sk.k,
                decoded.sk.l,
                decoded.sk.v_rows,
            ),
            pk_hash: decoded.pk_hash,
            z: decoded.z,
        })
    }
}

impl Drop for KemSecretKey {
    fn drop(&mut self) {
        self.z.zeroize();
        self.sk.zeroize();
    }
}

pub(crate) fn keygen_kem_seeded_inner(
    preset: Preset,
    seed: &[u8; 32],
) -> (PublicKey, KemSecretKey) {
    let mut pke_seed = [0u8; 32];
    XofRng::new(KEM_KEYGEN_PKE_DOMAIN, seed).fill_bytes(&mut pke_seed);
    let mut z = [0u8; 32];
    XofRng::new(KEM_KEYGEN_Z_DOMAIN, seed).fill_bytes(&mut z);
    let (pk, sk) = pke::keygen_preset_seeded_inner(preset, &pke_seed);
    pke_seed.zeroize();
    let pk_hash = xof::shake256_32(&pk.to_bytes());
    let kem_sk = KemSecretKey {
        preset,
        pk: pk.clone(),
        sk,
        pk_hash,
        z,
    };
    (pk, kem_sk)
}

#[cfg(any(test, feature = "hazmat"))]
pub fn keygen_kem_seeded(preset: Preset, seed: &[u8; 32]) -> (PublicKey, KemSecretKey) {
    keygen_kem_seeded_inner(preset, seed)
}

pub fn keygen_kem(preset: Preset) -> Result<(PublicKey, KemSecretKey), getrandom::Error> {
    let mut seed = [0u8; 32];
    getrandom::fill(&mut seed)?;
    let pair = keygen_kem_seeded_inner(preset, &seed);
    seed.zeroize();
    Ok(pair)
}

#[cfg(any(test, feature = "hazmat"))]
pub fn encaps_seeded(
    pk: &PublicKey,
    message: &[u8],
    cache: Option<&SenderCache>,
) -> Result<(Vec<u8>, [u8; SHARED_SECRET_BYTES]), WireError> {
    let pk_hash = xof::shake256_32(&pk.to_bytes());
    encaps_seeded_with_hash_inner(pk, &pk_hash, message, cache)
}

#[cfg(any(test, feature = "hazmat"))]
pub fn encaps_seeded_with_hash(
    pk: &PublicKey,
    pk_hash: &[u8; 32],
    message: &[u8],
    cache: Option<&SenderCache>,
) -> Result<(Vec<u8>, [u8; SHARED_SECRET_BYTES]), WireError> {
    encaps_seeded_with_hash_inner(pk, pk_hash, message, cache)
}

pub(crate) fn encaps_seeded_with_hash_inner(
    pk: &PublicKey,
    pk_hash: &[u8; 32],
    message: &[u8],
    cache: Option<&SenderCache>,
) -> Result<(Vec<u8>, [u8; SHARED_SECRET_BYTES]), WireError> {
    let preset = Preset::from_dims(pk.n, pk.m, pk.l, pk.d1).ok_or(WireError::BadHeader)?;
    let params = preset.params();
    let words_per_row = params.payload_bytes / 16;
    if pk.payload_bytes != params.payload_bytes
        || message.len() != params.payload_bytes
        || pk.h_cols.len() != pk.m
        || pk.p_tilde.len() != 2 * pk.l * words_per_row
    {
        return Err(WireError::BadHeader);
    }
    if let Some(c) = cache {
        if c.m != pk.m
            || c.payload_bytes != params.payload_bytes
            || c.rows.len() != pk.m * words_per_row
        {
            return Err(WireError::BadHeader);
        }
    }
    let mut g_input = Vec::with_capacity(FO_G_DOMAIN.len() + 32 + message.len());
    g_input.extend_from_slice(FO_G_DOMAIN);
    g_input.extend_from_slice(pk_hash);
    g_input.extend_from_slice(message);
    let mut squeezed = [0u8; 64];
    xof::shake256_read(&g_input, &mut squeezed);
    let mut enc_seed = [0u8; 32];
    enc_seed.copy_from_slice(&squeezed[..32]);
    let mut k_bar = [0u8; 32];
    k_bar.copy_from_slice(&squeezed[32..]);
    let ciphertext = pke::encrypt_seeded_inner(message, pk, params.noise_weight, &enc_seed, cache);
    let mut h_input = Vec::with_capacity(FO_H_DOMAIN.len() + 32 + ciphertext.len());
    h_input.extend_from_slice(FO_H_DOMAIN);
    h_input.extend_from_slice(&k_bar);
    h_input.extend_from_slice(&ciphertext);
    let shared = xof::shake256_32(&h_input);
    g_input.zeroize();
    squeezed.zeroize();
    enc_seed.zeroize();
    k_bar.zeroize();
    h_input.zeroize();
    Ok((ciphertext, shared))
}

pub fn encaps(
    pk: &PublicKey,
    cache: Option<&SenderCache>,
) -> Result<(Vec<u8>, [u8; SHARED_SECRET_BYTES]), KemError> {
    let preset = Preset::from_dims(pk.n, pk.m, pk.l, pk.d1).ok_or(WireError::BadHeader)?;
    let params = preset.params();
    let words_per_row = params.payload_bytes / 16;
    if pk.payload_bytes != params.payload_bytes
        || pk.h_cols.len() != pk.m
        || pk.p_tilde.len() != 2 * pk.l * words_per_row
    {
        return Err(KemError::Wire(WireError::BadHeader));
    }
    let payload_bytes = params.payload_bytes;
    let pk_hash = xof::shake256_32(&pk.to_bytes());
    let mut message = [0u8; MAX_PAYLOAD_BYTES];
    getrandom::fill(&mut message[..payload_bytes]).map_err(KemError::Random)?;
    let result = encaps_seeded_with_hash_inner(pk, &pk_hash, &message[..payload_bytes], cache)
        .map_err(KemError::Wire);
    message.zeroize();
    result
}

pub fn decaps(
    ciphertext: &[u8],
    kem_sk: &KemSecretKey,
    cache: Option<&SenderCache>,
) -> [u8; SHARED_SECRET_BYTES] {
    let params = kem_sk.preset.params();
    let mut rejection_input = Vec::with_capacity(FO_J_DOMAIN.len() + 32 + ciphertext.len());
    rejection_input.extend_from_slice(FO_J_DOMAIN);
    rejection_input.extend_from_slice(&kem_sk.z);
    rejection_input.extend_from_slice(ciphertext);
    let mut ss_rej = xof::shake256_32(&rejection_input);

    let words_per_row = params.payload_bytes / 16;
    let valid_cache = cache.filter(|c| {
        c.m == kem_sk.pk.m
            && c.payload_bytes == params.payload_bytes
            && c.rows.len() == kem_sk.pk.m * words_per_row
    });

    let (payload, _corrections, valid_mask) = pke::decrypt_ct(ciphertext, &kem_sk.sk);
    let mut message = payload;
    for byte in &mut message {
        *byte &= valid_mask;
    }
    let msg_slice = &message[..params.payload_bytes];
    let (mut enc_seed, mut k_bar) = expand_g(&kem_sk.pk_hash, msg_slice);
    let candidate = pke::encrypt_seeded_inner(
        msg_slice,
        &kem_sk.pk,
        params.noise_weight,
        &enc_seed,
        valid_cache,
    );
    let mut accept_input = Vec::with_capacity(FO_H_DOMAIN.len() + 32 + ciphertext.len());
    accept_input.extend_from_slice(FO_H_DOMAIN);
    accept_input.extend_from_slice(&k_bar);
    accept_input.extend_from_slice(ciphertext);
    let mut ss_ok = xof::shake256_32(&accept_input);
    let mask = ct_equal_ct(ciphertext, &candidate) & valid_mask;
    let mut shared = [0u8; SHARED_SECRET_BYTES];
    for index in 0..SHARED_SECRET_BYTES {
        shared[index] = (ss_ok[index] & mask) | (ss_rej[index] & !mask);
    }
    message.zeroize();
    enc_seed.zeroize();
    k_bar.zeroize();
    rejection_input.zeroize();
    accept_input.zeroize();
    ss_ok.zeroize();
    ss_rej.zeroize();
    shared
}

fn expand_g(pk_hash: &[u8; 32], message: &[u8]) -> ([u8; 32], [u8; 32]) {
    let mut input = Vec::with_capacity(FO_G_DOMAIN.len() + 32 + message.len());
    input.extend_from_slice(FO_G_DOMAIN);
    input.extend_from_slice(pk_hash);
    input.extend_from_slice(message);
    let mut squeezed = [0u8; 64];
    xof::shake256_read(&input, &mut squeezed);
    let mut enc_seed = [0u8; 32];
    enc_seed.copy_from_slice(&squeezed[..32]);
    let mut k_bar = [0u8; 32];
    k_bar.copy_from_slice(&squeezed[32..]);
    input.zeroize();
    squeezed.zeroize();
    (enc_seed, k_bar)
}

/// `0xFF` when the slices are equal, `0x00` otherwise. The accumulator is an XOR-OR fold.
pub fn ct_equal_ct(left: &[u8], right: &[u8]) -> u8 {
    let mut acc = u8::from(left.len() != right.len());
    for (lhs, rhs) in left.iter().zip(right.iter()) {
        acc |= lhs ^ rhs;
    }
    let acc = u32::from(acc);
    let nonzero = (acc | acc.wrapping_neg()) >> 31;
    core::hint::black_box((nonzero as u8).wrapping_sub(1))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::xof::shake256_32;

    fn rejection_secret(z: &[u8; 32], ciphertext: &[u8]) -> [u8; 32] {
        let mut input = Vec::with_capacity(FO_J_DOMAIN.len() + 32 + ciphertext.len());
        input.extend_from_slice(FO_J_DOMAIN);
        input.extend_from_slice(z);
        input.extend_from_slice(ciphertext);
        shake256_32(&input)
    }

    fn exercise(preset: Preset) {
        let params = preset.params();
        let (pk, kem_sk) = keygen_kem_seeded(preset, &[params.id; 32]);
        let restored = KemSecretKey::from_bytes(&kem_sk.to_bytes()).expect("isgk");
        assert_eq!(restored, kem_sk);
        let wrapped = KemPublicKey::new(pk.clone());
        let cached = KemPublicKey::new(pk.clone()).with_cache();
        for trial in 0..10u8 {
            let mut message = vec![0u8; params.payload_bytes];
            message[0] = trial;
            message[params.payload_bytes - 1] = params.id;
            let (cold_ct, cold_ss) = wrapped.encaps_seeded(&message).expect("cold encaps");
            let (cached_ct, cached_ss) = cached.encaps_seeded(&message).expect("cached encaps");
            assert_eq!(cold_ct, cached_ct);
            assert_eq!(cold_ss, cached_ss);
            assert_eq!(decaps(&cold_ct, &kem_sk, None), cold_ss);
            assert_eq!(
                decaps(&cached_ct, &kem_sk, cached.cache.as_ref()),
                cached_ss
            );

            let mut flipped = cold_ct.clone();
            let flip_at = trial as usize % flipped.len();
            flipped[flip_at] ^= 1;
            let rejected = decaps(&flipped, &kem_sk, None);
            assert_eq!(rejected, rejection_secret(&kem_sk.z, &flipped));
            assert_ne!(rejected, cold_ss);

            let truncated = &cold_ct[..cold_ct.len() - 1];
            assert_eq!(
                decaps(truncated, &kem_sk, None),
                rejection_secret(&kem_sk.z, truncated)
            );
            assert_eq!(decaps(&[], &kem_sk, None), rejection_secret(&kem_sk.z, &[]));
        }
    }

    #[test]
    fn fo_kem_round_trips_and_implicitly_rejects_on_all_presets() {
        exercise(Preset::Ephemeral);
        exercise(Preset::Static);
        exercise(Preset::Static256);
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    #[kani::proof]
    fn kani_ct_equal_ct_spec() {
        let a: [u8; 16] = kani::any();
        let b: [u8; 16] = kani::any();
        assert_eq!(ct_equal_ct(&a, &b), if a == b { 0xFF } else { 0x00 });
    }
}
