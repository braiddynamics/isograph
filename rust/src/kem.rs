//! Implicit-rejection Fujisaki–Okamoto KEM over all three presets:
//! `Ephemeral` (`RS(44,22)`), `Static` (`RS(56,22)`), and `Static256` (dual `RS(60,22)`).

use zeroize::{Zeroize, Zeroizing};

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
        let pk_hash = pk.digest;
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
        let mut message = Zeroizing::new([0u8; MAX_PAYLOAD_BYTES]);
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
#[derive(Clone, PartialEq, Eq)]
pub struct KemSecretKey(KemFields);

#[derive(Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct KemFields {
    pub preset: Preset,
    pub pk: PublicKey,
    pub sk: SecretKey,
    pub pk_hash: [u8; 32],
    pub z: [u8; 32],
}

impl std::ops::Deref for KemSecretKey {
    type Target = KemFields;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
impl KemSecretKey {
    pub fn to_bytes(&self) -> Vec<u8> {
        wire::serialize_kem_secret_key(
            self.preset.params().id,
            &self.z,
            &self.pk_hash,
            &self.pk.to_bytes(),
            &Zeroizing::new(self.sk.to_bytes()),
        )
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut decoded = wire::deserialize_kem_secret_key(bytes)?;
        Ok(Self(KemFields {
            preset: decoded.preset,
            pk: PublicKey::generated(decoded.pk.clone()),
            sk: SecretKey::from_rows(
                decoded.sk.n,
                decoded.sk.m,
                decoded.sk.k,
                decoded.sk.l,
                std::mem::take(&mut decoded.sk.v_rows),
            )?,
            pk_hash: decoded.pk_hash,
            z: decoded.z,
        }))
    }
}

impl Drop for KemFields {
    fn drop(&mut self) {
        self.z.zeroize();
    }
}

pub(crate) fn keygen_kem_seeded_inner(
    preset: Preset,
    seed: &[u8; 32],
) -> (PublicKey, KemSecretKey) {
    let mut pke_seed = Zeroizing::new([0u8; 32]);
    XofRng::new_indexed(KEM_KEYGEN_PKE_DOMAIN, seed, preset.params().id.into())
        .fill_bytes(&mut *pke_seed);
    let mut z = Zeroizing::new([0u8; 32]);
    XofRng::new_indexed(KEM_KEYGEN_Z_DOMAIN, seed, preset.params().id.into()).fill_bytes(&mut *z);
    let (pk, sk) = pke::keygen_preset_seeded_inner(preset, &pke_seed);
    pke_seed.zeroize();
    let pk_hash = pk.digest;
    let kem_sk = KemSecretKey(KemFields {
        preset,
        pk: pk.clone(),
        sk,
        pk_hash,
        z: *z,
    });
    (pk, kem_sk)
}

#[cfg(any(test, feature = "hazmat"))]
pub fn keygen_kem_seeded(preset: Preset, seed: &[u8; 32]) -> (PublicKey, KemSecretKey) {
    keygen_kem_seeded_inner(preset, seed)
}

pub fn keygen_kem(preset: Preset) -> Result<(PublicKey, KemSecretKey), getrandom::Error> {
    let mut seed = Zeroizing::new([0u8; 32]);
    getrandom::fill(&mut *seed)?;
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
    let pk_hash = pk.digest;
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
    if *pk_hash != pk.digest
        || pk.payload_bytes != params.payload_bytes
        || message.len() != params.payload_bytes
        || pk.h_cols.len() != pk.m
        || pk.p_tilde.len() != 2 * pk.l * words_per_row
    {
        return Err(WireError::BadHeader);
    }
    if let Some(c) = cache {
        if c.digest != pk.digest
            || c.m != pk.m
            || c.payload_bytes != params.payload_bytes
            || c.rows.len() != pk.m * words_per_row
        {
            return Err(WireError::BadHeader);
        }
    }
    let (enc_seed, k_bar) = expand_g(pk_hash, message);
    let ciphertext = pke::encrypt_seeded_inner(message, pk, params.noise_weight, &enc_seed, cache);
    let shared = xof::transcript(FO_H_DOMAIN, &*k_bar, &ciphertext);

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
    let pk_hash = pk.digest;
    let mut message = Zeroizing::new([0u8; MAX_PAYLOAD_BYTES]);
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
    let ss_rej = Zeroizing::new(xof::transcript(FO_J_DOMAIN, &kem_sk.z, ciphertext));

    let words_per_row = params.payload_bytes / 16;
    let valid_cache = cache.filter(|c| {
        c.digest == kem_sk.pk.digest
            && c.m == kem_sk.pk.m
            && c.payload_bytes == params.payload_bytes
            && c.rows.len() == kem_sk.pk.m * words_per_row
    });

    let (payload, _corrections, valid_mask) = pke::decrypt_ct(ciphertext, &kem_sk.sk);
    let mut message = Zeroizing::new(payload);

    for byte in message.iter_mut() {
        *byte &= valid_mask;
    }
    let msg_slice = &message[..params.payload_bytes];
    let (enc_seed, k_bar) = expand_g(&kem_sk.pk_hash, msg_slice);
    let candidate = Zeroizing::new(pke::encrypt_seeded_inner(
        msg_slice,
        &kem_sk.pk,
        params.noise_weight,
        &enc_seed,
        valid_cache,
    ));
    let ss_ok = Zeroizing::new(xof::transcript(FO_H_DOMAIN, &*k_bar, ciphertext));
    let mask = ct_equal_ct(ciphertext, &candidate) & valid_mask;
    let mut shared = [0u8; SHARED_SECRET_BYTES];
    for index in 0..SHARED_SECRET_BYTES {
        shared[index] = (ss_ok[index] & mask) | (ss_rej[index] & !mask);
    }
    message.zeroize();

    shared
}

fn expand_g(pk_hash: &[u8; 32], message: &[u8]) -> (Zeroizing<[u8; 32]>, Zeroizing<[u8; 32]>) {
    let mut input = Zeroizing::new(Vec::with_capacity(FO_G_DOMAIN.len() + 32 + message.len()));
    input.extend_from_slice(FO_G_DOMAIN);
    input.extend_from_slice(pk_hash);
    input.extend_from_slice(message);
    let mut squeezed = Zeroizing::new([0u8; 64]);
    xof::shake256_read(&input, &mut *squeezed);
    let mut enc_seed = Zeroizing::new([0u8; 32]);
    enc_seed.copy_from_slice(&squeezed[..32]);
    let mut k_bar = Zeroizing::new([0u8; 32]);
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

    // Keep a full RS44 word but use repeated triples and pair rows whose
    // cache parities realize one nonzero message. No test preset in release builds.
    #[test]
    fn small_fo_integration() {
        let p = Preset::Fixture.params();
        let make = |seed| wire::DecodedPublicKey {
            n: p.n,
            m: p.m,
            l: p.l,
            d1: p.d1,
            payload_bytes: 16,
            h_cols: vec![[0, 1, 2]; p.m],
            r_seed: [seed; 32],
            p_tilde: (0..2 * p.l).map(|i| i as u128).collect(),
        };
        let fields = make(42);
        let bytes = wire::serialize_public_key(
            p.n,
            p.m,
            p.l,
            p.d1,
            p.payload_bytes,
            &fields.r_seed,
            &fields.p_tilde,
            &fields.h_cols,
        );
        assert_eq!(bytes.len(), p.pk_bytes);
        let pk = PublicKey::from_bytes(&bytes).unwrap();
        assert_eq!(pk.to_bytes(), bytes);
        let public = KemPublicKey::new(pk.clone()).with_cache();
        let cache = public.cache.as_ref().unwrap();
        let mut pools = [Vec::new(), Vec::new()];
        for (i, &word) in cache.rows.iter().enumerate() {
            pools[(word & 1) as usize].push(i as u32);
        }
        let msg = 1u128.to_be_bytes();
        let rows = crate::codec::encode_for(44, &msg)
            .into_iter()
            .map(|b| {
                let i = usize::from(pools[1].len() > pools[0].len());
                vec![
                    pools[i].pop().unwrap(),
                    pools[i ^ (b as usize)].pop().unwrap(),
                ]
            })
            .collect();
        let sk = SecretKey::from_rows(p.n, p.m, p.k, p.l, rows).unwrap();
        let sk = SecretKey::from_bytes(&sk.to_bytes()).unwrap();
        let secret = KemSecretKey(KemFields {
            preset: Preset::Fixture,
            pk: pk.clone(),
            sk,
            pk_hash: pk.digest,
            z: [7; 32],
        });
        let secret = KemSecretKey::from_bytes(&secret.to_bytes()).unwrap();
        let (mut ct, ss) = public.encaps_seeded(&msg).unwrap();
        assert_eq!(decaps(&ct, &secret, Some(cache)), ss);
        let mut stale = cache.clone();
        stale.digest[0] ^= 1;
        assert_eq!(decaps(&ct, &secret, Some(&stale)), ss);
        ct[0] ^= 1;
        assert_eq!(
            decaps(&ct, &secret, Some(cache)),
            rejection_secret(&secret.z, &ct)
        );
        assert_eq!(
            decaps(&[], &secret, Some(cache)),
            rejection_secret(&secret.z, &[])
        );
        assert!(encaps(&pk, Some(cache)).is_ok());
        assert!(public.encaps().is_ok());
    }

    #[test]
    fn stale_cache_is_rejected_or_recomputed() {
        let p = Preset::Fixture.params();
        let make = |seed| {
            PublicKey::generated(wire::DecodedPublicKey {
                n: p.n,
                m: p.m,
                l: p.l,
                d1: p.d1,
                payload_bytes: 16,
                h_cols: vec![[0, 1, 2]; p.m],
                r_seed: [seed; 32],
                p_tilde: (0..2 * p.l).map(|i| i as u128).collect(),
            })
        };
        let pk = make(42);
        let stale = pke::compile_sender_cache(&make(43));
        let msg = 1u128.to_be_bytes();
        assert!(encaps_seeded(&pk, &msg, Some(&stale)).is_err());
        assert_eq!(
            pke::encrypt_seeded(&msg, &pk, 1, &[1; 32], Some(&stale)),
            pke::encrypt_seeded(&msg, &pk, 1, &[1; 32], None)
        );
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

impl std::fmt::Debug for KemSecretKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("KemSecretKey(REDACTED)")
    }
}
impl zeroize::ZeroizeOnDrop for KemSecretKey {}
