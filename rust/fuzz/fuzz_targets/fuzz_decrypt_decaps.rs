#![no_main]

use std::sync::OnceLock;

use isograph::kem::{self, KemSecretKey, FO_J_DOMAIN};
use isograph::pke::{self, SenderCache};
use isograph::xof;
use isograph::Preset;
use libfuzzer_sys::fuzz_target;

static EPHEMERAL_CTX: OnceLock<(KemSecretKey, SenderCache)> = OnceLock::new();

fn ctx() -> &'static (KemSecretKey, SenderCache) {
    EPHEMERAL_CTX.get_or_init(|| {
        let (_pk, kem_sk) = kem::keygen_kem_seeded(Preset::Ephemeral, &[101u8; 32]);
        let cache = pke::compile_sender_cache(&kem_sk.pk);
        (kem_sk, cache)
    })
}

fn has_bad_padding(data: &[u8], m: usize) -> bool {
    let rem = m % 8;
    rem != 0 && !data.is_empty() && (data[data.len() - 1] >> rem) != 0
}

fn expected_implicit_reject(z: &[u8; 32], data: &[u8]) -> [u8; 32] {
    let mut j_input = Vec::with_capacity(FO_J_DOMAIN.len() + 32 + data.len());
    j_input.extend_from_slice(FO_J_DOMAIN);
    j_input.extend_from_slice(z);
    j_input.extend_from_slice(data);
    xof::shake256_32(&j_input)
}

fuzz_target!(|data: &[u8]| {
    let (kem_sk, cache) = ctx();
    let params = Preset::Ephemeral.params();

    let (payload, corr_ct, valid_mask) = pke::decrypt_ct(data, &kem_sk.sk);
    assert!(valid_mask == 0x00 || valid_mask == 0xFF);

    let dec = pke::decrypt(data, &kem_sk.sk);
    assert_eq!(dec.is_some(), valid_mask == 0xFF);
    if let Some((dec_bytes, dec_corr)) = dec {
        assert_eq!(dec_bytes.as_slice(), &payload[..params.payload_bytes]);
        assert_eq!(dec_corr, corr_ct);
        assert_eq!(&payload[params.payload_bytes..], &[0u8; 16]);
    }

    let ss = kem::decaps(data, kem_sk, Some(cache));

    if data.len() != params.ct_bytes || has_bad_padding(data, params.m) {
        assert_eq!(valid_mask, 0x00);
        assert_eq!(ss, expected_implicit_reject(&kem_sk.z, data));
    }
});
