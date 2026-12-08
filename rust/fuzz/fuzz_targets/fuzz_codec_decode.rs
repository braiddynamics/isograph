#![no_main]

use isograph::codec;
use isograph::{MAX_PAYLOAD_BYTES, PAYLOAD_BYTES};
use libfuzzer_sys::fuzz_target;

fn unpack_zero_padded(bytes: &[u8], total_bits: usize) -> Vec<u8> {
    let mut bits = vec![0u8; total_bits];
    for (idx, slot) in bits.iter_mut().enumerate() {
        let byte_idx = idx / 8;
        if byte_idx < bytes.len() {
            *slot = (bytes[byte_idx] >> (idx % 8)) & 1;
        }
    }
    bits
}

fuzz_target!(|data: &[u8]| {
    let (&selector, rest) = match data.split_first() {
        Some(pair) => pair,
        None => return,
    };

    match selector % 3 {
        0 => {
            // Ephemeral: RS(40, 22), L = 1280 bits
            let bits = unpack_zero_padded(rest, 40 * 32);
            let mut wrapped = [0u8; MAX_PAYLOAD_BYTES];
            let (payload, _corr, valid_mask) = codec::decode_for_ct(40, &bits);
            assert!(valid_mask == 0x00 || valid_mask == 0xFF);
            if valid_mask == 0xFF {
                wrapped[..PAYLOAD_BYTES].copy_from_slice(&payload);
                assert_eq!(&wrapped[PAYLOAD_BYTES..], &[0u8; PAYLOAD_BYTES]);
                let reencoded = codec::encode_for(40, &payload);
                assert_eq!(reencoded.len(), 40 * 32);
                assert!(reencoded.iter().all(|&b| b <= 1));
                let (rt_payload, rt_corr, rt_valid) = codec::decode_for_ct(40, &reencoded);
                assert_eq!(rt_valid, 0xFF);
                assert_eq!(rt_corr, 0);
                assert_eq!(rt_payload, payload);
            }
        }
        1 => {
            // Static: RS(48, 22), L = 1536 bits
            let bits = unpack_zero_padded(rest, 48 * 32);
            let mut wrapped = [0u8; MAX_PAYLOAD_BYTES];
            let (payload, _corr, valid_mask) = codec::decode_for_ct(48, &bits);
            assert!(valid_mask == 0x00 || valid_mask == 0xFF);
            if valid_mask == 0xFF {
                wrapped[..PAYLOAD_BYTES].copy_from_slice(&payload);
                assert_eq!(&wrapped[PAYLOAD_BYTES..], &[0u8; PAYLOAD_BYTES]);
                let reencoded = codec::encode_for(48, &payload);
                assert_eq!(reencoded.len(), 48 * 32);
                assert!(reencoded.iter().all(|&b| b <= 1));
                let (rt_payload, rt_corr, rt_valid) = codec::decode_for_ct(48, &reencoded);
                assert_eq!(rt_valid, 0xFF);
                assert_eq!(rt_corr, 0);
                assert_eq!(rt_payload, payload);
            }
        }
        _ => {
            // Static256: dual RS(60, 22), L = 3840 bits
            let bits = unpack_zero_padded(rest, 2 * 60 * 32);
            let (payload, _corr, valid_mask) = codec::decode_dual_for_ct(60, &bits);
            assert!(valid_mask == 0x00 || valid_mask == 0xFF);
            if valid_mask == 0xFF {
                let reencoded = codec::encode_dual_for(60, &payload);
                assert_eq!(reencoded.len(), 2 * 60 * 32);
                assert!(reencoded.iter().all(|&b| b <= 1));
                let (rt_payload, rt_corr, rt_valid) = codec::decode_dual_for_ct(60, &reencoded);
                assert_eq!(rt_valid, 0xFF);
                assert_eq!(rt_corr, 0);
                assert_eq!(rt_payload, payload);
            }
        }
    }
});
