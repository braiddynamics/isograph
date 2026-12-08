#![no_main]

use isograph::PublicKey;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if let Ok(pk) = PublicKey::from_bytes(data) {
        assert_eq!(PublicKey::from_bytes(&pk.to_bytes()), Ok(pk));
    }
});
