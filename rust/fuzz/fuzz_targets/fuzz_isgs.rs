#![no_main]

use isograph::SecretKey;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if let Ok(sk) = SecretKey::from_bytes(data) {
        assert_eq!(SecretKey::from_bytes(&sk.to_bytes()), Ok(sk));
    }
});
