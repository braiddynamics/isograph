#![no_main]

use isograph::KemSecretKey;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if let Ok(ksk) = KemSecretKey::from_bytes(data) {
        assert_eq!(KemSecretKey::from_bytes(&ksk.to_bytes()), Ok(ksk));
    }
});
