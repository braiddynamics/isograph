use isograph::{pke, Preset};

/// Offline fixture construction. Each planted row toggles one projected bit.
/// Flipping a whole RM word gives another word, flipping eight bits gives
/// a distance-eight erasure. Each half independently reaches 2E+S = nsym.
pub fn mixed_boundary(preset: Preset, sk: &pke::SecretKey, clean: &[u8]) -> Vec<u8> {
    let p = preset.params();
    let mut ct = clean.to_vec();
    let mut corrections = 0;
    for half in 0..p.payload_bytes / 16 {
        let errors = 2 + half;
        let erasures = p.rs_n_out - 22 - 2 * errors;
        for symbol in 0..errors + erasures {
            for point in 0..if symbol < errors { 32 } else { 8 } {
                let bit = (half * p.rs_n_out + symbol) * 32 + point;
                let row = sk.v_rows[bit][0] as usize;
                ct[row / 8] ^= 1 << (row % 8);
            }
        }
        corrections += errors + erasures;
        let (out, count, mask) = pke::decrypt_ct(&ct, sk);
        assert_eq!(
            (out, count, mask),
            (pke::decrypt_ct(clean, sk).0, corrections, 255)
        );
    }
    ct
}
