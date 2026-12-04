//! Hardened Isograph preset.

pub mod codec;
pub mod gf2;
pub mod graphs;
pub mod pke;
pub mod wire;
pub mod xof;

/// Public columns.
pub const N: usize = 38_510;
/// Public rows.
pub const M: usize = 154_040;
/// Nonzeros per public row.
pub const D: usize = 3;
/// Balanced column degree (`M / N * D`).
pub const C: usize = 12;
/// Rows in each planted cubic host.
pub const K: usize = 88;
/// Number of disjoint secret checks.
pub const L: usize = 1_280;
/// Nonzeros per row of the sparse injection matrix `R1`.
pub const D1: usize = 6;
/// Plaintext length in bytes.
pub const PAYLOAD_BYTES: usize = 16;
/// Outer Reed–Solomon length over `GF(64)`.
pub const RS_N_OUT: usize = 40;
/// Inner `RM(1,5)` words farther than this many bits from a codeword are erased.
pub const RM_ERASURE_RADIUS: usize = 7;
/// Bernoulli noise rate for the hardened preset, rounded down from the radius-seven cutoff.
pub const HARDENED_NOISE_RATE: f64 = 0.0017885;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hardened_preset_invariants() {
        const {
            assert!(M * D == N * C);
            assert!(L * K < M);
            assert!(K.is_multiple_of(2));
            assert!(PAYLOAD_BYTES == 16);
            assert!(RS_N_OUT == 40);
            assert!(RM_ERASURE_RADIUS == 7);
            assert!(D1 == 6);
        }
    }
}
