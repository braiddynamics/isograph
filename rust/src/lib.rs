//! Dual Isograph presets: ephemeral `RS(40,22)` and static `RS(48,22)`.

pub mod codec;
pub mod gf2;
pub mod graphs;
pub mod kem;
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
/// Bernoulli noise rate for the ephemeral preset, rounded down from the radius-seven cutoff.
pub const HARDENED_NOISE_RATE: f64 = 0.0017885;

/// Static-preset Bernoulli noise rate. `RS(48,22)` DFR at this rate is strictly below `2^-64`.
pub const STATIC_NOISE_RATE: f64 = 0.0015633;

/// Parameters of one public preset.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct PresetParams {
    pub id: u8,
    pub n: usize,
    pub m: usize,
    pub d: usize,
    pub c: usize,
    pub k: usize,
    pub l: usize,
    pub d1: usize,
    pub rs_n_out: usize,
    pub noise_rate: f64,
    pub pk_bytes: usize,
    pub ct_bytes: usize,
}

/// Ephemeral (`< 2^-40` DFR) and static (`< 2^-64` DFR) parameter sets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Preset {
    Ephemeral = 1,
    Static = 2,
}

impl Preset {
    pub const fn params(self) -> PresetParams {
        match self {
            Self::Ephemeral => PresetParams {
                id: 1,
                n: N,
                m: M,
                d: D,
                c: C,
                k: K,
                l: L,
                d1: D1,
                rs_n_out: RS_N_OUT,
                noise_rate: HARDENED_NOISE_RATE,
                pk_bytes: 577_095,
                ct_bytes: 19_255,
            },
            Self::Static => PresetParams {
                id: 2,
                n: 45_494,
                m: 181_976,
                d: D,
                c: C,
                k: 100,
                l: 1_536,
                d1: D1,
                rs_n_out: 48,
                noise_rate: STATIC_NOISE_RATE,
                pk_bytes: 692_598,
                ct_bytes: 22_747,
            },
        }
    }

    pub const fn from_id(id: u8) -> Option<Self> {
        match id {
            1 => Some(Self::Ephemeral),
            2 => Some(Self::Static),
            _ => None,
        }
    }

    pub const fn from_dims(n: usize, m: usize, l: usize, d1: usize) -> Option<Self> {
        let ephemeral = Self::Ephemeral.params();
        let static_key = Self::Static.params();
        if n == ephemeral.n && m == ephemeral.m && l == ephemeral.l && d1 == ephemeral.d1 {
            Some(Self::Ephemeral)
        } else if n == static_key.n && m == static_key.m && l == static_key.l && d1 == static_key.d1
        {
            Some(Self::Static)
        } else {
            None
        }
    }
}

const _: () = {
    let ephemeral = Preset::Ephemeral.params();
    let static_key = Preset::Static.params();
    assert!(ephemeral.m * ephemeral.d == ephemeral.n * ephemeral.c);
    assert!(static_key.m * static_key.d == static_key.n * static_key.c);
    assert!(ephemeral.l * ephemeral.k < ephemeral.m);
    assert!(static_key.l * static_key.k < static_key.m);
    assert!(ephemeral.k <= 128 && static_key.k <= 128);
    assert!(ephemeral.k.is_multiple_of(2) && static_key.k.is_multiple_of(2));
    assert!(ephemeral.l == ephemeral.rs_n_out * 32);
    assert!(static_key.l == static_key.rs_n_out * 32);
    assert!(ephemeral.id == 1 && static_key.id == 2);
    assert!(ephemeral.ct_bytes == ephemeral.m.div_ceil(8));
    assert!(static_key.ct_bytes == static_key.m.div_ceil(8));
};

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
        let ephemeral = Preset::Ephemeral.params();
        assert_eq!((ephemeral.n, ephemeral.m, ephemeral.l), (N, M, L));
        assert_eq!(ephemeral.noise_rate, HARDENED_NOISE_RATE);
        assert_eq!(Preset::from_id(1), Some(Preset::Ephemeral));
        assert_eq!(Preset::from_id(2), Some(Preset::Static));
        assert_eq!(Preset::from_id(0), None);
        assert_eq!(Preset::from_dims(N, M, L, D1), Some(Preset::Ephemeral));
        assert_eq!(
            Preset::from_dims(45_494, 181_976, 1_536, D1),
            Some(Preset::Static)
        );
        assert_eq!(Preset::from_dims(N, M, L, 5), None);
    }
}
