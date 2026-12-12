#![forbid(unsafe_code)]
//! Isograph: experimental zero-algebra post-quantum KEM/PKE built on sparse planted Bethe covers.
//!
//! Supports three frozen presets:
//! * [`Preset::Ephemeral`] (`RS(44,22)`, 128-bit payload, DFR &lt; 2<sup>-48</sup>)
//! * [`Preset::Static`] (`RS(56,22)`, 128-bit payload, DFR &lt; 2<sup>-128</sup>)
//! * [`Preset::Static256`] (dual `RS(60,22)`, 256-bit payload, DFR &lt; 2<sup>-128</sup>)
//!
//! # Quick Start
//!
//! ```
//! use isograph::{decaps, encaps, keygen_kem, KemSecretKey, Preset, PublicKey};
//!
//! let (pk, kem_sk) = keygen_kem(Preset::Ephemeral).expect("OS RNG");
//! let pk_rt = PublicKey::from_bytes(&pk.to_bytes()).expect("ISOG wire");
//! let sk_rt = KemSecretKey::from_bytes(&kem_sk.to_bytes()).expect("ISGK wire");
//! let (ct, ss_sender) = encaps(&pk_rt, None).expect("encaps");
//! let ss_receiver = decaps(&ct, &sk_rt, None);
//! assert_eq!(ss_sender, ss_receiver);
//! ```

pub mod codec;
pub mod gf2;
pub mod graphs;
pub mod kem;
pub mod pke;
pub mod wire;
pub mod xof;

pub use crate::kem::{
    decaps, encaps, keygen_kem, KemError, KemPublicKey, KemSecretKey, SHARED_SECRET_BYTES,
};
pub use crate::pke::{compile_sender_cache, PublicKey, SecretKey, SenderCache};
pub use crate::wire::WireError;

/// Public columns.
pub const N: usize = 46_382;
/// Public rows.
pub const M: usize = 185_528;
/// Nonzeros per public row.
pub const D: usize = 3;
/// Balanced column degree (`M / N * D`).
pub const C: usize = 12;
/// Rows in each planted cubic host.
pub const K: usize = 112;
/// Number of disjoint secret checks.
pub const L: usize = 1_408;
/// Maximum nonzeros per row of the variable-parity sparse injection matrix `R1` for `Preset::Ephemeral` (row weight in `{29, 30}`).
pub const D1: usize = 30;
/// Preset-scaled `d1` values (`Ephemeral`: 30, `Static`: 38, `Static256`: 46).
pub const EPHEMERAL_D1: usize = 30;
pub const STATIC_D1: usize = 38;
pub const STATIC256_D1: usize = 46;
/// Maximum `d1` across all presets (`Static256` uses `d1 = 46`).
pub const MAX_D1: usize = STATIC256_D1;
/// Plaintext length in bytes for 128-bit presets (`Ephemeral` and `Static`).
pub const PAYLOAD_BYTES: usize = 16;
/// Maximum plaintext length in bytes across all presets (`Static256` uses 32 bytes).
pub const MAX_PAYLOAD_BYTES: usize = 32;
/// Outer Reed–Solomon length over `GF(64)`.
pub const RS_N_OUT: usize = 44;
/// Inner `RM(1,5)` words farther than this many bits from a codeword are erased.
pub const RM_ERASURE_RADIUS: usize = 7;
/// Exact fixed-weight ciphertext noise for the ephemeral preset (`DFR_fixed < 2^-48`).
pub const HARDENED_NOISE_WEIGHT: usize = 302;

/// Exact fixed-weight ciphertext noise for the static preset (`DFR_fixed < 2^-128`).
pub const STATIC_NOISE_WEIGHT: usize = 338;

/// Exact fixed-weight ciphertext noise for the static256 preset (`DFR_fixed < 2^-128`).
pub const STATIC256_NOISE_WEIGHT: usize = 682;

/// Parameters of one public preset.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PresetParams {
    pub id: u8,
    pub name: &'static str,
    pub n: usize,
    pub m: usize,
    pub d: usize,
    pub c: usize,
    pub k: usize,
    pub l: usize,
    pub d1: usize,
    pub rs_n_out: usize,
    pub payload_bytes: usize,
    pub noise_weight: usize,
    pub pk_bytes: usize,
    pub ct_bytes: usize,
}

/// Ephemeral (`< 2^-48` DFR), static (`< 2^-128` DFR), and static256 (`< 2^-128` DFR) parameter sets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum Preset {
    Ephemeral = 1,
    Static = 2,
    Static256 = 3,
    #[cfg(test)]
    Fixture = 254,
}

impl Preset {
    pub const fn params(self) -> PresetParams {
        match self {
            #[cfg(test)]
            Self::Fixture => PresetParams {
                id: 254,
                name: "fixture",
                n: 3,
                m: 2944,
                c: 2944,
                d1: 2,
                k: 2,
                noise_weight: 1,
                ct_bytes: 368,
                pk_bytes: 48 + 32 * L + 368 + 1,
                ..Self::Ephemeral.params()
            },
            Self::Ephemeral => PresetParams {
                id: 1,
                name: "ephemeral",
                n: N,
                m: M,
                d: D,
                c: C,
                k: K,
                l: L,
                d1: EPHEMERAL_D1,
                rs_n_out: RS_N_OUT,
                payload_bytes: PAYLOAD_BYTES,
                noise_weight: HARDENED_NOISE_WEIGHT,
                pk_bytes: 702_236,
                ct_bytes: 23_191,
            },
            Self::Static => PresetParams {
                id: 2,
                name: "static",
                n: 59_032,
                m: 236_128,
                d: D,
                c: C,
                k: 112,
                l: 1_792,
                d1: STATIC_D1,
                rs_n_out: 56,
                payload_bytes: PAYLOAD_BYTES,
                noise_weight: STATIC_NOISE_WEIGHT,
                pk_bytes: 915_770,
                ct_bytes: 29_516,
            },
            Self::Static256 => PresetParams {
                id: 3,
                name: "static256",
                n: 221_366,
                m: 885_464,
                d: D,
                c: C,
                k: 196,
                l: 3_840,
                d1: STATIC256_D1,
                rs_n_out: 60,
                payload_bytes: MAX_PAYLOAD_BYTES,
                noise_weight: STATIC256_NOISE_WEIGHT,
                pk_bytes: 3_887_449,
                ct_bytes: 110_683,
            },
        }
    }

    pub const fn from_id(id: u8) -> Option<Self> {
        match id {
            1 => Some(Self::Ephemeral),
            2 => Some(Self::Static),
            #[cfg(test)]
            254 => Some(Self::Fixture),
            3 => Some(Self::Static256),
            _ => None,
        }
    }

    pub const fn from_nml(n: usize, m: usize, l: usize) -> Option<Self> {
        #[cfg(test)]
        if n == 3 && m == 2944 && l == L {
            return Some(Self::Fixture);
        }
        let ephemeral = Self::Ephemeral.params();
        let static_key = Self::Static.params();
        let static256 = Self::Static256.params();
        if n == ephemeral.n && m == ephemeral.m && l == ephemeral.l {
            Some(Self::Ephemeral)
        } else if n == static_key.n && m == static_key.m && l == static_key.l {
            Some(Self::Static)
        } else if n == static256.n && m == static256.m && l == static256.l {
            Some(Self::Static256)
        } else {
            None
        }
    }

    pub const fn from_dims(n: usize, m: usize, l: usize, d1: usize) -> Option<Self> {
        #[cfg(test)]
        if d1 == 2 && n == 3 && m == 2944 && l == L {
            return Some(Self::Fixture);
        }
        let ephemeral = Self::Ephemeral.params();
        let static_key = Self::Static.params();
        let static256 = Self::Static256.params();
        if n == ephemeral.n && m == ephemeral.m && l == ephemeral.l && d1 == ephemeral.d1 {
            Some(Self::Ephemeral)
        } else if n == static_key.n && m == static_key.m && l == static_key.l && d1 == static_key.d1
        {
            Some(Self::Static)
        } else if n == static256.n && m == static256.m && l == static256.l && d1 == static256.d1 {
            Some(Self::Static256)
        } else {
            None
        }
    }
}

/// Error returned when parsing a [`Preset`] from a string fails.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsePresetError(pub String);

impl std::fmt::Display for ParsePresetError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "unknown preset {:?} (expected ephemeral, static, or static256)",
            self.0
        )
    }
}

impl std::error::Error for ParsePresetError {}

impl std::fmt::Display for Preset {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.params().name)
    }
}

impl std::str::FromStr for Preset {
    type Err = ParsePresetError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.to_ascii_lowercase().as_str() {
            "ephemeral" => Ok(Self::Ephemeral),
            "static" => Ok(Self::Static),
            "static256" => Ok(Self::Static256),
            _ => Err(ParsePresetError(s.to_owned())),
        }
    }
}

const _: () = {
    let ephemeral = Preset::Ephemeral.params();
    let static_key = Preset::Static.params();
    let static256 = Preset::Static256.params();
    assert!(ephemeral.m * ephemeral.d == ephemeral.n * ephemeral.c);
    assert!(static_key.m * static_key.d == static_key.n * static_key.c);
    assert!(static256.m * static256.d == static256.n * static256.c);
    assert!(ephemeral.l * ephemeral.k < ephemeral.m);
    assert!(static_key.l * static_key.k < static_key.m);
    assert!(static256.l * static256.k < static256.m);
    assert!(ephemeral.k <= 128 && static_key.k <= 128 && static256.k <= 255);
    assert!(
        ephemeral.k.is_multiple_of(2)
            && static_key.k.is_multiple_of(2)
            && static256.k.is_multiple_of(2)
    );
    assert!(ephemeral.l == ephemeral.rs_n_out * 32);
    assert!(static_key.l == static_key.rs_n_out * 32);
    assert!(static256.l == 2 * static256.rs_n_out * 32);
    assert!(ephemeral.id == 1 && static_key.id == 2 && static256.id == 3);
    assert!(ephemeral.ct_bytes == ephemeral.m.div_ceil(8));
    assert!(static_key.ct_bytes == static_key.m.div_ceil(8));
    assert!(static256.ct_bytes == static256.m.div_ceil(8));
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
            assert!(MAX_PAYLOAD_BYTES == 32);
            assert!(RS_N_OUT == 44);
            assert!(RM_ERASURE_RADIUS == 7);
            assert!(D1 == 30);
            assert!(EPHEMERAL_D1 == 30);
            assert!(STATIC_D1 == 38);
            assert!(STATIC256_D1 == 46);
            assert!(MAX_D1 == 46);
        }
        let ephemeral = Preset::Ephemeral.params();
        assert_eq!((ephemeral.n, ephemeral.m, ephemeral.l), (N, M, L));
        assert_eq!(ephemeral.noise_weight, HARDENED_NOISE_WEIGHT);
        assert_eq!(Preset::from_id(1), Some(Preset::Ephemeral));
        assert_eq!(Preset::from_id(2), Some(Preset::Static));
        assert_eq!(Preset::from_id(3), Some(Preset::Static256));
        assert_eq!(Preset::from_id(0), None);
        assert_eq!(
            Preset::from_dims(N, M, L, EPHEMERAL_D1),
            Some(Preset::Ephemeral)
        );
        assert_eq!(
            Preset::from_dims(59_032, 236_128, 1_792, STATIC_D1),
            Some(Preset::Static)
        );
        assert_eq!(
            Preset::from_dims(221_366, 885_464, 3_840, STATIC256_D1),
            Some(Preset::Static256)
        );
        assert_eq!(Preset::from_dims(N, M, L, 16), None);
        assert_eq!(Preset::from_dims(N, M, L, STATIC_D1), None);
        assert_eq!(Preset::from_dims(N, M, L, 6), None);
    }
}
