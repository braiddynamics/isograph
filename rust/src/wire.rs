//! Fixed-length Elias–Fano public-key bytes and `ISGS` / `ISGK` secret-key bytes.

use crate::xof::shake256_32;
use crate::{Preset, EPHEMERAL_D1, MAX_PAYLOAD_BYTES, PAYLOAD_BYTES, STATIC256_D1, STATIC_D1};

/// Maximum supported column count `n` to guarantee overflow-free `u64` combinadic math (`n^3 < 2^64`).
pub const MAX_COLUMNS: usize = 2_000_000;

/// Why a public-key or bit-string decode failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WireError {
    BadMagic,
    BadVersion,
    BadHeader,
    BadLength,
    BadPadding,
    BadPopcount,
    RankOutOfRange,
    BadHash,
}

impl std::fmt::Display for WireError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let msg = match self {
            Self::BadMagic => "invalid wire magic header",
            Self::BadVersion => "unsupported or mismatched wire format version",
            Self::BadHeader => "invalid or inconsistent wire header parameters",
            Self::BadLength => "unexpected wire byte length",
            Self::BadPadding => "non-zero trailing padding bits",
            Self::BadPopcount => "invalid Elias-Fano upper-bit population count",
            Self::RankOutOfRange => "decoded index or combinadic rank out of range",
            Self::BadHash => "public-key SHAKE-256 hash mismatch",
        };
        f.write_str(msg)
    }
}

impl std::error::Error for WireError {}

/// Fields recovered from a public-key byte string.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedPublicKey {
    pub n: usize,
    pub m: usize,
    pub l: usize,
    pub d1: usize,
    pub payload_bytes: usize,
    pub r_seed: [u8; 32],
    pub p_tilde: Vec<u128>,
    pub h_cols: Vec<[u32; 3]>,
}

/// `C(x, 3)`, or `0` when `x < 3`.
pub fn binom3(x: u64) -> u64 {
    if x < 3 {
        0
    } else {
        x * (x - 1) * (x - 2) / 6
    }
}

/// `C(x, 2)`, or `0` when `x < 2`.
pub fn binom2(x: u64) -> u64 {
    if x < 2 {
        0
    } else {
        x * (x - 1) / 2
    }
}

/// Lexicographic combinadic rank of a strict triple in `0..C(n, 3)`.
pub fn lex_rank(n: usize, row: [u32; 3]) -> u64 {
    assert!(n <= MAX_COLUMNS, "n exceeds MAX_COLUMNS");
    let n = n as u64;
    let c0 = u64::from(row[0]);
    let c1 = u64::from(row[1]);
    let c2 = u64::from(row[2]);
    assert!(
        c0 < c1 && c1 < c2 && c2 < n,
        "triple is not strictly inside 0..n"
    );
    let dual = binom3(n - 1 - c0) + binom2(n - 1 - c1) + (n - 1 - c2);
    binom3(n) - 1 - dual
}

/// Inverse of [`lex_rank`].
pub fn lex_unrank(n: usize, rank: u64) -> [u32; 3] {
    assert!(n <= MAX_COLUMNS, "n exceeds MAX_COLUMNS");
    let n = n as u64;
    let universe = binom3(n);
    assert!(rank < universe, "rank is outside 0..C(n, 3)");
    let dual = universe - 1 - rank;
    let a = largest_at_most(2, n - 1, dual, true);
    let c0 = n - 1 - a;
    let rem1 = dual - binom3(a);
    let b = largest_at_most(1, a - 1, rem1, false);
    let c1 = n - 1 - b;
    let rem2 = rem1 - binom2(b);
    let c2 = n - 1 - rem2;
    [c0 as u32, c1 as u32, c2 as u32]
}

// Select the binomial degree as data so the search can be extracted without a function pointer.
fn search_binomial(x: u64, cubic: bool) -> u64 {
    if cubic {
        binom3(x)
    } else {
        binom2(x)
    }
}

fn largest_at_most(mut lo: u64, mut hi: u64, target: u64, cubic: bool) -> u64 {
    debug_assert!(lo <= hi && search_binomial(lo, cubic) <= target);
    while lo < hi {
        let mid = lo + (hi - lo).div_ceil(2);
        if search_binomial(mid, cubic) <= target {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}

struct EfLayout {
    universe: u64,
    low_bits: usize,
    low_bytes: usize,
    upper_bits: usize,
    upper_bytes: usize,
}

fn ef_layout(n: usize, m: usize) -> Result<EfLayout, WireError> {
    if !(3..=MAX_COLUMNS).contains(&n) || m == 0 || m > 4 * MAX_COLUMNS {
        return Err(WireError::BadHeader);
    }
    let universe = binom3(n as u64);
    let low_bits = if universe <= m as u64 {
        0
    } else {
        (universe / m as u64).ilog2() as usize
    };
    let low_bytes = m
        .checked_mul(low_bits)
        .ok_or(WireError::BadHeader)?
        .div_ceil(8);
    let hi_max = usize::try_from((universe - 1) >> low_bits).map_err(|_| WireError::BadHeader)?;
    let upper_bits = hi_max
        .checked_add(m)
        .and_then(|v| v.checked_add(1))
        .ok_or(WireError::BadHeader)?;
    let upper_bytes = upper_bits.div_ceil(8);
    Ok(EfLayout {
        universe,
        low_bits,
        low_bytes,
        upper_bits,
        upper_bytes,
    })
}

/// Byte length of [`encode_ef_graph`] for `m` rows on `n` columns.
pub fn ef_graph_len(n: usize, m: usize) -> usize {
    let layout = ef_layout(n, m).expect("Elias–Fano size");
    layout.low_bytes + layout.upper_bytes
}

/// Pack sorted combinadic ranks into a fixed Elias–Fano byte string.
pub fn encode_ef_graph(n: usize, h_cols: &[[u32; 3]]) -> Vec<u8> {
    let layout = ef_layout(n, h_cols.len()).expect("Elias–Fano size");
    let mut ranks = Vec::with_capacity(h_cols.len());
    let mut previous = 0u64;
    for (index, &row) in h_cols.iter().enumerate() {
        let rank = lex_rank(n, row);
        assert!(
            index == 0 || rank >= previous,
            "rows must be lexicographically sorted"
        );
        previous = rank;
        ranks.push(rank);
    }
    let mut bytes = vec![0u8; layout.low_bytes + layout.upper_bytes];
    for (index, &rank) in ranks.iter().enumerate() {
        or_bit_window(
            &mut bytes[..layout.low_bytes],
            index * layout.low_bits,
            rank,
            layout.low_bits,
        );
    }
    for (index, &rank) in ranks.iter().enumerate() {
        let pos = layout.low_bytes * 8 + ((rank >> layout.low_bits) as usize) + index;
        debug_assert!(pos < layout.low_bytes * 8 + layout.upper_bits);
        set_bit(&mut bytes, pos);
    }
    bytes
}

/// Invert [`encode_ef_graph`].
pub fn decode_ef_graph(n: usize, m: usize, bytes: &[u8]) -> Result<Vec<[u32; 3]>, WireError> {
    let layout = ef_layout(n, m)?;
    if bytes.len() != layout.low_bytes + layout.upper_bytes {
        return Err(WireError::BadLength);
    }
    let (low, upper) = bytes.split_at(layout.low_bytes);
    if !padding_clear(low, m * layout.low_bits) || !padding_clear(upper, layout.upper_bits) {
        return Err(WireError::BadPadding);
    }
    let ones = upper
        .iter()
        .map(|byte| byte.count_ones() as usize)
        .sum::<usize>();
    if ones != m {
        return Err(WireError::BadPopcount);
    }
    let mut rows = Vec::with_capacity(m);
    let mut emitted = 0usize;
    let mut bit_base = 0usize;
    for chunk in upper.chunks(8) {
        let mut tmp = [0u8; 8];
        tmp[..chunk.len()].copy_from_slice(chunk);
        let mut word = u64::from_le_bytes(tmp);
        if bit_base >= layout.upper_bits {
            break;
        }
        if bit_base + 64 > layout.upper_bits {
            let keep = layout.upper_bits - bit_base;
            word &= (1u64 << keep) - 1;
        }
        while word != 0 {
            let pos = bit_base + word.trailing_zeros() as usize;
            let hi = (pos - emitted) as u64;
            let low_bits = read_bit_window(low, emitted * layout.low_bits, layout.low_bits);
            let rank = (hi << layout.low_bits) | low_bits;
            if rank >= layout.universe {
                return Err(WireError::RankOutOfRange);
            }
            let row = lex_unrank(n, rank);
            if rows.last().is_some_and(|previous| *previous > row) {
                return Err(WireError::BadHeader);
            }
            rows.push(row);
            emitted += 1;
            word &= word - 1;
        }
        bit_base += 64;
    }
    debug_assert_eq!(emitted, m);
    Ok(rows)
}

pub(crate) fn supported_weight(n: usize, m: usize, l: usize, d1: usize) -> bool {
    if let Some(preset) = Preset::from_nml(n, m, l) {
        return preset.params().d1 == d1;
    }
    matches!(d1, EPHEMERAL_D1 | STATIC_D1 | STATIC256_D1)
}

/// `ISOG` v1 (16-byte payload) or v2 (32-byte payload) public-key bytes:
/// header, `r_seed`, `P_tilde`, Elias–Fano graph.
#[allow(clippy::too_many_arguments)]
pub fn serialize_public_key(
    n: usize,
    m: usize,
    l: usize,
    d1: usize,
    payload_bytes: usize,
    r_seed: &[u8; 32],
    p_tilde: &[u128],
    h_cols: &[[u32; 3]],
) -> Vec<u8> {
    let version = match payload_bytes {
        PAYLOAD_BYTES => 1u8,
        MAX_PAYLOAD_BYTES => 2u8,
        _ => panic!("unsupported payload width: {payload_bytes}"),
    };
    let words_per_row = payload_bytes / 16;
    assert!(n <= MAX_COLUMNS && m <= 4 * MAX_COLUMNS && l <= 32768 && 2 * l >= d1);
    if version == 1 {
        assert!(n <= 65_535, "ISOG v1 requires n <= 65535");
    }
    assert!(supported_weight(n, m, l, d1), "unsupported d1: {d1}");
    if let Some(preset) = Preset::from_nml(n, m, l) {
        assert_eq!(d1, preset.params().d1, "preset d1 mismatch");
    }
    assert_eq!(p_tilde.len(), 2 * l * words_per_row);
    assert_eq!(h_cols.len(), m);
    let mut out = Vec::with_capacity(16 + 32 + p_tilde.len() * 16 + ef_graph_len(n, m));
    out.extend_from_slice(b"ISOG");
    out.push(version);
    out.push(d1 as u8);
    out.extend_from_slice(&(l as u16).to_le_bytes());
    out.extend_from_slice(&(n as u32).to_le_bytes());
    out.extend_from_slice(&(m as u32).to_le_bytes());
    out.extend_from_slice(r_seed);
    for &word in p_tilde {
        out.extend_from_slice(&word.to_le_bytes());
    }
    out.extend_from_slice(&encode_ef_graph(n, h_cols));
    out
}

/// Inverse of [`serialize_public_key`].
pub fn deserialize_public_key(bytes: &[u8]) -> Result<DecodedPublicKey, WireError> {
    if bytes.len() < 16 {
        return Err(WireError::BadLength);
    }
    if &bytes[0..4] != b"ISOG" {
        return Err(WireError::BadMagic);
    }
    let version = bytes[4];
    let payload_bytes = match version {
        1 => PAYLOAD_BYTES,
        2 => MAX_PAYLOAD_BYTES,
        _ => return Err(WireError::BadVersion),
    };
    let d1 = usize::from(bytes[5]);
    let l = u16::from_le_bytes(bytes[6..8].try_into().unwrap()) as usize;
    let n = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
    let m = u32::from_le_bytes(bytes[12..16].try_into().unwrap()) as usize;
    if !supported_weight(n, m, l, d1)
        || !(d1..=65536).contains(&(2 * l))
        || ef_layout(n, m).is_err()
    {
        return Err(WireError::BadHeader);
    }
    if version == 1 && n > 65_535 {
        return Err(WireError::BadHeader);
    }
    if let Some(preset) = Preset::from_nml(n, m, l) {
        let params = preset.params();
        if d1 != params.d1 {
            return Err(WireError::BadHeader);
        }
        if params.payload_bytes != payload_bytes {
            return Err(WireError::BadVersion);
        }
    }
    let layout = ef_layout(n, m)?;
    if bytes.len() < 48 {
        return Err(WireError::BadLength);
    }
    let p_bytes = l
        .checked_mul(2)
        .and_then(|v| v.checked_mul(payload_bytes))
        .ok_or(WireError::BadHeader)?;
    let total = 48usize
        .checked_add(p_bytes)
        .and_then(|v| v.checked_add(layout.low_bytes))
        .and_then(|v| v.checked_add(layout.upper_bytes))
        .ok_or(WireError::BadHeader)?;
    if bytes.len() != total {
        return Err(WireError::BadLength);
    }
    let mut r_seed = [0u8; 32];
    r_seed.copy_from_slice(&bytes[16..48]);
    let (chunks, rest) = bytes[48..48 + p_bytes].as_chunks::<16>();
    assert!(rest.is_empty());
    let p_tilde = chunks
        .iter()
        .map(|chunk| u128::from_le_bytes(*chunk))
        .collect();
    let h_cols = decode_ef_graph(n, m, &bytes[48 + p_bytes..])?;
    Ok(DecodedPublicKey {
        n,
        m,
        l,
        d1,
        payload_bytes,
        r_seed,
        p_tilde,
        h_cols,
    })
}

/// Pack `0/1` bits LSB-first.
pub fn pack_bits(bits: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8; bits.len().div_ceil(8)];
    for (index, &bit) in bits.iter().enumerate() {
        out[index / 8] |= (bit & 1) << (index % 8);
    }
    out
}

/// Secret-check rows recovered from an `ISGS` v1 byte string.
#[derive(Clone, PartialEq, Eq)]
pub struct DecodedSecretKey {
    pub n: usize,
    pub m: usize,
    pub k: usize,
    pub l: usize,
    pub v_rows: Vec<Vec<u32>>,
}

/// KEM secret recovered from an `ISGK` v1 byte string.
#[derive(Clone, PartialEq, Eq)]
pub struct DecodedKemSecretKey {
    pub preset: Preset,
    pub z: [u8; 32],
    pub pk_hash: [u8; 32],
    pub pk: DecodedPublicKey,
    pub sk: DecodedSecretKey,
}

/// `ISGS` v1 secret key: header plus `l * k` little-endian row indices.
pub fn serialize_secret_key(
    n: usize,
    m: usize,
    k: usize,
    l: usize,
    v_rows: &[Vec<u32>],
) -> Vec<u8> {
    assert!((1..=255).contains(&k) && (1..=16320).contains(&l) && k * l < m);
    assert!((3..=MAX_COLUMNS).contains(&n) && m <= 4 * MAX_COLUMNS);
    assert_eq!(v_rows.len(), l);
    let mut out = Vec::with_capacity(16 + l * k * 4);
    out.extend_from_slice(b"ISGS");
    out.push(1);
    out.push(k as u8);
    out.extend_from_slice(&(l as u16).to_le_bytes());
    out.extend_from_slice(&(n as u32).to_le_bytes());
    out.extend_from_slice(&(m as u32).to_le_bytes());
    for block in v_rows {
        assert_eq!(block.len(), k);
        for &row in block {
            out.extend_from_slice(&row.to_le_bytes());
        }
    }
    out
}

/// Inverse of [`serialize_secret_key`]. Row indices must be in range and pairwise distinct.
pub fn deserialize_secret_key(bytes: &[u8]) -> Result<DecodedSecretKey, WireError> {
    if bytes.len() < 16 {
        return Err(WireError::BadLength);
    }
    if &bytes[..4] != b"ISGS" {
        return Err(WireError::BadMagic);
    }
    if bytes[4] != 1 {
        return Err(WireError::BadVersion);
    }
    let k = usize::from(bytes[5]);
    let l = usize::from(u16::from_le_bytes(bytes[6..8].try_into().unwrap()));
    let n = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
    let m = u32::from_le_bytes(bytes[12..16].try_into().unwrap()) as usize;
    if k == 0
        || !(1..=16320).contains(&l)
        || Preset::from_nml(n, m, l).is_some_and(|p| p.params().k != k)
        || n < 3
        || n > MAX_COLUMNS
        || m > 4 * MAX_COLUMNS
    {
        return Err(WireError::BadHeader);
    }
    let points = l.checked_mul(k).ok_or(WireError::BadHeader)?;
    if points >= m {
        return Err(WireError::BadHeader);
    }
    if !(bytes.len() - 16).is_multiple_of(4) {
        return Err(WireError::BadLength);
    }
    let max_points = (bytes.len() - 16) / 4;
    if points != max_points {
        return Err(WireError::BadLength);
    }
    if l > max_points || k > max_points {
        return Err(WireError::BadHeader);
    }
    let mut flat = zeroize::Zeroizing::new(Vec::with_capacity(max_points));
    for &chunk in bytes[16..].as_chunks::<4>().0 {
        let row = u32::from_le_bytes(chunk);
        if (row as usize) >= m {
            return Err(WireError::RankOutOfRange);
        }
        flat.push(row);
    }
    if bytes.len() <= 16 + 64 {
        for i in 0..flat.len() {
            for j in (i + 1)..flat.len() {
                if flat[i] == flat[j] {
                    return Err(WireError::BadHeader);
                }
            }
        }
    } else {
        #[cfg(not(kani))]
        {
            let mut sorted = flat.clone();
            sorted.sort_unstable();
            if sorted.windows(2).any(|pair| pair[0] == pair[1]) {
                return Err(WireError::BadHeader);
            }
        }
    }
    let v_rows = flat.chunks_exact(k).map(<[u32]>::to_vec).collect();
    Ok(DecodedSecretKey { n, m, k, l, v_rows })
}

/// `ISGK` v1 KEM secret: preset id, rejection seed, public-key hash, `ISOG` key, `ISGS` key.
pub fn serialize_kem_secret_key(
    preset_id: u8,
    z: &[u8; 32],
    pk_hash: &[u8; 32],
    pk_bytes: &[u8],
    sk_bytes: &[u8],
) -> Vec<u8> {
    assert!(pk_bytes.len() <= u32::MAX as usize);
    let mut out = Vec::with_capacity(76 + pk_bytes.len() + sk_bytes.len());
    out.extend_from_slice(b"ISGK");
    out.push(1);
    out.push(preset_id);
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(z);
    out.extend_from_slice(pk_hash);
    out.extend_from_slice(&(pk_bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(pk_bytes);
    out.extend_from_slice(sk_bytes);
    out
}

/// Inverse of [`serialize_kem_secret_key`].
pub fn deserialize_kem_secret_key(bytes: &[u8]) -> Result<DecodedKemSecretKey, WireError> {
    if bytes.len() < 76 {
        return Err(WireError::BadLength);
    }
    if &bytes[..4] != b"ISGK" {
        return Err(WireError::BadMagic);
    }
    if bytes[4] != 1 {
        return Err(WireError::BadVersion);
    }
    let preset = Preset::from_id(bytes[5]).ok_or(WireError::BadHeader)?;
    let reserved = u16::from_le_bytes(bytes[6..8].try_into().unwrap());
    if reserved != 0 {
        return Err(WireError::BadHeader);
    }
    let mut z = zeroize::Zeroizing::new([0u8; 32]);
    z.copy_from_slice(&bytes[8..40]);
    let mut pk_hash = [0u8; 32];
    pk_hash.copy_from_slice(&bytes[40..72]);
    let pk_len = u32::from_le_bytes(bytes[72..76].try_into().unwrap()) as usize;
    let rest = &bytes[76..];
    if rest.len() < 48 || rest.len() < pk_len || pk_len < 48 {
        return Err(WireError::BadLength);
    }
    let pk_bytes = &rest[..pk_len];
    let sk_bytes = &rest[pk_len..];
    if shake256_32(pk_bytes) != pk_hash {
        return Err(WireError::BadHash);
    }
    let pk = deserialize_public_key(pk_bytes)?;
    let sk = deserialize_secret_key(sk_bytes)?;
    let params = preset.params();
    if pk.n != params.n
        || pk.m != params.m
        || pk.l != params.l
        || pk.d1 != params.d1
        || pk.payload_bytes != params.payload_bytes
    {
        return Err(WireError::BadHeader);
    }
    if sk.n != params.n || sk.m != params.m || sk.k != params.k || sk.l != params.l {
        return Err(WireError::BadHeader);
    }
    Ok(DecodedKemSecretKey {
        preset,
        z: *z,
        pk_hash,
        pk,
        sk,
    })
}

/// Inverse of [`pack_bits`]. Trailing high bits in the last byte must be zero.
pub fn unpack_bits(bytes: &[u8], nbits: usize) -> Result<Vec<u8>, WireError> {
    if bytes.len() != nbits.div_ceil(8) {
        return Err(WireError::BadLength);
    }
    if !padding_clear(bytes, nbits) {
        return Err(WireError::BadPadding);
    }
    let mut out = Vec::with_capacity(nbits);
    for (index, &byte) in bytes.iter().enumerate() {
        let base = index * 8;
        for bit in 0..8 {
            if base + bit < nbits {
                out.push((byte >> bit) & 1);
            }
        }
    }
    Ok(out)
}

fn or_bit_window(bytes: &mut [u8], mut cursor: usize, mut value: u64, mut width: usize) {
    while width > 0 && cursor / 8 < bytes.len() {
        let byte = cursor / 8;
        let shift = cursor % 8;
        let room = (64 - shift).min((bytes.len() - byte) * 8 - shift);
        let take = width.min(room);
        if take == 0 {
            break;
        }
        let copy_len = (bytes.len() - byte).min(8);
        let mut tmp = [0u8; 8];
        tmp[..copy_len].copy_from_slice(&bytes[byte..byte + copy_len]);
        let mut word = u64::from_le_bytes(tmp);
        let mask = (1u64 << take) - 1;
        word |= (value & mask) << shift;
        let encoded = word.to_le_bytes();
        bytes[byte..byte + copy_len].copy_from_slice(&encoded[..copy_len]);
        value >>= take;
        width -= take;
        cursor += take;
    }
}

fn read_bit_window(bytes: &[u8], mut cursor: usize, mut width: usize) -> u64 {
    let mut value = 0u64;
    let mut placed = 0usize;
    while width > 0 && cursor / 8 < bytes.len() {
        let byte = cursor / 8;
        let shift = cursor % 8;
        let room = (64 - shift).min((bytes.len() - byte) * 8 - shift);
        let take = width.min(room);
        if take == 0 {
            break;
        }
        let copy_len = (bytes.len() - byte).min(8);
        let mut tmp = [0u8; 8];
        tmp[..copy_len].copy_from_slice(&bytes[byte..byte + copy_len]);
        let word = u64::from_le_bytes(tmp);
        let mask = (1u64 << take) - 1;
        value |= ((word >> shift) & mask) << placed;
        placed += take;
        width -= take;
        cursor += take;
    }
    value
}

fn set_bit(bytes: &mut [u8], index: usize) {
    bytes[index / 8] |= 1u8 << (index % 8);
}

fn padding_clear(bytes: &[u8], used_bits: usize) -> bool {
    if bytes.len() != used_bits.div_ceil(8) {
        return false;
    }
    let rem = used_bits % 8;
    if rem == 0 {
        return true;
    }
    let mask = !((1u8 << rem) - 1);
    bytes[bytes.len() - 1] & mask == 0
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{D1, L, M, N};

    const LOCKED_ISOG_V1_HEX: &str = "49534f47011e01000c00000007000000000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1fffeeddccbbaa9988776655443322110000112233445566778899aabbccddeeff40d4620b192209";

    fn exhaustive_order(n: usize) {
        let mut rank = 0u64;
        let mut previous = [0u32; 3];
        for c0 in 0..n {
            for c1 in (c0 + 1)..n {
                for c2 in (c1 + 1)..n {
                    let row = [c0 as u32, c1 as u32, c2 as u32];
                    if rank > 0 {
                        assert!(previous < row);
                    }
                    assert_eq!(lex_rank(n, row), rank);
                    assert_eq!(lex_unrank(n, rank), row);
                    previous = row;
                    rank += 1;
                }
            }
        }
        assert_eq!(rank, binom3(n as u64));
    }

    #[test]
    fn lex_rank_is_consecutive_on_small_universes() {
        assert_eq!(binom3(38_510), 9_517_775_844_620);
        for n in [8usize, 12, 20] {
            exhaustive_order(n);
        }
    }

    fn monotone_ranks(n: usize, m: usize) -> Vec<[u32; 3]> {
        let universe = binom3(n as u64);
        let mut ranks = Vec::with_capacity(m);
        for i in 0..m {
            let rank = if m == 1 {
                0
            } else {
                (i as u128 * (universe as u128 - 1) / (m as u128 - 1)) as u64
            };
            ranks.push(rank);
        }
        ranks[0] = 0;
        ranks[m - 1] = universe - 1;
        if m > 3 {
            ranks[2] = ranks[1];
        }
        ranks.into_iter().map(|rank| lex_unrank(n, rank)).collect()
    }

    #[test]
    fn elias_fano_round_trips_duplicates_and_endpoints() {
        for &(n, m) in &[(12usize, 7), (30, 40)] {
            let rows = monotone_ranks(n, m);
            assert_eq!(rows[0], [0, 1, 2]);
            assert_eq!(
                rows[m - 1],
                [(n - 3) as u32, (n - 2) as u32, (n - 1) as u32]
            );
            assert_eq!(rows[1], rows[2]);
            let bytes = encode_ef_graph(n, &rows);
            assert_eq!(decode_ef_graph(n, m, &bytes).unwrap(), rows);
        }
    }

    #[test]
    fn hardened_public_key_wire_is_fixed_length() {
        let rows = monotone_ranks(N, M);
        let p_tilde: Vec<u128> = (0..2 * L)
            .map(|index| (index as u128) << 64 | index as u128)
            .collect();
        let seed = [0xA5u8; 32];
        let bytes = serialize_public_key(N, M, L, D1, PAYLOAD_BYTES, &seed, &p_tilde, &rows);
        assert_eq!(bytes.len(), 702_236);
        assert_eq!(ef_graph_len(N, M), 657_132);
        let layout = ef_layout(N, M).unwrap();
        assert_eq!(layout.low_bits, 26);
        assert_eq!(layout.low_bytes, 602_966);
        assert_eq!(layout.upper_bytes, 54_166);
        // Ephemeral dims with Static d1 must be rejected with BadHeader
        let mut bad_preset_d1 = bytes.clone();
        bad_preset_d1[5] = STATIC_D1 as u8;
        assert_eq!(
            deserialize_public_key(&bad_preset_d1),
            Err(WireError::BadHeader)
        );

        let decoded = deserialize_public_key(&bytes).unwrap();
        assert_eq!(decoded.n, N);
        assert_eq!(decoded.m, M);
        assert_eq!(decoded.l, L);
        assert_eq!(decoded.d1, D1);
        assert_eq!(decoded.payload_bytes, PAYLOAD_BYTES);
        assert_eq!(decoded.r_seed, seed);
        assert_eq!(decoded.p_tilde, p_tilde);
        assert_eq!(decoded.h_cols, rows);
    }

    #[test]
    fn wire_rejects_corrupt_headers_padding_and_popcount() {
        let rows = monotone_ranks(12, 7);
        let p_tilde = vec![0u128; 30];
        let bytes = serialize_public_key(12, 7, 15, D1, PAYLOAD_BYTES, &[3u8; 32], &p_tilde, &rows);

        let mut magic = bytes.clone();
        magic[0] ^= 0x01;
        assert_eq!(deserialize_public_key(&magic), Err(WireError::BadMagic));

        let mut version = bytes.clone();
        version[4] = 3;
        assert_eq!(deserialize_public_key(&version), Err(WireError::BadVersion));

        // Legacy v0.6 (d1 = 6) and v0.7 (d1 = 16) headers must be rejected with BadHeader
        let mut legacy_d1 = bytes.clone();
        legacy_d1[5] = 6;
        assert_eq!(
            deserialize_public_key(&legacy_d1),
            Err(WireError::BadHeader)
        );
        legacy_d1[5] = 16;
        assert_eq!(
            deserialize_public_key(&legacy_d1),
            Err(WireError::BadHeader)
        );

        let mut v2_on_v1_len = bytes.clone();
        v2_on_v1_len[4] = 2;
        assert_eq!(
            deserialize_public_key(&v2_on_v1_len),
            Err(WireError::BadLength)
        );

        let mut short = bytes.clone();
        short.pop();
        assert_eq!(deserialize_public_key(&short), Err(WireError::BadLength));

        let layout = ef_layout(12, 7).unwrap();
        assert_ne!(layout.low_bytes * 8, 7 * layout.low_bits);
        let graph_at = bytes.len() - (layout.low_bytes + layout.upper_bytes);
        let mut padded = bytes.clone();
        set_bit(&mut padded[graph_at..], layout.low_bytes * 8 - 1);
        assert_eq!(deserialize_public_key(&padded), Err(WireError::BadPadding));

        let upper_at = graph_at + layout.low_bytes;
        let mut pop = bytes.clone();
        let mut flipped = false;
        for pos in 0..layout.upper_bits {
            if pop[upper_at + pos / 8] & (1u8 << (pos % 8)) == 0 {
                set_bit(&mut pop[upper_at..], pos);
                flipped = true;
                break;
            }
        }
        assert!(flipped);
        assert_eq!(deserialize_public_key(&pop), Err(WireError::BadPopcount));
    }

    #[test]
    fn canonical_low_bucket_property() {
        let rows = vec![[0, 1, 2]; 7];
        let mut bytes =
            serialize_public_key(12, 7, 15, D1, PAYLOAD_BYTES, &[0; 32], &[0; 30], &rows);
        let start = 48 + 30 * 16;
        // Four low bits per row. Sweep every possible pair in the first byte.
        for pair in 0..=255u8 {
            bytes[start] = pair;
            bytes[start + 1] = 255;
            bytes[start + 2] = 255;
            bytes[start + 3] = 15;
            let result = crate::PublicKey::from_bytes(&bytes);
            assert_eq!(result.is_ok(), pair & 15 <= pair >> 4);
            if let Ok(pk) = result {
                assert_eq!(pk.to_bytes(), bytes);
                assert_eq!(
                    crate::kem::KemPublicKey::new(pk).pk_hash,
                    crate::xof::shake256_32(&bytes)
                );
            }
        }
    }
    fn locked_rows() -> Vec<[u32; 3]> {
        monotone_ranks(12, 7)
    }

    #[test]
    fn legacy_vector_has_valid_graph_but_too_few_r1_columns() {
        let seed = core::array::from_fn::<u8, 32, _>(|index| index as u8);
        let bytes: Vec<u8> = LOCKED_ISOG_V1_HEX
            .as_bytes()
            .chunks_exact(2)
            .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
            .collect();
        assert_eq!(&bytes[16..48], &seed);
        assert_eq!(deserialize_public_key(&bytes), Err(WireError::BadHeader));
        assert_eq!(decode_ef_graph(12, 7, &bytes[80..]).unwrap(), locked_rows());
    }

    #[test]
    fn pack_bits_rejects_trailing_padding() {
        let packed = pack_bits(&[1, 0, 1, 1, 0]);
        assert_eq!(packed.len(), 1);
        assert_eq!(unpack_bits(&packed, 5).unwrap(), vec![1, 0, 1, 1, 0]);
        assert_eq!(
            unpack_bits(&[packed[0] | 0x80], 5),
            Err(WireError::BadPadding)
        );
        assert_eq!(unpack_bits(&[], 3), Err(WireError::BadLength));
    }

    #[test]
    fn isgs_and_isgk_round_trip_and_reject_corruption() {
        let rows = vec![vec![0, 1, 2, 3], vec![4, 5, 6, 7]];
        let bytes = serialize_secret_key(20, 30, 4, 2, &rows);
        assert_eq!(bytes.len(), 16 + 8 * 4);
        let decoded = deserialize_secret_key(&bytes).expect("secret key");
        assert_eq!(decoded.v_rows, rows);
        assert_eq!(
            serialize_secret_key(decoded.n, decoded.m, decoded.k, decoded.l, &decoded.v_rows),
            bytes
        );

        let mut magic = bytes.clone();
        magic[0] ^= 1;
        assert_eq!(deserialize_secret_key(&magic), Err(WireError::BadMagic));
        let mut version = bytes.clone();
        version[4] = 2;
        assert_eq!(deserialize_secret_key(&version), Err(WireError::BadVersion));

        let mut duplicate = rows.clone();
        duplicate[1][0] = 0;
        let dup_bytes = serialize_secret_key(20, 30, 4, 2, &duplicate);
        assert_eq!(
            deserialize_secret_key(&dup_bytes),
            Err(WireError::BadHeader)
        );
        let mut out_of_range = rows.clone();
        out_of_range[0][0] = 30;
        let oor_bytes = serialize_secret_key(20, 30, 4, 2, &out_of_range);
        assert_eq!(
            deserialize_secret_key(&oor_bytes),
            Err(WireError::RankOutOfRange)
        );

        let params = Preset::Ephemeral.params();
        let pk_rows = monotone_ranks(params.n, params.m);
        let seed = [9u8; 32];
        let p_tilde = vec![0u128; 2 * params.l];
        let pk_bytes = serialize_public_key(
            params.n,
            params.m,
            params.l,
            params.d1,
            params.payload_bytes,
            &seed,
            &p_tilde,
            &pk_rows,
        );
        assert_eq!(pk_bytes.len(), params.pk_bytes);
        let sk_rows: Vec<Vec<u32>> = (0..params.l)
            .map(|block| {
                (0..params.k)
                    .map(|index| (block * params.k + index) as u32)
                    .collect()
            })
            .collect();
        let sk_bytes = serialize_secret_key(params.n, params.m, params.k, params.l, &sk_rows);
        let z = [3u8; 32];
        let pk_hash = crate::xof::shake256_32(&pk_bytes);
        let kem = serialize_kem_secret_key(params.id, &z, &pk_hash, &pk_bytes, &sk_bytes);
        let opened = deserialize_kem_secret_key(&kem).expect("kem secret");
        assert_eq!(opened.preset, Preset::Ephemeral);
        assert_eq!(opened.z, z);
        assert_eq!(opened.sk.v_rows, sk_rows);
        assert_eq!(opened.pk.h_cols, pk_rows);

        let mut bad_magic = kem.clone();
        bad_magic[0] ^= 1;
        assert_eq!(
            deserialize_kem_secret_key(&bad_magic),
            Err(WireError::BadMagic)
        );
        let mut bad_version = kem.clone();
        bad_version[4] = 9;
        assert_eq!(
            deserialize_kem_secret_key(&bad_version),
            Err(WireError::BadVersion)
        );
        let mut bad_hash = kem.clone();
        bad_hash[40] ^= 1;
        assert_eq!(
            deserialize_kem_secret_key(&bad_hash),
            Err(WireError::BadHash)
        );
    }

    #[test]
    fn static256_isog_v2_wire_and_bounds_round_trip() {
        let params = Preset::Static256.params();
        assert_eq!(binom3(params.n as u64), 1_807_905_045_263_460);
        assert_eq!(ef_graph_len(params.n, params.m), 3_641_641);
        assert_eq!(
            16 + 32 + 2 * params.l * params.payload_bytes + ef_graph_len(params.n, params.m),
            params.pk_bytes
        );

        // Spot-check u32 combinadic round-trip above u16::MAX
        let triple = [10_000u32, 100_000, 221_365];
        let rank = lex_rank(params.n, triple);
        assert_eq!(lex_unrank(params.n, rank), triple);

        // Reject n > MAX_COLUMNS
        assert_eq!(
            ef_layout(MAX_COLUMNS + 1, 10).err(),
            Some(WireError::BadHeader)
        );

        // Toy ISOG v2 round-trip and preset version mismatch rejection
        let rows = monotone_ranks(70_000, 12);
        let p_tilde: Vec<u128> = (0..92)
            .map(|i| (i as u128) << 64 | (i as u128 + 1))
            .collect();
        let seed = [0x5Au8; 32];
        let bytes = serialize_public_key(
            70_000,
            12,
            23,
            STATIC256_D1,
            MAX_PAYLOAD_BYTES,
            &seed,
            &p_tilde,
            &rows,
        );
        assert_eq!(bytes[4], 2);
        let decoded = deserialize_public_key(&bytes).expect("isog v2");
        assert_eq!(decoded.payload_bytes, MAX_PAYLOAD_BYTES);
        assert_eq!(decoded.p_tilde, p_tilde);
        assert_eq!(decoded.h_cols, rows);

        // v1 header with n > 65535 must be rejected
        let mut v1_wide = bytes.clone();
        v1_wide[4] = 1;
        assert_eq!(deserialize_public_key(&v1_wide), Err(WireError::BadHeader));
        // Crafted ISGS header with m = u32::MAX must be rejected before allocation
        let mut huge_m = vec![0u8; 20];
        huge_m[..4].copy_from_slice(b"ISGS");
        huge_m[4] = 1;
        huge_m[5] = 1;
        huge_m[6..8].copy_from_slice(&1u16.to_le_bytes());
        huge_m[8..12].copy_from_slice(&100u32.to_le_bytes());
        huge_m[12..16].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(deserialize_secret_key(&huge_m), Err(WireError::BadHeader));
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    #[kani::proof]
    fn kani_binom_no_overflow() {
        let x: u64 = kani::any();
        kani::assume(x <= MAX_COLUMNS as u64);
        let _ = binom2(x);
        let _ = binom3(x);
    }

    #[kani::proof]
    #[kani::unwind(7)]
    fn kani_lex_rank_unrank_roundtrip() {
        // Exhaustive symbolic n in 3..=16 with arbitrary valid strict triple c0 < c1 < c2 < n
        let n_small: usize = kani::any();
        kani::assume((3..=16).contains(&n_small));
        let a0: u32 = kani::any();
        let a1: u32 = kani::any();
        let a2: u32 = kani::any();
        kani::assume(a0 < a1 && a1 < a2 && (a2 as usize) < n_small);
        let r_small = lex_rank(n_small, [a0, a1, a2]);
        assert!(r_small < binom3(n_small as u64));
        let unranked = lex_unrank(n_small, r_small);
        assert_eq!(unranked[0], a0);
        assert_eq!(unranked[1], a1);
        assert_eq!(unranked[2], a2);
    }

    #[kani::proof]
    #[kani::unwind(26)]
    fn kani_lex_rank_unrank_presets_and_max_columns() {
        // Preset and MAX_COLUMNS boundary triples without overflow or panic
        let n: usize = kani::any();
        kani::assume(n == 46_382 || n == 59_032 || n == 221_366 || n == MAX_COLUMNS);
        let mode: u8 = kani::any();
        kani::assume(mode < 4);
        let nu = n as u32;
        let triple = match mode {
            0 => [0, 1, 2],
            1 => [0, 1, nu - 1],
            2 => [nu - 3, nu - 2, nu - 1],
            _ => [nu / 3, nu / 2, nu - 1],
        };
        let r = lex_rank(n, triple);
        assert!(r < binom3(n as u64));
        assert_eq!(lex_unrank(n, r), triple);
    }

    #[kani::proof]
    fn kani_ef_layout_no_panic() {
        let n: usize = kani::any();
        let m: usize = kani::any();
        let _ = ef_layout(n, m);
    }

    #[kani::proof]
    fn kani_deserialize_isog_no_panic() {
        // Header-only ISOG (32 bytes), small ISGS and truncated ISGK (80 bytes). No full preset proof.
        let buf32: [u8; 32] = kani::any();
        let _ = deserialize_public_key(&buf32);
    }

    #[kani::proof]
    #[kani::unwind(6)]
    fn kani_deserialize_isgs_no_panic() {
        // Header-only ISOG (32 bytes), small ISGS and truncated ISGK (80 bytes). No full preset proof.
        let buf32: [u8; 32] = kani::any();
        let _ = deserialize_secret_key(&buf32);
    }

    #[kani::proof]
    fn kani_deserialize_isgk_no_panic() {
        // Only four bytes follow the 76-byte header. Nested keys are unreachable.
        let buf80: [u8; 80] = kani::any();
        let _ = deserialize_kem_secret_key(&buf80);
    }
}

impl std::fmt::Debug for DecodedSecretKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("DecodedSecretKey(REDACTED)")
    }
}
impl zeroize::ZeroizeOnDrop for DecodedSecretKey {}
impl Drop for DecodedSecretKey {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(&mut self.v_rows);
    }
}

impl std::fmt::Debug for DecodedKemSecretKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("DecodedKemSecretKey(REDACTED)")
    }
}
impl zeroize::ZeroizeOnDrop for DecodedKemSecretKey {}
impl Drop for DecodedKemSecretKey {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(&mut self.z);
    }
}
