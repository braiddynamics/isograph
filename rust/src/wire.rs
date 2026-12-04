//! Fixed-length Elias–Fano public-key and ciphertext bytes.

use crate::D1;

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
}

/// Fields recovered from a public-key byte string.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecodedPublicKey {
    pub n: usize,
    pub m: usize,
    pub l: usize,
    pub d1: usize,
    pub r_seed: [u8; 32],
    pub p_tilde: Vec<u128>,
    pub h_cols: Vec<[u16; 3]>,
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
pub fn lex_rank(n: usize, row: [u16; 3]) -> u64 {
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
pub fn lex_unrank(n: usize, rank: u64) -> [u16; 3] {
    let n = n as u64;
    let universe = binom3(n);
    assert!(rank < universe, "rank is outside 0..C(n, 3)");
    let dual = universe - 1 - rank;
    let a = largest_at_most(2, n - 1, dual, binom3);
    let c0 = n - 1 - a;
    let rem1 = dual - binom3(a);
    let b = largest_at_most(1, a - 1, rem1, binom2);
    let c1 = n - 1 - b;
    let rem2 = rem1 - binom2(b);
    let c2 = n - 1 - rem2;
    [c0 as u16, c1 as u16, c2 as u16]
}

fn largest_at_most(mut lo: u64, mut hi: u64, target: u64, comb: fn(u64) -> u64) -> u64 {
    debug_assert!(lo <= hi && comb(lo) <= target);
    while lo < hi {
        let mid = lo + (hi - lo).div_ceil(2);
        if comb(mid) <= target {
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
    if !(3..=65_535).contains(&n) || m == 0 {
        return Err(WireError::BadHeader);
    }
    let universe = binom3(n as u64);
    let low_bits = if universe <= m as u64 {
        0
    } else {
        (universe / m as u64).ilog2() as usize
    };
    let low_bytes = (m * low_bits).div_ceil(8);
    let upper_bits = (((universe - 1) >> low_bits) as usize) + m + 1;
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
pub fn encode_ef_graph(n: usize, h_cols: &[[u16; 3]]) -> Vec<u8> {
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
    let mut cursor = 0usize;
    for &rank in &ranks {
        for bit in 0..layout.low_bits {
            if (rank >> bit) & 1 == 1 {
                set_bit(&mut bytes, cursor);
            }
            cursor += 1;
        }
    }
    debug_assert_eq!(cursor, h_cols.len() * layout.low_bits);
    for (index, &rank) in ranks.iter().enumerate() {
        let pos = layout.low_bytes * 8 + ((rank >> layout.low_bits) as usize) + index;
        debug_assert!(pos < layout.low_bytes * 8 + layout.upper_bits);
        set_bit(&mut bytes, pos);
    }
    bytes
}

/// Invert [`encode_ef_graph`].
pub fn decode_ef_graph(n: usize, m: usize, bytes: &[u8]) -> Result<Vec<[u16; 3]>, WireError> {
    let layout = ef_layout(n, m)?;
    if bytes.len() != layout.low_bytes + layout.upper_bytes {
        return Err(WireError::BadLength);
    }
    let (low, upper) = bytes.split_at(layout.low_bytes);
    if !padding_clear(low, m * layout.low_bits) || !padding_clear(upper, layout.upper_bits) {
        return Err(WireError::BadPadding);
    }
    let ones = (0..layout.upper_bits)
        .filter(|&pos| bit_at(upper, pos))
        .count();
    if ones != m {
        return Err(WireError::BadPopcount);
    }
    let mut rows = Vec::with_capacity(m);
    let mut hi = 0u64;
    let mut emitted = 0usize;
    for pos in 0..layout.upper_bits {
        if bit_at(upper, pos) {
            let low_bits = read_bits(low, emitted * layout.low_bits, layout.low_bits);
            let rank = (hi << layout.low_bits) | low_bits;
            if rank >= layout.universe {
                return Err(WireError::RankOutOfRange);
            }
            rows.push(lex_unrank(n, rank));
            emitted += 1;
        } else {
            hi += 1;
        }
    }
    debug_assert_eq!(emitted, m);
    Ok(rows)
}

/// `ISOG` public-key bytes: header, `r_seed`, `P_tilde`, Elias–Fano graph.
pub fn serialize_public_key(
    n: usize,
    m: usize,
    l: usize,
    d1: usize,
    r_seed: &[u8; 32],
    p_tilde: &[u128],
    h_cols: &[[u16; 3]],
) -> Vec<u8> {
    assert!(n <= u32::MAX as usize && m <= u32::MAX as usize && l <= u16::MAX as usize);
    assert_eq!(d1, D1);
    assert_eq!(p_tilde.len(), 2 * l);
    assert_eq!(h_cols.len(), m);
    let mut out = Vec::with_capacity(16 + 32 + p_tilde.len() * 16 + ef_graph_len(n, m));
    out.extend_from_slice(b"ISOG");
    out.push(1);
    out.push(d1 as u8);
    out.extend_from_slice(&(l as u16).to_le_bytes());
    out.extend_from_slice(&(n as u32).to_le_bytes());
    out.extend_from_slice(&(m as u32).to_le_bytes());
    out.extend_from_slice(r_seed);
    for &row in p_tilde {
        out.extend_from_slice(&row.to_le_bytes());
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
    if bytes[4] != 1 {
        return Err(WireError::BadVersion);
    }
    let d1 = usize::from(bytes[5]);
    let l = u16::from_le_bytes(bytes[6..8].try_into().unwrap()) as usize;
    let n = u32::from_le_bytes(bytes[8..12].try_into().unwrap()) as usize;
    let m = u32::from_le_bytes(bytes[12..16].try_into().unwrap()) as usize;
    if d1 != D1 || l == 0 || ef_layout(n, m).is_err() {
        return Err(WireError::BadHeader);
    }
    let p_bytes = 2 * l * 16;
    let total = 16 + 32 + p_bytes + ef_graph_len(n, m);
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
        r_seed,
        p_tilde,
        h_cols,
    })
}

/// Pack `0/1` bits LSB-first.
pub fn pack_bits(bits: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8; bits.len().div_ceil(8)];
    for (index, &bit) in bits.iter().enumerate() {
        debug_assert!(bit <= 1);
        if bit & 1 == 1 {
            set_bit(&mut out, index);
        }
    }
    out
}

/// Inverse of [`pack_bits`]. Trailing high bits in the last byte must be zero.
pub fn unpack_bits(bytes: &[u8], nbits: usize) -> Result<Vec<u8>, WireError> {
    if bytes.len() != nbits.div_ceil(8) {
        return Err(WireError::BadLength);
    }
    if !padding_clear(bytes, nbits) {
        return Err(WireError::BadPadding);
    }
    Ok((0..nbits)
        .map(|index| u8::from(bit_at(bytes, index)))
        .collect())
}

fn set_bit(bytes: &mut [u8], index: usize) {
    bytes[index / 8] |= 1u8 << (index % 8);
}

fn bit_at(bytes: &[u8], index: usize) -> bool {
    bytes[index / 8] & (1u8 << (index % 8)) != 0
}

fn read_bits(bytes: &[u8], start: usize, width: usize) -> u64 {
    let mut value = 0u64;
    for bit in 0..width {
        if bit_at(bytes, start + bit) {
            value |= 1u64 << bit;
        }
    }
    value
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
    use crate::{L, M, N};

    const LOCKED_ISOG_V1_HEX: &str = "49534f47010601000c00000007000000000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1fffeeddccbbaa9988776655443322110000112233445566778899aabbccddeeff40d4620b192209";

    fn exhaustive_order(n: usize) {
        let mut rank = 0u64;
        let mut previous = [0u16; 3];
        for c0 in 0..n {
            for c1 in (c0 + 1)..n {
                for c2 in (c1 + 1)..n {
                    let row = [c0 as u16, c1 as u16, c2 as u16];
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

    fn monotone_ranks(n: usize, m: usize) -> Vec<[u16; 3]> {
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
                [(n - 3) as u16, (n - 2) as u16, (n - 1) as u16]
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
        let bytes = serialize_public_key(N, M, L, D1, &seed, &p_tilde, &rows);
        assert_eq!(bytes.len(), 577_095);
        assert_eq!(ef_graph_len(N, M), 536_087);
        let layout = ef_layout(N, M).unwrap();
        assert_eq!(layout.low_bits, 25);
        assert_eq!(layout.low_bytes, 481_375);
        assert_eq!(layout.upper_bytes, 54_712);
        let decoded = deserialize_public_key(&bytes).unwrap();
        assert_eq!(decoded.n, N);
        assert_eq!(decoded.m, M);
        assert_eq!(decoded.l, L);
        assert_eq!(decoded.d1, D1);
        assert_eq!(decoded.r_seed, seed);
        assert_eq!(decoded.p_tilde, p_tilde);
        assert_eq!(decoded.h_cols, rows);
    }

    #[test]
    fn wire_rejects_corrupt_headers_padding_and_popcount() {
        let rows = monotone_ranks(12, 7);
        let p_tilde = vec![0u128; 2];
        let bytes = serialize_public_key(12, 7, 1, D1, &[3u8; 32], &p_tilde, &rows);

        let mut magic = bytes.clone();
        magic[0] ^= 0x01;
        assert_eq!(deserialize_public_key(&magic), Err(WireError::BadMagic));

        let mut version = bytes.clone();
        version[4] = 2;
        assert_eq!(deserialize_public_key(&version), Err(WireError::BadVersion));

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
            if !bit_at(&pop[upper_at..], pos) {
                set_bit(&mut pop[upper_at..], pos);
                flipped = true;
                break;
            }
        }
        assert!(flipped);
        assert_eq!(deserialize_public_key(&pop), Err(WireError::BadPopcount));
    }

    fn locked_rows() -> Vec<[u16; 3]> {
        monotone_ranks(12, 7)
    }

    #[test]
    fn locked_isog_v1_vector_matches_the_published_bytes() {
        let seed = core::array::from_fn::<u8, 32, _>(|index| index as u8);
        let p_tilde = vec![
            0x0011_2233_4455_6677_8899_aabb_ccdd_eeff,
            0xffee_ddcc_bbaa_9988_7766_5544_3322_1100,
        ];
        let bytes = serialize_public_key(12, 7, 1, D1, &seed, &p_tilde, &locked_rows());
        let hex: String = bytes.iter().map(|byte| format!("{byte:02x}")).collect();
        assert_eq!(hex, LOCKED_ISOG_V1_HEX);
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
}
