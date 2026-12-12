//! `RM(1,5)–RS(n_out, 22)` codec over `GF(64)` with `prim = 0x43`.
//!
//! Reed–Solomon follows reedsolo: `fcr = 0`, generator `2`, polynomials stored highest-degree first.
//! `n_out = 44` (`nsym = 22`) is `Ephemeral`, `n_out = 56` (`nsym = 34`) is `Static`,
//! and dual-block `n_out = 60` (`nsym = 38` per half) is `Static256`.

use crate::{L, PAYLOAD_BYTES, RM_ERASURE_RADIUS, RS_N_OUT};

const RS_DATA: usize = 22;
const RM_BITS: usize = 32;
const FIELD: usize = 63;
const PRIM: u16 = 0x43;

struct Field {
    exp: [u8; FIELD * 2],
    log: [u8; FIELD + 1],
}

const fn mul_nolut(mut x: u16, mut y: u16) -> u16 {
    let mut acc = 0u16;
    while y != 0 {
        if y & 1 != 0 {
            acc ^= x;
        }
        y >>= 1;
        x <<= 1;
        if x & 64 != 0 {
            x ^= PRIM;
        }
    }
    acc
}

const fn field() -> Field {
    let mut exp = [0u8; FIELD * 2];
    let mut log = [0u8; FIELD + 1];
    let mut x = 1u16;
    let mut i = 0;
    while i < FIELD {
        exp[i] = x as u8;
        log[x as usize] = i as u8;
        x = mul_nolut(x, 2);
        i += 1;
    }
    while i < FIELD * 2 {
        exp[i] = exp[i - FIELD];
        i += 1;
    }
    Field { exp, log }
}

const FIELD_TABLES: Field = field();

const fn gf_mul(x: u8, y: u8) -> u8 {
    if x == 0 || y == 0 {
        0
    } else {
        FIELD_TABLES.exp
            [FIELD_TABLES.log[x as usize] as usize + FIELD_TABLES.log[y as usize] as usize]
    }
}

const fn gf_pow_gen(power: i32) -> u8 {
    FIELD_TABLES.exp[power.rem_euclid(FIELD as i32) as usize]
}

const fn generator_into<const CAP: usize>(nsym: usize) -> [u8; CAP] {
    let mut poly = [0u8; CAP];
    poly[0] = 1;
    let mut len = 1usize;
    let mut root = 0i32;
    while root < nsym as i32 {
        let alpha = gf_pow_gen(root);
        let mut next = [0u8; CAP];
        let mut i = 0;
        while i < len {
            next[i] ^= poly[i];
            next[i + 1] ^= gf_mul(poly[i], alpha);
            i += 1;
        }
        poly = next;
        len += 1;
        root += 1;
    }
    poly
}

/// Generator of `RS(40, 22)`, `nsym = 18`, highest degree first.
const GENERATOR_40: [u8; 19] = generator_into::<19>(18);
/// Generator of `RS(44, 22)`, `nsym = 22`, highest degree first.
const GENERATOR_44: [u8; 23] = generator_into::<23>(22);
/// Generator of `RS(48, 22)`, `nsym = 26`, highest degree first.
const GENERATOR_48: [u8; 27] = generator_into::<27>(26);
/// Generator of `RS(56, 22)`, `nsym = 34`, highest degree first.
const GENERATOR_56: [u8; 35] = generator_into::<35>(34);
/// Generator of `RS(60, 22)`, `nsym = 38`, highest degree first.
const GENERATOR_60: [u8; 39] = generator_into::<39>(38);

fn generator_poly(rs_n_out: usize) -> Option<&'static [u8]> {
    match rs_n_out {
        40 => Some(&GENERATOR_40),
        44 => Some(&GENERATOR_44),
        48 => Some(&GENERATOR_48),
        56 => Some(&GENERATOR_56),
        60 => Some(&GENERATOR_60),
        _ => None,
    }
}

const fn rm_masks() -> [u32; 64] {
    let mut masks = [0u32; 64];
    let mut symbol = 0u32;
    while symbol < 64 {
        let mut mask = 0u32;
        let mut point = 0u32;
        while point < 32 {
            let bit = ((symbol & point).count_ones() & 1) ^ (symbol >> 5);
            mask |= bit << point;
            point += 1;
        }
        masks[symbol as usize] = mask;
        symbol += 1;
    }
    masks
}

const RM_MASKS: [u32; 64] = rm_masks();

fn rs_encode_symbols(symbols: &[u8; RS_DATA], rs_n_out: usize) -> Vec<u8> {
    let generator = generator_poly(rs_n_out).expect("supported RS length");
    let mut out = vec![0u8; rs_n_out];
    out[..RS_DATA].copy_from_slice(symbols);
    let log_gen: Vec<u8> = generator
        .iter()
        .map(|&coef| FIELD_TABLES.log[coef as usize])
        .collect();
    for i in 0..RS_DATA {
        let coef = out[i];
        if coef == 0 {
            continue;
        }
        let log_coef = FIELD_TABLES.log[coef as usize] as usize;
        for (j, &log_factor) in log_gen.iter().enumerate().skip(1) {
            out[i + j] ^= FIELD_TABLES.exp[log_coef + log_factor as usize];
        }
    }
    out[..RS_DATA].copy_from_slice(symbols);
    out
}

fn payload_symbols(payload: &[u8; PAYLOAD_BYTES]) -> [u8; RS_DATA] {
    let message = u128::from_be_bytes(*payload);
    let mut symbols = [0u8; RS_DATA];
    for (index, symbol) in symbols.iter_mut().enumerate() {
        let mut value = 0u8;
        for k in 0..6 {
            let bit_index = index * 6 + k;
            let bit = if bit_index < 128 {
                ((message >> (127 - bit_index)) & 1) as u8
            } else {
                0
            };
            value = (value << 1) | bit;
        }
        *symbol = value;
    }
    symbols
}

fn fwht32(values: &mut [i32; RM_BITS]) {
    let mut width = 1;
    while width < RM_BITS {
        let mut base = 0;
        while base < RM_BITS {
            for offset in 0..width {
                let left = values[base + offset];
                let right = values[base + width + offset];
                values[base + offset] = left + right;
                values[base + width + offset] = left - right;
            }
            base += width * 2;
        }
        width *= 2;
    }
}

include!("decode_ct.rs");

fn expand_symbols(symbols: &[u8]) -> Vec<u8> {
    let mut bits = vec![0u8; symbols.len() * RM_BITS];
    for (block, &symbol) in symbols.iter().enumerate() {
        let mask = RM_MASKS[symbol as usize];
        for point in 0..RM_BITS {
            bits[block * RM_BITS + point] = ((mask >> point) & 1) as u8;
        }
    }
    bits
}

/// Encode a 16-byte payload to `rs_n_out * 32` RM–RS bits in `0/1` bytes.
pub fn encode_for(rs_n_out: usize, payload: &[u8; PAYLOAD_BYTES]) -> Vec<u8> {
    expand_symbols(&rs_encode_symbols(&payload_symbols(payload), rs_n_out))
}

/// Decode an RM–RS word of length `rs_n_out * 32`.
///
/// `corrections` counts erasure positions plus located symbol errors. The word is
/// rejected when `2 * errors + erasures > nsym` or symbol 21 has nonzero low 4 bits.
pub fn decode_for(rs_n_out: usize, bits: &[u8]) -> Option<([u8; PAYLOAD_BYTES], usize)> {
    if generator_poly(rs_n_out).is_none() || bits.len() != rs_n_out * RM_BITS {
        return None;
    }
    let (payload, corrections, valid_mask) = decode_for_ct(rs_n_out, bits);
    if valid_mask == 0xFF {
        Some((payload, corrections))
    } else {
        None
    }
}

/// Encode a 16-byte payload to `L` ephemeral RM–RS bits in `0/1` bytes.
pub fn encode(payload: &[u8; PAYLOAD_BYTES]) -> [u8; L] {
    let bits = encode_for(RS_N_OUT, payload);
    let mut out = [0u8; L];
    out.copy_from_slice(&bits);
    out
}

/// Decode an ephemeral RM–RS word. `corrections` counts erasure positions plus located symbol errors.
pub fn decode(bits: &[u8; L]) -> Option<([u8; PAYLOAD_BYTES], usize)> {
    decode_for(RS_N_OUT, bits)
}

/// Binary generator `G_ECC` with `rs_n_out * 32` rows.
/// Bit `127 - j` of row `i` is `encode_for(e_j)[i]`.
pub fn generator_matrix_for(rs_n_out: usize) -> Vec<u128> {
    let mut matrix = vec![0u128; rs_n_out * RM_BITS];
    for bit in 0..128 {
        let mut payload = [0u8; PAYLOAD_BYTES];
        payload[bit / 8] = 1 << (7 - (bit % 8));
        for (row, &code_bit) in encode_for(rs_n_out, &payload).iter().enumerate() {
            if code_bit != 0 {
                matrix[row] |= 1u128 << (127 - bit);
            }
        }
    }
    matrix
}

/// Encode a 32-byte payload as two independent `RM(1,5)–RS(rs_n_out, 22)` blocks.
pub fn encode_dual_for(rs_n_out: usize, payload: &[u8; 32]) -> Vec<u8> {
    let left: [u8; PAYLOAD_BYTES] = payload[..PAYLOAD_BYTES].try_into().unwrap();
    let right: [u8; PAYLOAD_BYTES] = payload[PAYLOAD_BYTES..].try_into().unwrap();
    let mut out = encode_for(rs_n_out, &left);
    out.extend_from_slice(&encode_for(rs_n_out, &right));
    out
}

/// Constant-time dual-block RM–RS decode without short-circuiting.
pub fn decode_dual_for_ct(rs_n_out: usize, bits: &[u8]) -> ([u8; 32], usize, u8) {
    if !(RS_DATA..=MAX_N).contains(&rs_n_out) || bits.len() != 2 * rs_n_out * RM_BITS {
        return ([0; 32], 0, 0);
    }
    let half = rs_n_out * RM_BITS;
    let (mut left, corr0, valid0) = decode_for_ct(rs_n_out, &bits[..half]);
    let (mut right, corr1, valid1) = decode_for_ct(rs_n_out, &bits[half..2 * half]);
    let mut payload = [0u8; 32];
    payload[..PAYLOAD_BYTES].copy_from_slice(&left);
    payload[PAYLOAD_BYTES..].copy_from_slice(&right);
    zeroize::Zeroize::zeroize(&mut left);
    zeroize::Zeroize::zeroize(&mut right);
    (payload, corr0 + corr1, valid0 & valid1)
}

/// Decode a dual-block RM–RS word of length `2 * rs_n_out * 32`.
pub fn decode_dual_for(rs_n_out: usize, bits: &[u8]) -> Option<([u8; 32], usize)> {
    if generator_poly(rs_n_out).is_none() || bits.len() != 2 * rs_n_out * RM_BITS {
        return None;
    }
    let (payload, corrections, valid_mask) = decode_dual_for_ct(rs_n_out, bits);
    if valid_mask == 0xFF {
        Some((payload, corrections))
    } else {
        None
    }
}

/// Binary generator `G_ECC` for two parallel blocks (`2 * rs_n_out * 32` rows by 256 columns).
pub fn generator_matrix_dual_for(rs_n_out: usize) -> Vec<[u128; 2]> {
    let single = generator_matrix_for(rs_n_out);
    let mut matrix = Vec::with_capacity(2 * single.len());
    for &row in &single {
        matrix.push([row, 0u128]);
    }
    for &row in &single {
        matrix.push([0u128, row]);
    }
    matrix
}

/// Ephemeral binary generator `G_ECC`. Bit `127 - j` of row `i` is `encode(e_j)[i]`.
pub fn generator_matrix() -> [u128; L] {
    let matrix = generator_matrix_for(RS_N_OUT);
    let mut out = [0u128; L];
    out.copy_from_slice(&matrix);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::xof::XofRng;
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    use sha3::Shake256;

    fn shake32(data: &[u8]) -> [u8; 32] {
        let mut hasher = Shake256::default();
        hasher.update(data);
        let mut out = [0u8; 32];
        hasher.finalize_xof().read(&mut out);
        out
    }

    fn hex32(text: &str) -> [u8; 32] {
        let mut out = [0u8; 32];
        for (i, byte) in out.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).unwrap();
        }
        out
    }

    fn xor_mask(bits: &mut [u8; L], block: usize, mask: u32) {
        for point in 0..RM_BITS {
            bits[block * RM_BITS + point] ^= ((mask >> point) & 1) as u8;
        }
    }

    fn flip_prefix(bits: &mut [u8; L], block: usize, count: usize) {
        for point in 0..count {
            bits[block * RM_BITS + point] ^= 1;
        }
    }

    #[test]
    fn field_and_rm_tables_match_the_code_parameters() {
        assert_eq!(FIELD_TABLES.exp[0], 1);
        assert_eq!(FIELD_TABLES.log[2], 1);
        assert_eq!(FIELD_TABLES.exp[FIELD], 1);
        let mut seen = [false; FIELD + 1];
        for value in &FIELD_TABLES.exp[..FIELD] {
            seen[*value as usize] = true;
        }
        assert!(seen[1..].iter().all(|&present| present));
        assert_eq!(RM_MASKS[0], 0);
        assert_eq!(RM_MASKS[1].count_ones(), 16);
        assert!(RM_MASKS[1..].iter().all(|mask| mask.count_ones() >= 16));
        assert_eq!(payload_symbols(&[0u8; 16])[21] & 0x0F, 0);
    }

    #[test]
    fn encode_and_generator_match_python() {
        let vectors = [
            (
                [0u8; 16],
                "ab301adf63054981981e4ed966fc0d94c2ba2ab386117676d28ba7339bb7ca3c",
            ),
            (
                *b"0123456789abcdef",
                "f45f61dd14753da481c4bcb7e2cdb04b28d4ebb6c3bfa55a8525cd1228bc7181",
            ),
            (
                core::array::from_fn(|i| i as u8),
                "651772e9e9c6f7d44f2f49b50709be2c03431bd9098d5113ab4cb827effb1a18",
            ),
            (
                [0xA5; 16],
                "afa07b5b51bb7e470a6511ce8f49f430354e52841e16f96b82f1285412a4c74c",
            ),
        ];
        for (payload, digest) in vectors {
            let code = encode_for(40, &payload);
            assert_eq!(shake32(&code), hex32(digest));
            assert_eq!(decode_for(40, &code), Some((payload, 0)));
        }
        assert_eq!(
            encode_for(40, b"0123456789abcdef")[..8],
            [0, 0, 0, 0, 1, 1, 1, 1]
        );

        let matrix40 = generator_matrix_for(40);
        let mut bytes = Vec::with_capacity(40 * 32 * 128);
        for row in &matrix40 {
            for bit in 0..128 {
                bytes.push(((row >> (127 - bit)) & 1) as u8);
            }
        }
        assert_eq!(
            shake32(&bytes),
            hex32("651f5befac54b5839d2ed6c7e9be847a9f69ab043ff7e2e56e0147f24de3a74c")
        );
        let payload = *b"0123456789abcdef";
        let matrix = generator_matrix();
        let code = encode(&payload);
        let message = u128::from_be_bytes(payload);
        for (row, &bit) in code.iter().enumerate() {
            assert_eq!((matrix[row] & message).count_ones() & 1, u32::from(bit));
        }
    }

    #[test]
    fn rm_tie_break_matches_python() {
        let bits = [
            1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0,
            0, 1, 0,
        ];
        assert_eq!(rm_decode(&bits), (57, 10));
        let other = [
            1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0,
            1, 1, 0,
        ];
        assert_eq!(rm_decode(&other), (15, 11));
    }

    #[test]
    fn decode_hits_the_error_and_erasure_boundary() {
        let payload = *b"0123456789abcdef";
        // Ephemeral RS(44, 22): nsym = 22 -> up to 11 errors or 22 erasures
        let mut eleven = encode(&payload);
        for block in 0..11 {
            xor_mask(&mut eleven, block, RM_MASKS[1]);
        }
        assert_eq!(decode(&eleven), Some((payload, 11)));
        xor_mask(&mut eleven, 11, RM_MASKS[1]);
        assert_eq!(decode(&eleven), None);

        let mut mixed = encode(&payload);
        for block in 0..20 {
            flip_prefix(&mut mixed, block, 8);
        }
        xor_mask(&mut mixed, 20, RM_MASKS[1]);
        assert_eq!(decode(&mixed), Some((payload, 21)));
        let mut over = encode(&payload);
        for block in 0..21 {
            flip_prefix(&mut over, block, 8);
        }
        xor_mask(&mut over, 21, RM_MASKS[1]);
        assert_eq!(decode(&over), None);

        let mut erasures = encode(&payload);
        for block in 0..22 {
            flip_prefix(&mut erasures, block, 8);
        }
        assert_eq!(decode(&erasures), Some((payload, 22)));
        flip_prefix(&mut erasures, 22, 8);
        assert_eq!(decode(&erasures), None);

        // 20 erasures + 2 errors (2e + s = 24 > 22) must reject
        let mut beyond = encode(&payload);
        for block in 0..20 {
            flip_prefix(&mut beyond, block, 8);
        }
        xor_mask(&mut beyond, 20, RM_MASKS[1]);
        xor_mask(&mut beyond, 24, RM_MASKS[1]);
        assert_eq!(decode(&beyond), None);

        let mut symbols = [0u8; RS_DATA];
        symbols[21] = 0x01;
        let padded = expand_symbols(&rs_encode_symbols(&symbols, RS_N_OUT));
        assert_eq!(decode_for(RS_N_OUT, &padded), None);

        // Static RS(56, 22): nsym = 34 -> up to 17 errors or 34 erasures
        let mut err56 = encode_for(56, &payload);
        for block in 0..17 {
            xor_mask_at(&mut err56, block, RM_MASKS[1]);
        }
        assert_eq!(decode_for(56, &err56), Some((payload, 17)));
        xor_mask_at(&mut err56, 17, RM_MASKS[1]);
        assert_eq!(decode_for(56, &err56), None);

        let mut er56 = encode_for(56, &payload);
        for block in 0..34 {
            flip_prefix_at(&mut er56, block, 8);
        }
        assert_eq!(decode_for(56, &er56), Some((payload, 34)));
        flip_prefix_at(&mut er56, 34, 8);
        assert_eq!(decode_for(56, &er56), None);
    }

    #[test]
    fn noisy_words_at_projected_ber_decode() {
        let mut rng = XofRng::new(b"rmrs-noise", &[5u8; 32]);
        let threshold = (0.135 * ((1u128 << 64) as f64)) as u64;
        let mut corrections = 0usize;
        for _ in 0..200 {
            let mut payload = [0u8; PAYLOAD_BYTES];
            rng.fill_bytes(&mut payload);
            let mut bits = encode(&payload);
            for bit in &mut bits {
                if rng.next_u64_le() < threshold {
                    *bit ^= 1;
                }
            }
            let (decoded, count) = decode(&bits).expect("word inside the correction radius");
            assert_eq!(decoded, payload);
            corrections += count;
        }
        assert!(corrections > 0);
    }

    #[test]
    fn static_rs48_matches_python_and_the_correction_boundary() {
        let vectors = [
            (
                [0u8; 16],
                "77ac8073d0b0b12dfd67783ca01f173d11e3888d391f0620da0a6c1d72f6df34",
            ),
            (
                *b"0123456789abcdef",
                "a26814bd28a4343c818758e8e88da4fa2672777007d55de615aa7da91fa42e49",
            ),
        ];
        for (payload, digest) in vectors {
            let code = encode_for(48, &payload);
            assert_eq!(code.len(), 1_536);
            assert_eq!(shake32(&code), hex32(digest));
            assert_eq!(decode_for(48, &code), Some((payload, 0)));
        }
        let matrix = generator_matrix_for(48);
        assert_eq!(matrix.len(), 1_536);
        let mut bytes = Vec::with_capacity(1_536 * 128);
        for row in &matrix {
            for bit in 0..128 {
                bytes.push(((row >> (127 - bit)) & 1) as u8);
            }
        }
        assert_eq!(
            shake32(&bytes),
            hex32("0b30799aad5a1db240928d95f48aade513c2d675f151c28cb46c2d68ba68c523")
        );

        let payload = *b"0123456789abcdef";
        let mut errors = encode_for(48, &payload);
        for block in 0..13 {
            xor_mask_at(&mut errors, block, RM_MASKS[1]);
        }
        assert_eq!(decode_for(48, &errors), Some((payload, 13)));
        xor_mask_at(&mut errors, 13, RM_MASKS[1]);
        assert_eq!(decode_for(48, &errors), None);

        let mut erasures = encode_for(48, &payload);
        for block in 0..26 {
            flip_prefix_at(&mut erasures, block, 8);
        }
        assert_eq!(decode_for(48, &erasures), Some((payload, 26)));
        flip_prefix_at(&mut erasures, 26, 8);
        assert_eq!(decode_for(48, &erasures), None);

        let mut one = encode_for(48, &payload);
        for block in 0..24 {
            flip_prefix_at(&mut one, block, 8);
        }
        xor_mask_at(&mut one, 25, RM_MASKS[1]);
        assert_eq!(decode_for(48, &one), Some((payload, 25)));

        let mut two = encode_for(48, &payload);
        for block in 0..24 {
            flip_prefix_at(&mut two, block, 8);
        }
        xor_mask_at(&mut two, 25, RM_MASKS[1]);
        xor_mask_at(&mut two, 30, RM_MASKS[1]);
        assert_eq!(decode_for(48, &two), None);

        assert_eq!(decode_for(48, &[0u8; 10]), None);
        assert_eq!(GENERATOR_40.len(), 19);
        assert_eq!(GENERATOR_44.len(), 23);
        assert_eq!(GENERATOR_48.len(), 27);
        assert_eq!(GENERATOR_56.len(), 35);
        assert_eq!(GENERATOR_60.len(), 39);
    }

    #[test]
    fn static256_dual_rs60_codec_hits_boundary_and_linearity() {
        let mut payload = [0u8; 32];
        for (i, b) in payload.iter_mut().enumerate() {
            *b = (i as u8).wrapping_mul(17).wrapping_add(3);
        }
        let code = encode_dual_for(60, &payload);
        assert_eq!(code.len(), 3_840);
        assert_eq!(decode_dual_for(60, &code), Some((payload, 0)));

        // Linearity against generator_matrix_dual_for(60)
        let matrix = generator_matrix_dual_for(60);
        assert_eq!(matrix.len(), 3_840);
        let mu0 = u128::from_be_bytes(payload[..16].try_into().unwrap());
        let mu1 = u128::from_be_bytes(payload[16..32].try_into().unwrap());
        for (row, &bit) in code.iter().enumerate() {
            let dot =
                ((matrix[row][0] & mu0).count_ones() ^ (matrix[row][1] & mu1).count_ones()) & 1;
            assert_eq!(dot, u32::from(bit));
        }

        // Max errors (19 per half) and erasures (38 per half)
        let mut errors = code.clone();
        for block in 0..19 {
            xor_mask_at(&mut errors, block, RM_MASKS[1]);
            xor_mask_at(&mut errors, 60 + block, RM_MASKS[1]);
        }
        assert_eq!(decode_dual_for(60, &errors), Some((payload, 38)));
        // Corrupting either half beyond radius must reject
        let mut bad_left = errors.clone();
        xor_mask_at(&mut bad_left, 19, RM_MASKS[1]);
        assert_eq!(decode_dual_for(60, &bad_left), None);
        let mut bad_right = errors.clone();
        xor_mask_at(&mut bad_right, 60 + 19, RM_MASKS[1]);
        assert_eq!(decode_dual_for(60, &bad_right), None);

        let mut erasures = code.clone();
        for block in 0..38 {
            flip_prefix_at(&mut erasures, block, 8);
            flip_prefix_at(&mut erasures, 60 + block, 8);
        }
        assert_eq!(decode_dual_for(60, &erasures), Some((payload, 76)));
        flip_prefix_at(&mut erasures, 60 + 38, 8);
        assert_eq!(decode_dual_for(60, &erasures), None);
    }

    fn xor_mask_at(bits: &mut [u8], block: usize, mask: u32) {
        for point in 0..RM_BITS {
            bits[block * RM_BITS + point] ^= ((mask >> point) & 1) as u8;
        }
    }

    fn flip_prefix_at(bits: &mut [u8], block: usize, count: usize) {
        for point in 0..count {
            bits[block * RM_BITS + point] ^= 1;
        }
    }

    #[test]
    fn constant_time_field_matches_the_reference_tables() {
        for x in 0..64u8 {
            for y in 0..64u8 {
                assert_eq!(gf_mul_ct(x, y), gf_mul(x, y));
            }
            let product = gf_mul_ct(x, gf_inv_ct(x));
            assert_eq!(product, u8::from(x != 0));
        }
    }

    #[test]
    fn constant_time_decoder_covers_the_radius_at_random() {
        let mut rng = XofRng::new(b"ct-decode", &[9u8; 32]);
        for &n_out in &[44usize, 56, 60] {
            let nsym = n_out - RS_DATA;
            for trial in 0..500u32 {
                let mut payload = [0u8; PAYLOAD_BYTES];
                rng.fill_bytes(&mut payload);
                let mut bits = encode_for(n_out, &payload);
                let mode = trial % 5;
                let (errors, erasures, expect_ok) = match mode {
                    0 => (0, 0, true),
                    1 => (0, nsym, true),
                    2 => (nsym / 2, 0, true),
                    3 => (2, nsym - 4, true),
                    _ => (nsym / 2 + 1, 0, false),
                };
                let mut used = vec![false; n_out];
                let mut cursor = (trial as usize * 5) % n_out;
                for _ in 0..erasures {
                    while used[cursor] {
                        cursor = (cursor + 1) % n_out;
                    }
                    used[cursor] = true;
                    for point in 0..8 {
                        bits[cursor * RM_BITS + point] ^= 1;
                    }
                    cursor = (cursor + 2) % n_out;
                }
                for _ in 0..errors {
                    while used[cursor] {
                        cursor = (cursor + 1) % n_out;
                    }
                    used[cursor] = true;
                    for point in 0..RM_BITS {
                        bits[cursor * RM_BITS + point] ^= ((RM_MASKS[1] >> point) & 1) as u8;
                    }
                    cursor = (cursor + 3) % n_out;
                }
                if n_out == 60 && expect_ok {
                    let mut dual = bits.clone();
                    dual.extend_from_slice(&bits);
                    let (decoded, corrected, valid) = decode_dual_for_ct(60, &dual);
                    assert_eq!(valid, 255);
                    assert_eq!(corrected, 2 * (errors + erasures));
                    assert_eq!(decoded.as_slice(), [payload, payload].concat());
                }
                let decoded = decode_for(n_out, &bits);
                if expect_ok {
                    assert_eq!(
                        decoded.map(|item| item.0),
                        Some(payload),
                        "n_out={n_out} trial={trial}"
                    );
                } else {
                    assert!(decoded.is_none(), "n_out={n_out} trial={trial}");
                }
            }
        }
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    #[kani::proof]
    fn kani_gf_mul_ct_matches_lut() {
        let x: u8 = kani::any();
        let y: u8 = kani::any();
        kani::assume(x < 64 && y < 64);
        let prod = gf_mul_ct(x, y);
        assert!(prod < 64);
        assert_eq!(prod, gf_mul(x, y));
    }

    #[kani::proof]
    fn kani_gf_inv_ct_spec() {
        let x: u8 = kani::any();
        kani::assume(x < 64);
        let inv = gf_inv_ct(x);
        assert!(inv < 64);
        assert_eq!(gf_mul_ct(x, inv), u8::from(x != 0));
    }

    #[kani::proof]
    fn kani_ct_primitives() {
        let bit: u8 = kani::any();
        assert_eq!(ct_mask_u8(bit), if (bit & 1) != 0 { 0xFF } else { 0x00 });

        let val: u8 = kani::any();
        assert_eq!(ct_is_zero_u8(val), u8::from(val == 0));

        let yes_u8: u8 = kani::any();
        let no_u8: u8 = kani::any();
        let mask = ct_mask_u8(bit);
        assert_eq!(
            select_u8(mask, yes_u8, no_u8),
            if mask == 0xFF { yes_u8 } else { no_u8 }
        );

        let yes_us: usize = kani::any();
        let no_us: usize = kani::any();
        assert_eq!(
            select_usize(bit, yes_us, no_us),
            if (bit & 1) != 0 { yes_us } else { no_us }
        );

        let a: usize = kani::any();
        let b: usize = kani::any();
        kani::assume(a <= (usize::MAX / 2) && b <= (usize::MAX / 2));
        assert_eq!(ct_lt_bit(a, b), u8::from(a < b));
    }

    #[kani::proof]
    fn kani_berlekamp_guard_no_overflow() {
        let nsym: usize = kani::any();
        let step: usize = kani::any();
        let erase_count: usize = kani::any();
        kani::assume(nsym <= 38 && step < nsym && erase_count <= 60);
        let sum = step + erase_count;
        assert_eq!(
            ct_lt_bit(sum, nsym),
            u8::from(step < nsym.saturating_sub(erase_count))
        );
    }

    #[kani::proof]
    #[kani::unwind(34)]
    fn kani_rm_decode_bounds_and_exactness() {
        let symbol: u8 = kani::any();
        kani::assume(symbol < 64);
        let mask = RM_MASKS[symbol as usize];
        let mut codeword = [0u8; RM_BITS];
        for point in 0..RM_BITS {
            codeword[point] = ((mask >> point) & 1) as u8;
        }
        assert_eq!(rm_decode(&codeword), (symbol, 0));

        let raw: [u8; RM_BITS] = kani::any();
        for &b in &raw {
            kani::assume(b <= 1);
        }
        let (sym, dist) = rm_decode(&raw);
        assert!(sym < 64);
        assert!(dist <= 16);
    }
}
