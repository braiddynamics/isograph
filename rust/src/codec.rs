//! `RM(1,5)–RS(40,22)` codec over `GF(64)` with `prim = 0x43`.
//!
//! Reed–Solomon follows reedsolo: `fcr = 0`, generator `2`, polynomials stored highest-degree first.

use crate::{L, PAYLOAD_BYTES, RM_ERASURE_RADIUS, RS_N_OUT};

const RS_DATA: usize = 22;
const RS_NSYM: usize = RS_N_OUT - RS_DATA;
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

fn gf_inv(x: u8) -> u8 {
    FIELD_TABLES.exp[FIELD - FIELD_TABLES.log[x as usize] as usize]
}

fn gf_div(x: u8, y: u8) -> u8 {
    if x == 0 {
        return 0;
    }
    FIELD_TABLES.exp
        [FIELD_TABLES.log[x as usize] as usize + FIELD - FIELD_TABLES.log[y as usize] as usize]
}

const fn generator() -> [u8; RS_NSYM + 1] {
    let mut poly = [0u8; RS_NSYM + 1];
    poly[0] = 1;
    let mut len = 1usize;
    let mut root = 0i32;
    while root < RS_NSYM as i32 {
        let alpha = gf_pow_gen(root);
        let mut next = [0u8; RS_NSYM + 1];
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

const GENERATOR: [u8; RS_NSYM + 1] = generator();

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

fn poly_add(left: &[u8], right: &[u8]) -> Vec<u8> {
    let len = left.len().max(right.len());
    let mut sum = vec![0u8; len];
    sum[len - left.len()..].copy_from_slice(left);
    for (i, &coef) in right.iter().enumerate() {
        sum[len - right.len() + i] ^= coef;
    }
    sum
}

fn poly_scale(poly: &[u8], factor: u8) -> Vec<u8> {
    poly.iter().map(|&coef| gf_mul(coef, factor)).collect()
}

fn poly_mul(left: &[u8], right: &[u8]) -> Vec<u8> {
    let mut product = vec![0u8; left.len() + right.len() - 1];
    for (i, &a) in left.iter().enumerate() {
        if a == 0 {
            continue;
        }
        for (j, &b) in right.iter().enumerate() {
            product[i + j] ^= gf_mul(a, b);
        }
    }
    product
}

fn poly_eval(poly: &[u8], x: u8) -> u8 {
    poly.iter()
        .skip(1)
        .fold(poly[0], |acc, &coef| gf_mul(acc, x) ^ coef)
}

fn poly_div(dividend: &[u8], divisor: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let mut msg = dividend.to_vec();
    let span = divisor.len() - 1;
    if msg.len() >= span {
        for i in 0..msg.len() - span {
            let coef = msg[i];
            if coef == 0 {
                continue;
            }
            for (j, &factor) in divisor.iter().enumerate().skip(1) {
                if factor != 0 {
                    msg[i + j] ^= gf_mul(factor, coef);
                }
            }
        }
    }
    if span == 0 || msg.len() < span {
        return (Vec::new(), msg);
    }
    let rem = msg.split_off(msg.len() - span);
    (msg, rem)
}

fn rs_encode_symbols(symbols: &[u8; RS_DATA]) -> [u8; RS_N_OUT] {
    let mut out = [0u8; RS_N_OUT];
    out[..RS_DATA].copy_from_slice(symbols);
    let log_gen = GENERATOR.map(|coef| FIELD_TABLES.log[coef as usize]);
    for i in 0..RS_DATA {
        let coef = out[i];
        if coef == 0 {
            continue;
        }
        let log_coef = FIELD_TABLES.log[coef as usize] as usize;
        for j in 1..GENERATOR.len() {
            out[i + j] ^= FIELD_TABLES.exp[log_coef + log_gen[j] as usize];
        }
    }
    out[..RS_DATA].copy_from_slice(symbols);
    out
}

fn syndromes(msg: &[u8]) -> Vec<u8> {
    let mut synd = vec![0u8; RS_NSYM + 1];
    for i in 0..RS_NSYM {
        synd[i + 1] = poly_eval(msg, gf_pow_gen(i as i32));
    }
    synd
}

fn forney_syndromes(synd: &[u8], erase_pos: &[usize], n: usize) -> Vec<u8> {
    let mut modified = synd[1..].to_vec();
    for &pos in erase_pos {
        let x = gf_pow_gen((n - 1 - pos) as i32);
        for j in 0..modified.len() - 1 {
            modified[j] = gf_mul(modified[j], x) ^ modified[j + 1];
        }
    }
    modified
}

fn berlekamp_massey(synd: &[u8], erase_count: usize) -> Option<Vec<u8>> {
    let mut err_loc = vec![1u8];
    let mut old_loc = vec![1u8];
    let synd_shift = synd.len().saturating_sub(RS_NSYM);
    for i in 0..RS_NSYM - erase_count {
        let k = i + synd_shift;
        let mut delta = synd[k];
        for j in 1..err_loc.len() {
            delta ^= gf_mul(err_loc[err_loc.len() - (j + 1)], synd[k - j]);
        }
        old_loc.push(0);
        if delta != 0 {
            if old_loc.len() > err_loc.len() {
                let new_loc = poly_scale(&old_loc, delta);
                old_loc = poly_scale(&err_loc, gf_inv(delta));
                err_loc = new_loc;
            }
            err_loc = poly_add(&err_loc, &poly_scale(&old_loc, delta));
        }
    }
    while err_loc.first() == Some(&0) {
        err_loc.remove(0);
    }
    if err_loc.is_empty() {
        return None;
    }
    // Forney syndromes already remove the known erasures, so `errs` counts only
    // the unknown errors `e`. The Reed–Solomon radius is `2e + s <= nsym`.
    let errs = err_loc.len() - 1;
    if errs * 2 + erase_count > RS_NSYM {
        return None;
    }
    Some(err_loc)
}

fn chien_search(err_loc: &[u8], n: usize) -> Option<Vec<usize>> {
    let reversed: Vec<u8> = err_loc.iter().copied().rev().collect();
    let mut positions = Vec::new();
    for i in 0..n {
        if poly_eval(&reversed, gf_pow_gen(i as i32)) == 0 {
            positions.push(n - 1 - i);
        }
    }
    if positions.len() + 1 == err_loc.len() {
        Some(positions)
    } else {
        None
    }
}

fn correct_errata(msg: &mut [u8], synd: &[u8], positions: &[usize]) -> bool {
    let n = msg.len();
    let mut locator = vec![1u8];
    for &pos in positions {
        let alpha = gf_pow_gen((n - 1 - pos) as i32);
        locator = poly_mul(&locator, &[alpha, 1]);
    }
    let degree = locator.len() - 1;
    let mut reversed_synd = synd.to_vec();
    reversed_synd.reverse();
    let divisor = {
        let mut poly = vec![0u8; degree + 2];
        poly[0] = 1;
        poly
    };
    let (_, remainder) = poly_div(&poly_mul(&reversed_synd, &locator), &divisor);
    let x_values: Vec<u8> = positions
        .iter()
        .map(|&pos| gf_pow_gen(-((FIELD as i32) - (n - 1 - pos) as i32)))
        .collect();
    for (i, &xi) in x_values.iter().enumerate() {
        let xi_inv = gf_inv(xi);
        let mut derivative = 1u8;
        for (j, &xj) in x_values.iter().enumerate() {
            if i != j {
                derivative = gf_mul(derivative, 1 ^ gf_mul(xi_inv, xj));
            }
        }
        if derivative == 0 {
            return false;
        }
        let magnitude = gf_div(gf_mul(xi, poly_eval(&remainder, xi_inv)), derivative);
        msg[positions[i]] ^= magnitude;
    }
    true
}

fn rs_decode_symbols(
    received: &[u8; RS_N_OUT],
    erase_pos: &[usize],
) -> Option<([u8; RS_DATA], usize)> {
    if erase_pos.len() > RS_NSYM {
        return None;
    }
    let mut msg = *received;
    for &pos in erase_pos {
        msg[pos] = 0;
    }
    let synd = syndromes(&msg);
    if synd.iter().all(|&coef| coef == 0) {
        let mut data = [0u8; RS_DATA];
        data.copy_from_slice(&msg[..RS_DATA]);
        return Some((data, erase_pos.len()));
    }
    let err_loc = berlekamp_massey(
        &forney_syndromes(&synd, erase_pos, RS_N_OUT),
        erase_pos.len(),
    )?;
    let errors = chien_search(&err_loc, RS_N_OUT)?;
    let mut positions = erase_pos.to_vec();
    positions.extend(errors);
    if !correct_errata(&mut msg, &synd, &positions) {
        return None;
    }
    if syndromes(&msg).iter().any(|&coef| coef != 0) {
        return None;
    }
    let mut data = [0u8; RS_DATA];
    data.copy_from_slice(&msg[..RS_DATA]);
    Some((data, positions.len()))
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

fn symbols_to_payload(symbols: &[u8; RS_DATA]) -> Option<[u8; PAYLOAD_BYTES]> {
    if symbols[RS_DATA - 1] & 0x0F != 0 {
        return None;
    }
    let mut payload = [0u8; PAYLOAD_BYTES];
    for (index, &symbol) in symbols.iter().enumerate() {
        for k in 0..6 {
            let bit_index = index * 6 + k;
            if bit_index >= 128 {
                break;
            }
            if (symbol >> (5 - k)) & 1 == 1 {
                payload[bit_index / 8] |= 1 << (7 - (bit_index % 8));
            }
        }
    }
    Some(payload)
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

fn rm_decode(bits: &[u8]) -> (u8, usize) {
    let mut scores = [0i32; RM_BITS];
    let mut received = 0u32;
    for (point, &bit) in bits.iter().enumerate() {
        scores[point] = 1 - 2 * i32::from(bit);
        if bit != 0 {
            received |= 1u32 << point;
        }
    }
    fwht32(&mut scores);
    let mut best_mag = -1i32;
    let mut best_error = u32::MAX;
    let mut best_symbol = 0u8;
    for (point, &score) in scores.iter().enumerate() {
        let magnitude = score.abs();
        let symbol = if score < 0 {
            point as u8 + RM_BITS as u8
        } else {
            point as u8
        };
        let error = received ^ RM_MASKS[symbol as usize];
        if magnitude > best_mag || (magnitude == best_mag && error < best_error) {
            best_mag = magnitude;
            best_error = error;
            best_symbol = symbol;
        }
    }
    (best_symbol, ((RM_BITS as i32 - best_mag) / 2) as usize)
}

fn expand_symbols(symbols: &[u8; RS_N_OUT]) -> [u8; L] {
    let mut bits = [0u8; L];
    for (block, &symbol) in symbols.iter().enumerate() {
        let mask = RM_MASKS[symbol as usize];
        for point in 0..RM_BITS {
            bits[block * RM_BITS + point] = ((mask >> point) & 1) as u8;
        }
    }
    bits
}

/// Encode a 16-byte payload to `L` RM–RS bits in `0/1` bytes.
pub fn encode(payload: &[u8; PAYLOAD_BYTES]) -> [u8; L] {
    expand_symbols(&rs_encode_symbols(&payload_symbols(payload)))
}

/// Decode an RM–RS word. `corrections` counts erasure positions plus located symbol errors.
pub fn decode(bits: &[u8; L]) -> Option<([u8; PAYLOAD_BYTES], usize)> {
    let mut symbols = [0u8; RS_N_OUT];
    let mut erasures = Vec::new();
    for block in 0..RS_N_OUT {
        let (symbol, distance) = rm_decode(&bits[block * RM_BITS..(block + 1) * RM_BITS]);
        symbols[block] = symbol;
        if distance > RM_ERASURE_RADIUS {
            erasures.push(block);
        }
    }
    let (data, corrections) = rs_decode_symbols(&symbols, &erasures)?;
    Some((symbols_to_payload(&data)?, corrections))
}

/// Binary generator `G_ECC`. Bit `127 - j` of row `i` is `encode(e_j)[i]`.
pub fn generator_matrix() -> [u128; L] {
    let mut matrix = [0u128; L];
    for bit in 0..128 {
        let mut payload = [0u8; PAYLOAD_BYTES];
        payload[bit / 8] = 1 << (7 - (bit % 8));
        for (row, &code_bit) in encode(&payload).iter().enumerate() {
            if code_bit != 0 {
                matrix[row] |= 1u128 << (127 - bit);
            }
        }
    }
    matrix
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
            let code = encode(&payload);
            assert_eq!(shake32(&code), hex32(digest));
            assert_eq!(decode(&code), Some((payload, 0)));
        }
        assert_eq!(encode(b"0123456789abcdef")[..8], [0, 0, 0, 0, 1, 1, 1, 1]);

        let matrix = generator_matrix();
        let mut bytes = Vec::with_capacity(L * 128);
        for row in matrix {
            for bit in 0..128 {
                bytes.push(((row >> (127 - bit)) & 1) as u8);
            }
        }
        assert_eq!(
            shake32(&bytes),
            hex32("651f5befac54b5839d2ed6c7e9be847a9f69ab043ff7e2e56e0147f24de3a74c")
        );
        let payload = *b"0123456789abcdef";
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
        let mut nine = encode(&payload);
        for block in 0..9 {
            xor_mask(&mut nine, block, RM_MASKS[1]);
        }
        assert_eq!(decode(&nine), Some((payload, 9)));
        xor_mask(&mut nine, 9, RM_MASKS[1]);
        assert_eq!(decode(&nine), None);

        let mut mixed = encode(&payload);
        for block in 0..16 {
            flip_prefix(&mut mixed, block, 8);
        }
        xor_mask(&mut mixed, 16, RM_MASKS[1]);
        assert_eq!(decode(&mixed), Some((payload, 17)));
        let mut over = encode(&payload);
        for block in 0..17 {
            flip_prefix(&mut over, block, 8);
        }
        xor_mask(&mut over, 17, RM_MASKS[1]);
        assert_eq!(decode(&over), None);

        let mut erasures = encode(&payload);
        for block in 0..18 {
            flip_prefix(&mut erasures, block, 8);
        }
        assert_eq!(decode(&erasures), Some((payload, 18)));
        flip_prefix(&mut erasures, 18, 8);
        assert_eq!(decode(&erasures), None);

        // Adjacent symbol errors can sit inside another codeword (reedsolo miscorrects
        // 16 erasures + errors in blocks 16 and 17). Errors in blocks 16 and 20 are
        // 2e + s = 20 and both this decoder and reedsolo reject them.
        let mut beyond = encode(&payload);
        for block in 0..16 {
            flip_prefix(&mut beyond, block, 8);
        }
        xor_mask(&mut beyond, 16, RM_MASKS[1]);
        xor_mask(&mut beyond, 20, RM_MASKS[1]);
        assert_eq!(decode(&beyond), None);

        let mut symbols = [0u8; RS_DATA];
        symbols[21] = 0x01;
        let padded = expand_symbols(&rs_encode_symbols(&symbols));
        assert_eq!(decode(&padded), None);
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
}
