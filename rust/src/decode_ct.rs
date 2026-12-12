const MAX_N: usize = 63;
const MAX_POLY: usize = 41;

const ALPHA_POW: [u8; FIELD] = {
    let mut table = [0u8; FIELD];
    let mut index = 0;
    while index < FIELD {
        table[index] = FIELD_TABLES.exp[index];
        index += 1;
    }
    table
};

fn gf_mul_ct(mut x: u8, mut y: u8) -> u8 {
    let mut acc = 0u8;
    let mask = ct_mask_u8(y);
    acc ^= x & mask;
    let hi = ct_mask_u8(x >> 5);
    x = ((x << 1) ^ (0x43 & hi)) & 0x3F;
    y >>= 1;
    let mask = ct_mask_u8(y);
    acc ^= x & mask;
    let hi = ct_mask_u8(x >> 5);
    x = ((x << 1) ^ (0x43 & hi)) & 0x3F;
    y >>= 1;
    let mask = ct_mask_u8(y);
    acc ^= x & mask;
    let hi = ct_mask_u8(x >> 5);
    x = ((x << 1) ^ (0x43 & hi)) & 0x3F;
    y >>= 1;
    let mask = ct_mask_u8(y);
    acc ^= x & mask;
    let hi = ct_mask_u8(x >> 5);
    x = ((x << 1) ^ (0x43 & hi)) & 0x3F;
    y >>= 1;
    let mask = ct_mask_u8(y);
    acc ^= x & mask;
    let hi = ct_mask_u8(x >> 5);
    x = ((x << 1) ^ (0x43 & hi)) & 0x3F;
    y >>= 1;
    let mask = ct_mask_u8(y);
    acc ^= x & mask;
    acc
}

fn gf_inv_ct(x: u8) -> u8 {
    let x2 = gf_mul_ct(x, x);
    let x4 = gf_mul_ct(x2, x2);
    let x8 = gf_mul_ct(x4, x4);
    let x16 = gf_mul_ct(x8, x8);
    let x32 = gf_mul_ct(x16, x16);
    gf_mul_ct(gf_mul_ct(gf_mul_ct(gf_mul_ct(x2, x4), x8), x16), x32)
}

fn gf_div_ct(x: u8, y: u8) -> u8 {
    gf_mul_ct(x, gf_inv_ct(y))
}

#[inline(always)]
fn ct_mask_u8(bit: u8) -> u8 {
    core::hint::black_box(0u8.wrapping_sub(bit & 1))
}

fn ct_is_zero_u8(value: u8) -> u8 {
    let value = u32::from(value);
    core::hint::black_box((((value | value.wrapping_neg()) >> 31) as u8) ^ 1)
}

fn ct_nonzero_u8(value: u8) -> u8 {
    core::hint::black_box(ct_is_zero_u8(value) ^ 1)
}

#[inline(always)]
fn select_u8(mask: u8, yes: u8, no: u8) -> u8 {
    let mask = core::hint::black_box(mask);
    (yes & mask) | (no & !mask)
}

fn ct_lt_bit(left: usize, right: usize) -> u8 {
    (left.wrapping_sub(right) >> (usize::BITS - 1)) as u8
}

fn ct_eq_bit(left: usize, right: usize) -> u8 {
    let diff = left ^ right;
    core::hint::black_box((((diff | diff.wrapping_neg()) >> (usize::BITS - 1)) as u8) ^ 1)
}

#[inline(always)]
fn select_usize(bit: u8, yes: usize, no: usize) -> usize {
    let mask = core::hint::black_box(0usize.wrapping_sub(usize::from(bit & 1)));
    (yes & mask) | (no & !mask)
}

fn eval_high(msg: &[u8], n_out: usize, x: u8) -> u8 {
    let mut acc = msg[0];
    for item in msg.iter().take(n_out).skip(1) {
        acc = gf_mul_ct(acc, x) ^ item;
    }
    acc
}

fn eval_low(poly: &[u8; MAX_POLY], x: u8) -> u8 {
    let mut acc = 0u8;
    for coef in poly.iter().rev() {
        acc = gf_mul_ct(acc, x) ^ coef;
    }
    acc
}

fn shift_low(poly: &[u8; MAX_POLY]) -> [u8; MAX_POLY] {
    let mut shifted = [0u8; MAX_POLY];
    shifted[1..].copy_from_slice(&poly[..MAX_POLY - 1]);
    shifted
}

fn locator_degree(poly: &[u8; MAX_POLY]) -> usize {
    let mut degree = 0usize;
    for (index, &coef) in poly.iter().enumerate() {
        degree = select_usize(ct_nonzero_u8(coef), index, degree);
    }
    degree
}

fn rm_decode(bits: &[u8]) -> (u8, usize) {
    let mut scores = [0i32; RM_BITS];
    let mut received = 0u32;
    for (point, &bit) in bits.iter().enumerate() {
        let bit = bit & 1;
        scores[point] = 1 - 2 * i32::from(bit);
        received |= u32::from(bit) << point;
    }
    fwht32(&mut scores);
    let mut best_mag = -1i32;
    let mut best_error = u32::MAX;
    let mut best_symbol = 0u8;
    for point in 0..RM_BITS {
        let score = scores[point];
        let neg = core::hint::black_box(score >> 31);
        let magnitude = (score ^ neg) - neg;
        let symbol = (point as u8) | ((neg as u8) & 32);
        let mask = RM_MASKS[point] ^ (neg as u32);
        let error = received ^ mask;
        let greater = ((best_mag as i64).wrapping_sub(magnitude as i64) >> 63) as u32;
        let diff = (magnitude as u32) ^ (best_mag as u32);
        let nonzero = ((u64::from(diff) | u64::from(diff).wrapping_neg()) >> 63) as u32;
        let equal = 0u32.wrapping_sub(nonzero ^ 1);
        let smaller_error = {
            let diff = (error as u64).wrapping_sub(best_error as u64);
            0u32.wrapping_sub((diff >> 63) as u32)
        };
        let update = core::hint::black_box(greater | (equal & smaller_error));
        best_mag = ((magnitude as u32) & update | (best_mag as u32) & !update) as i32;
        best_error = (error & update) | (best_error & !update);
        best_symbol = select_u8(update as u8, symbol, best_symbol);
    }
    let distance = ((RM_BITS as i32 - best_mag) / 2) as usize;
    zeroize::Zeroize::zeroize(&mut scores);
    (best_symbol, distance)
}

fn payload_from_symbols(symbols: &[u8]) -> ([u8; PAYLOAD_BYTES], u8) {
    let mut payload = [0u8; PAYLOAD_BYTES];
    for (index, &symbol) in symbols.iter().enumerate().take(RS_DATA) {
        for k in 0..6 {
            let bit_index = index * 6 + k;
            if bit_index >= 128 {
                break;
            }
            let bit = (symbol >> (5 - k)) & 1;
            payload[bit_index / 8] |= bit << (7 - (bit_index % 8));
        }
    }
    let pad_ok = ct_is_zero_u8(symbols[RS_DATA - 1] & 0x0F);
    (payload, ct_mask_u8(pad_ok))
}

/// Constant-time RM–RS decode. `valid_mask` is `0xFF` on success and `0x00` otherwise.
pub fn decode_for_ct(rs_n_out: usize, bits: &[u8]) -> ([u8; PAYLOAD_BYTES], usize, u8) {
    if !(RS_DATA..=MAX_N).contains(&rs_n_out) || bits.len() != rs_n_out * RM_BITS {
        return ([0; PAYLOAD_BYTES], 0, 0);
    }
    let nsym = rs_n_out - RS_DATA;
    let mut symbols = zeroize::Zeroizing::new([0u8; MAX_N]);
    let mut is_erased = zeroize::Zeroizing::new([0u8; MAX_N]);
    for block in 0..rs_n_out {
        let (symbol, distance) = rm_decode(&bits[block * RM_BITS..(block + 1) * RM_BITS]);
        symbols[block] = symbol;
        let erased = (((RM_ERASURE_RADIUS as i32 - distance as i32) >> 31) as u8) & 1;
        is_erased[block] = erased;
    }
    let mut msg = zeroize::Zeroizing::new([0u8; MAX_N]);
    msg[..rs_n_out].copy_from_slice(&symbols[..rs_n_out]);
    for pos in 0..rs_n_out {
        msg[pos] &= !ct_mask_u8(is_erased[pos]);
    }

    let mut synd = zeroize::Zeroizing::new([0u8; MAX_POLY]);
    for j in 0..nsym {
        synd[j] = eval_high(&*msg, rs_n_out, ALPHA_POW[j]);
    }
    let mut modified = synd.clone();
    for pos in 0..rs_n_out {
        let x = ALPHA_POW[(rs_n_out - 1 - pos) % FIELD];
        let mask = ct_mask_u8(is_erased[pos]);
        let mut next = zeroize::Zeroizing::new([0u8; MAX_POLY]);
        for j in 0..nsym.saturating_sub(1) {
            let updated = gf_mul_ct(modified[j], x) ^ modified[j + 1];
            next[j] = select_u8(mask, updated, modified[j]);
        }
        if nsym > 0 {
            next[nsym - 1] = select_u8(mask, 0, modified[nsym - 1]);
        }
        modified = next;
    }

    let (locator, _len_c) = berlekamp_ct(&modified, nsym, &is_erased, rs_n_out);
    let locator = zeroize::Zeroizing::new(locator);
    let degree = locator_degree(&locator);
    let mut is_err = zeroize::Zeroizing::new([0u8; MAX_N]);
    let mut found_errs = 0usize;
    for pos in 0..rs_n_out {
        let exponent = (rs_n_out - 1 - pos) % FIELD;
        let x_inv = ALPHA_POW[(FIELD - exponent) % FIELD];
        let value = eval_low(&locator, x_inv);
        let hit = ct_is_zero_u8(value) & (1 ^ is_erased[pos]);
        is_err[pos] = hit;
        found_errs += usize::from(hit);
    }

    let mut erase_count = 0usize;
    let mut is_errata = zeroize::Zeroizing::new([0u8; MAX_N]);
    for pos in 0..rs_n_out {
        erase_count += usize::from(is_erased[pos]);
        is_errata[pos] = is_erased[pos] | is_err[pos];
    }

    let mut lambda = zeroize::Zeroizing::new([0u8; MAX_POLY]);
    lambda[0] = 1;
    for pos in 0..rs_n_out {
        let z = ALPHA_POW[(rs_n_out - 1 - pos) % FIELD];
        let mask = ct_mask_u8(is_errata[pos]);
        let mut next = zeroize::Zeroizing::new([0u8; MAX_POLY]);
        next[0] = lambda[0];
        for j in 1..MAX_POLY {
            next[j] = lambda[j] ^ gf_mul_ct(lambda[j - 1], z);
        }
        for j in 0..MAX_POLY {
            lambda[j] = select_u8(mask, next[j], lambda[j]);
        }
    }

    let mut omega = zeroize::Zeroizing::new([0u8; MAX_POLY]);
    for k in 0..nsym {
        let mut acc = 0u8;
        for j in 0..=k {
            acc ^= gf_mul_ct(synd[k - j], lambda[j]);
        }
        omega[k] = acc;
    }

    let mut bad_den = 0u8;
    for pos in 0..rs_n_out {
        let exponent = (rs_n_out - 1 - pos) % FIELD;
        let x = ALPHA_POW[exponent];
        let x_inv = ALPHA_POW[(FIELD - exponent) % FIELD];
        let num = gf_mul_ct(x, eval_low(&omega, x_inv));
        let mut den = 0u8;
        let mut power = 1u8;
        let mut j = 1usize;
        while j < MAX_POLY {
            den ^= gf_mul_ct(lambda[j], power);
            power = gf_mul_ct(power, gf_mul_ct(x_inv, x_inv));
            j += 2;
        }
        bad_den |= is_errata[pos] & ct_is_zero_u8(den);
        let mag = gf_div_ct(num, den);
        msg[pos] ^= ct_mask_u8(is_errata[pos]) & mag;
    }

    let mut bad_synd = 0u8;
    for &alpha in ALPHA_POW.iter().take(nsym) {
        bad_synd |= eval_high(&*msg, rs_n_out, alpha);
    }
    let (payload, pad_mask) = payload_from_symbols(&msg[..RS_DATA]);
    let ok = ct_lt_bit(erase_count, nsym + 1)
        & ct_lt_bit(2 * degree + erase_count, nsym + 1)
        & ct_eq_bit(found_errs, degree)
        & (bad_den ^ 1)
        & ct_is_zero_u8(bad_synd)
        & (pad_mask & 1);
    let corrections = erase_count + found_errs;
    (payload, corrections, ct_mask_u8(ok))
}

fn berlekamp_ct(
    synd: &[u8; MAX_POLY],
    nsym: usize,
    is_erased: &[u8; MAX_N],
    n_out: usize,
) -> ([u8; MAX_POLY], usize) {
    let mut erase_count = 0usize;
    for &erased in is_erased.iter().take(n_out) {
        erase_count += usize::from(erased);
    }
    let mut c = zeroize::Zeroizing::new([0u8; MAX_POLY]);
    let mut b = zeroize::Zeroizing::new([0u8; MAX_POLY]);
    c[0] = 1;
    b[0] = 1;
    let mut len_c = 1usize;
    let mut len_b = 1usize;
    for step in 0..nsym {
        let active = ct_lt_bit(step + erase_count, nsym);
        let active_mask = ct_mask_u8(active);
        let mut delta = synd[step];
        for j in 1..MAX_POLY {
            let in_range = ct_lt_bit(j, step + 1);
            let past = if step >= j { synd[step - j] } else { 0 };
            delta ^= gf_mul_ct(c[j], past) & ct_mask_u8(in_range);
        }
        delta &= active_mask;
        let shifted = zeroize::Zeroizing::new(shift_low(&b));
        let mut c_plus = c.clone();
        for index in 0..MAX_POLY {
            c_plus[index] ^= gf_mul_ct(shifted[index], delta);
        }
        let inv_delta = gf_inv_ct(delta);
        let mut b_from_c = zeroize::Zeroizing::new([0u8; MAX_POLY]);
        for index in 0..MAX_POLY {
            b_from_c[index] = gf_mul_ct(c[index], inv_delta);
        }
        let len_b_shifted = len_b + 1;
        let swap = ct_nonzero_u8(delta) & ct_lt_bit(len_c, len_b_shifted);
        let swap_mask = ct_mask_u8(swap);
        for index in 0..MAX_POLY {
            c[index] = select_u8(active_mask, c_plus[index], c[index]);
            let b_active = select_u8(swap_mask, b_from_c[index], shifted[index]);
            b[index] = select_u8(active_mask, b_active, b[index]);
        }
        let new_len_c = select_usize(swap, len_b_shifted, len_c);
        let new_len_b = select_usize(swap, len_c, len_b_shifted);
        len_c = select_usize(active, new_len_c, len_c);
        len_b = select_usize(active, new_len_b, len_b);
    }
    (*c, len_c)
}
