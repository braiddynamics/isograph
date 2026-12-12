//! Domain-separated SHAKE-256 stream and the sparse `R1` expander.

use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;
use zeroize::Zeroize;

use crate::MAX_D1;

const R1_DOMAIN: &[u8] = b"Isograph GF2 R1 v2\x00";

pub(crate) fn transcript(domain: &[u8], key: &[u8], ciphertext: &[u8]) -> [u8; 32] {
    let mut state = Shake256::default();
    for part in [domain, key, ciphertext] {
        state.update(part);
    }
    let mut out = [0; 32];
    state.finalize_xof().read(&mut out);
    out
}

const XOF_RATE: usize = 136;

/// Deterministic SHAKE-256 stream. `domain || seed` is the XOF input.
pub struct XofRng {
    reader: <Shake256 as ExtendableOutput>::Reader,
    buf: [u8; XOF_RATE],
    pos: usize,
}

impl XofRng {
    pub fn new(domain: &[u8], seed: &[u8; 32]) -> Self {
        let mut hasher = Shake256::default();
        hasher.update(domain);
        hasher.update(seed);
        Self {
            reader: hasher.finalize_xof(),
            buf: [0; XOF_RATE],
            pos: XOF_RATE,
        }
    }

    /// Domain-separated stream for one block: `domain || seed || index` as little-endian `u32`.
    pub fn new_indexed(domain: &[u8], seed: &[u8; 32], index: u32) -> Self {
        let mut hasher = Shake256::default();
        hasher.update(domain);
        hasher.update(seed);
        hasher.update(&index.to_le_bytes());
        Self {
            reader: hasher.finalize_xof(),
            buf: [0; XOF_RATE],
            pos: XOF_RATE,
        }
    }

    pub fn fill_bytes(&mut self, dest: &mut [u8]) {
        let mut written = 0;
        while written < dest.len() {
            if self.pos == XOF_RATE {
                self.reader.read(&mut self.buf);
                self.pos = 0;
            }
            let take = (dest.len() - written).min(XOF_RATE - self.pos);
            dest[written..written + take].copy_from_slice(&self.buf[self.pos..self.pos + take]);
            self.pos += take;
            written += take;
        }
    }

    pub fn next_u16_le(&mut self) -> u16 {
        let mut buf = [0u8; 2];
        self.fill_bytes(&mut buf);
        u16::from_le_bytes(buf)
    }

    pub fn next_u32_le(&mut self) -> u32 {
        let mut buf = [0u8; 4];
        self.fill_bytes(&mut buf);
        u32::from_le_bytes(buf)
    }

    pub fn next_u64_le(&mut self) -> u64 {
        let mut buf = [0u8; 8];
        self.fill_bytes(&mut buf);
        u64::from_le_bytes(buf)
    }

    pub fn next_u128_le(&mut self) -> u128 {
        let mut buf = [0u8; 16];
        self.fill_bytes(&mut buf);
        u128::from_le_bytes(buf)
    }

    /// Uniform integer in `0..bound` by rejection sampling on a `u128` draw.
    pub fn gen_range_usize(&mut self, bound: usize) -> usize {
        assert!(bound > 0, "empty range");
        let bound = bound as u128;
        let limit = (u128::MAX / bound) * bound;
        loop {
            let draw = self.next_u128_le();
            if draw < limit {
                return (draw % bound) as usize;
            }
        }
    }

    /// Uniform integer in `0..bound` by rejection sampling on a `u32` draw.
    pub fn gen_range_u32(&mut self, bound: u32) -> usize {
        assert!(bound > 0, "empty range");
        let limit = (u32::MAX / bound) * bound;
        loop {
            let draw = self.next_u32_le();
            if draw < limit {
                return (draw % bound) as usize;
            }
        }
    }

    /// Uniform `f64` in `[0, 1)` from the top 53 bits of a `u64`.
    pub fn next_f64_unit(&mut self) -> f64 {
        ((self.next_u64_le() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    /// Knuth's Poisson sampler. `lambda <= 0` returns `0`.
    pub fn sample_poisson(&mut self, lambda: f64) -> usize {
        if lambda <= 0.0 {
            return 0;
        }
        let limit = (-lambda).exp();
        let mut count = 0usize;
        let mut product = 1.0f64;
        loop {
            product *= self.next_f64_unit();
            if product <= limit {
                return count;
            }
            count += 1;
        }
    }
}

impl Drop for XofRng {
    fn drop(&mut self) {
        self.buf.zeroize();
    }
}

/// Streaming row supports of `R1`. One row is live at a time.
pub struct R1Cursor {
    rng: XofRng,
    t: usize,
    d1: usize,
    limit: usize,
    remaining: usize,
}

impl R1Cursor {
    pub fn new(seed: &[u8; 32], rows: usize, t: usize, d1: usize) -> Self {
        assert!((2..=MAX_D1).contains(&d1), "d1 out of supported range");
        assert!(rows < usize::MAX && d1 <= t && t <= 65_536);
        Self {
            rng: XofRng::new(R1_DOMAIN, seed),
            t,
            d1,
            limit: (65_536 / t) * t,
            remaining: rows,
        }
    }
}

impl Iterator for R1Cursor {
    type Item = ([u16; MAX_D1], u8);

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        self.remaining -= 1;
        let mut row = [0u16; MAX_D1];
        let base = self.d1 - 1;
        for slot in 0..base {
            loop {
                let value = self.rng.next_u16_le();
                let col = (value as usize) % self.t;
                if (value as usize) < self.limit && !row[..slot].contains(&(col as u16)) {
                    row[slot] = col as u16;
                    break;
                }
            }
        }
        let coin = self.rng.next_u16_le();
        if coin & 1 == 1 {
            loop {
                let value = self.rng.next_u16_le();
                let col = (value as usize) % self.t;
                if (value as usize) < self.limit && !row[..base].contains(&(col as u16)) {
                    row[base] = col as u16;
                    break;
                }
            }
            Some((row, self.d1 as u8))
        } else {
            Some((row, base as u8))
        }
    }
}

/// Variable-parity row supports of `R1`, matching `expand_R1_sparse` in `python/isograph/pke.py`.
pub fn expand_r1_sparse(
    seed: &[u8; 32],
    m: usize,
    t: usize,
    d1: usize,
) -> Vec<([u16; MAX_D1], u8)> {
    R1Cursor::new(seed, m, t, d1).collect()
}

/// First `dest.len()` bytes of `SHAKE256(data)`.
pub fn shake256_read(data: &[u8], dest: &mut [u8]) {
    let mut hasher = Shake256::default();
    hasher.update(data);
    hasher.finalize_xof().read(dest);
}

/// `SHAKE256(data)` truncated to 32 bytes.
pub fn shake256_32(data: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    shake256_read(data, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn seed() -> [u8; 32] {
        core::array::from_fn(|i| i as u8)
    }

    fn shake32(data: &[u8]) -> [u8; 32] {
        let mut hasher = Shake256::default();
        hasher.update(data);
        let mut out = [0u8; 32];
        hasher.finalize_xof().read(&mut out);
        out
    }

    fn r1_bytes(rows: &[([u16; MAX_D1], u8)], d1: usize) -> Vec<u8> {
        let mut raw = Vec::with_capacity(rows.len() * (d1 * 2 + 1));
        for &(row, len) in rows {
            raw.push(len);
            for &col in &row[..d1] {
                raw.extend(col.to_le_bytes());
            }
        }
        raw
    }

    #[test]
    fn xof_prefix_and_u16_match_python_shake() {
        let mut rng = XofRng::new(R1_DOMAIN, &seed());
        let mut prefix = [0u8; 34];
        rng.fill_bytes(&mut prefix);
        let expected = shake32(&[R1_DOMAIN, &seed()].concat());
        assert_eq!(&prefix[..32], expected);
        let mut fresh = XofRng::new(R1_DOMAIN, &seed());
        let mut skip = [0u8; 32];
        fresh.fill_bytes(&mut skip);
        assert_eq!(
            fresh.next_u16_le(),
            u16::from_le_bytes([prefix[32], prefix[33]])
        );
    }

    #[test]
    fn gen_range_is_deterministic_and_bounded() {
        assert_eq!(XofRng::new(b"range", &[9u8; 32]).gen_range_usize(1), 0);
        let mut left = XofRng::new(b"range", &[9u8; 32]);
        let mut right = XofRng::new(b"range", &[9u8; 32]);
        let mut counts = [0u32; 3];
        for _ in 0..9_000 {
            let value = left.gen_range_usize(3);
            assert!(value < 3);
            counts[value] += 1;
            assert_eq!(value, right.gen_range_usize(3));
        }
        assert!(counts.iter().all(|&count| (2_500..3_500).contains(&count)));
        let mut small = XofRng::new(b"range-u32", &[4u8; 32]);
        assert!((0..300).all(|_| small.gen_range_u32(7) < 7));
        assert!((0.0..1.0).contains(&small.next_f64_unit()));
        assert_eq!(XofRng::new(b"poisson", &[1u8; 32]).sample_poisson(0.0), 0);
        assert_eq!(XofRng::new(b"poisson", &[1u8; 32]).sample_poisson(-1.0), 0);
        assert_ne!(
            XofRng::new(b"range", &[1u8; 32]).next_u64_le(),
            XofRng::new(b"range", &[2u8; 32]).next_u64_le()
        );
    }

    #[test]
    fn expand_r1_variable_parity_is_deterministic_and_balanced() {
        for d1 in [crate::EPHEMERAL_D1, crate::STATIC_D1, crate::STATIC256_D1] {
            let short = expand_r1_sparse(&seed(), 1024, 2560, d1);
            let again = expand_r1_sparse(&seed(), 1024, 2560, d1);
            assert_eq!(short, again);
            assert_eq!(
                shake32(&r1_bytes(&short, d1)),
                shake32(&r1_bytes(&again, d1))
            );
        }

        let d1 = crate::D1;
        let full = expand_r1_sparse(&seed(), 16_384, 2_560, d1);
        let odd_rows = full
            .iter()
            .filter(|&&(_, len)| len == (d1 - 1) as u8)
            .count();
        let even_rows = full.iter().filter(|&&(_, len)| len == d1 as u8).count();
        assert_eq!(odd_rows + even_rows, full.len());
        assert!((7_800..=8_600).contains(&odd_rows), "odd_rows={odd_rows}");
        assert!(full.iter().all(|&(row, len)| {
            let len = len as usize;
            (len == d1 - 1 || len == d1)
                && row[len..].iter().all(|&c| c == 0)
                && row[..len].iter().all(|&col| (col as usize) < 2560)
                && (0..len).all(|i| !row[..i].contains(&row[i]))
        }));
    }
}
