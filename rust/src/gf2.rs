//! Bit-packed Gauss–Jordan solver over `GF(2)`.

use crate::xof::XofRng;
use crate::MAX_D1;

/// `L` by `t` matrix whose block `i` is the XOR of `R1` rows indexed by `v_rows[i]`.
/// Bits are packed little-endian in `u64` words, `ceil(t / 64)` words per row.
pub fn compute_vr1(
    v_rows: &[impl AsRef<[u32]>],
    r1_cols: &[([u16; MAX_D1], u8)],
    t: usize,
) -> Vec<u64> {
    let stride = t.div_ceil(64);
    let mut packed = vec![0u64; v_rows.len() * stride];
    for (block, rows) in v_rows.iter().enumerate() {
        let dest = block * stride;
        for &row in rows.as_ref() {
            let (cols, len) = r1_cols[row as usize];
            for &col in &cols[..len as usize] {
                let col = col as usize;
                debug_assert!(col < t);
                packed[dest + col / 64] ^= 1u64 << (col % 64);
            }
        }
    }
    packed
}

/// Sample a uniform solution of `M * P = target` over `GF(2)`, or `None` when `rank(M) < rows`.
///
/// Each row of `m_rows` is `ceil(cols / 64)` little-endian words. `target[r]` is `W` 128-bit
/// right-hand-side words for that row, and `P[c]` is the `W`-word solution entry for column `c`.
pub fn solve_underdetermined_gf2_words<const W: usize>(
    m_rows: &[Vec<u64>],
    cols: usize,
    target: &[[u128; W]],
    rng: &mut XofRng,
) -> Option<Vec<[u128; W]>> {
    let rows = m_rows.len();
    assert!(
        cols > rows && target.len() == rows,
        "expected a full-width underdetermined system"
    );
    let stride_m = cols.div_ceil(64);
    let stride = stride_m + 2 * W;
    let mut buf = zeroize::Zeroizing::new(vec![0u64; rows * stride]);
    let last_mask = if cols.is_multiple_of(64) {
        u64::MAX
    } else {
        (1u64 << (cols % 64)) - 1
    };
    for (r, row) in m_rows.iter().enumerate() {
        assert_eq!(row.len(), stride_m);
        let base = r * stride;
        buf[base..base + stride_m].copy_from_slice(row);
        buf[base + stride_m - 1] &= last_mask;
        for w in 0..W {
            buf[base + stride_m + 2 * w] = target[r][w] as u64;
            buf[base + stride_m + 2 * w + 1] = (target[r][w] >> 64) as u64;
        }
    }

    let mut pivots = zeroize::Zeroizing::new(Vec::with_capacity(rows));
    for col in 0..cols {
        let word = col / 64;
        let mask = 1u64 << (col % 64);
        let row = pivots.len();
        let Some(pivot) = (row..rows).find(|&r| buf[r * stride + word] & mask != 0) else {
            continue;
        };
        if pivot != row {
            for w in 0..stride {
                buf.swap(row * stride + w, pivot * stride + w);
            }
        }
        for r in 0..rows {
            if r != row && buf[r * stride + word] & mask != 0 {
                for w in 0..stride {
                    let src = buf[row * stride + w];
                    buf[r * stride + w] ^= src;
                }
            }
        }
        pivots.push(col);
        if pivots.len() == rows {
            break;
        }
    }
    if pivots.len() != rows {
        return None;
    }

    let mut is_pivot = zeroize::Zeroizing::new(vec![false; cols]);
    for &col in pivots.iter() {
        is_pivot[col] = true;
    }
    let mut solution = vec![[0u128; W]; cols];
    for col in 0..cols {
        if !is_pivot[col] {
            for slot in &mut solution[col] {
                *slot = rng.next_u128_le();
            }
        }
    }
    for (row, &pivot_col) in pivots.iter().enumerate() {
        let base = row * stride;
        let mut acc = [0u128; W];
        for w in 0..W {
            acc[w] = u128::from(buf[base + stride_m + 2 * w])
                | (u128::from(buf[base + stride_m + 2 * w + 1]) << 64);
        }
        for col in 0..cols {
            if is_pivot[col] {
                continue;
            }
            if (buf[base + col / 64] >> (col % 64)) & 1 == 1 {
                for w in 0..W {
                    acc[w] ^= solution[col][w];
                }
            }
        }
        solution[pivot_col] = acc;
        zeroize::Zeroize::zeroize(&mut acc);
    }
    assert!(
        solution_matches_words(m_rows, cols, target, &solution),
        "RREF solution failed the GF(2) product check"
    );
    Some(solution)
}

pub fn solution_matches_words<const W: usize>(
    m_rows: &[Vec<u64>],
    cols: usize,
    target: &[[u128; W]],
    solution: &[[u128; W]],
) -> bool {
    if solution.len() != cols || m_rows.len() != target.len() {
        return false;
    }
    m_rows.iter().zip(target).all(|(row, expected)| {
        let mut acc = [0u128; W];
        for col in 0..cols {
            if (row[col / 64] >> (col % 64)) & 1 == 1 {
                for w in 0..W {
                    acc[w] ^= solution[col][w];
                }
            }
        }
        acc == *expected
    })
}

/// Sample a uniform solution of `M * P = target` over `GF(2)`, or `None` when `rank(M) < rows`.
///
/// Each row of `m_rows` is `ceil(cols / 64)` little-endian words. `target[r]` is the 128-bit
/// right-hand side for that row, and `P[c]` is the 128-bit solution entry for column `c`.
pub fn solve_underdetermined_gf2(
    m_rows: &[Vec<u64>],
    cols: usize,
    target: &[u128],
    rng: &mut XofRng,
) -> Option<Vec<u128>> {
    let wrapped: Vec<[u128; 1]> = target.iter().map(|&v| [v]).collect();
    solve_underdetermined_gf2_words(m_rows, cols, &wrapped, rng)
        .map(|sol| sol.into_iter().map(|v| v[0]).collect())
}

/// Sample a uniform 256-bit-wide solution of `M * P = target` over `GF(2)`.
pub fn solve_underdetermined_gf2_256(
    m_rows: &[Vec<u64>],
    cols: usize,
    target: &[[u128; 2]],
    rng: &mut XofRng,
) -> Option<Vec<[u128; 2]>> {
    solve_underdetermined_gf2_words(m_rows, cols, target, rng)
}

pub fn solution_matches(
    m_rows: &[Vec<u64>],
    cols: usize,
    target: &[u128],
    solution: &[u128],
) -> bool {
    if solution.len() != cols || m_rows.len() != target.len() {
        return false;
    }
    m_rows.iter().zip(target).all(|(row, &expected)| {
        let mut acc = 0u128;
        for col in 0..cols {
            if (row[col / 64] >> (col % 64)) & 1 == 1 {
                acc ^= solution[col];
            }
        }
        acc == expected
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codec::generator_matrix;
    use crate::xof::{expand_r1_sparse, XofRng};
    use crate::{K, L, M};
    use std::time::Instant;

    fn rng() -> XofRng {
        XofRng::new(b"gf2-test", &[3u8; 32])
    }

    fn pack_rows(bits: &[Vec<u8>], cols: usize) -> Vec<Vec<u64>> {
        let stride = cols.div_ceil(64);
        bits.iter()
            .map(|row| {
                let mut words = vec![0u64; stride];
                for (col, &bit) in row.iter().enumerate() {
                    if bit != 0 {
                        words[col / 64] |= 1u64 << (col % 64);
                    }
                }
                words
            })
            .collect()
    }

    #[test]
    fn compute_vr1_xors_block_supports() {
        let mut rows = [0u32; K];
        rows[..K - 1].fill(0);
        rows[K - 1] = 1;
        let mut r1 = vec![([0u16; MAX_D1], 0u8); 2];
        let mut r0 = [0u16; MAX_D1];
        r0[..6].copy_from_slice(&[1, 2, 3, 4, 5, 6]);
        r1[0] = (r0, 6);
        let mut r1_row = [0u16; MAX_D1];
        r1_row[..6].copy_from_slice(&[1, 1, 1, 1, 1, 2]);
        r1[1] = (r1_row, 6);
        let packed = compute_vr1(&[rows], &r1, 64);
        // K = 100, so rows[0] appears 99 (odd) times and rows[1] appears once.
        assert_eq!(packed, vec![0b111_1000]);
    }

    #[test]
    fn solver_matches_small_affine_system_and_rejects_rank_loss() {
        let rows = pack_rows(&[vec![1, 0, 1, 1], vec![0, 1, 1, 0]], 4);
        let target = [0x0123_u128, 0x4567];
        let solution = solve_underdetermined_gf2(&rows, 4, &target, &mut rng()).unwrap();
        assert!(solution_matches(&rows, 4, &target, &solution));
        assert_eq!(solution[0] ^ solution[2] ^ solution[3], target[0]);
        assert_eq!(solution[1] ^ solution[2], target[1]);

        let singular = pack_rows(&[vec![1, 0, 1, 0], vec![1, 0, 1, 0]], 4);
        assert!(solve_underdetermined_gf2(&singular, 4, &target, &mut rng()).is_none());
    }

    #[test]
    fn solver_crosses_the_u64_word_boundary() {
        let mut bits = vec![vec![0u8; 130]; 65];
        let mut stream = rng();
        for (r, row) in bits.iter_mut().enumerate() {
            row[r + 1] = 1;
            for _ in 0..8 {
                let col = 66 + stream.gen_range_usize(64);
                row[col] ^= 1;
            }
        }
        let packed = pack_rows(&bits, 130);
        let target: Vec<u128> = (0..65)
            .map(|i| stream.next_u128_le() ^ (i as u128))
            .collect();
        let solution = solve_underdetermined_gf2(&packed, 130, &target, &mut stream).unwrap();
        assert!(solution_matches(&packed, 130, &target, &solution));

        let mut dependent = packed.clone();
        dependent[64] = dependent[2].clone();
        assert!(solve_underdetermined_gf2(&dependent, 130, &target, &mut stream).is_none());
    }

    #[test]
    fn full_size_sparse_system_matches_generator() {
        let seed = [11u8; 32];
        let started = Instant::now();
        let r1 = expand_r1_sparse(&seed, M, 2 * L, crate::D1);
        let expand = started.elapsed();

        let v_rows: Vec<[u32; K]> = (0..L)
            .map(|block| core::array::from_fn(|i| (block * K + i) as u32))
            .collect();
        let flat = compute_vr1(&v_rows, &r1, 2 * L);
        let stride = (2 * L).div_ceil(64);
        let m_rows: Vec<Vec<u64>> = flat.chunks(stride).map(<[u64]>::to_vec).collect();
        let odd_rows = m_rows
            .iter()
            .filter(|row| (row.iter().map(|w| w.count_ones()).sum::<u32>() & 1) == 1)
            .count();
        assert!(
            (550..=730).contains(&odd_rows),
            "expected ~50% odd-weight rows in M=VR1, got {odd_rows}/{L}"
        );
        let target = generator_matrix();
        let mut stream = XofRng::new(b"full-solve", &seed);
        let started = Instant::now();
        let solution = solve_underdetermined_gf2(&m_rows, 2 * L, &target, &mut stream)
            .expect("random sparse VR1 system should have full row rank");
        let rref = started.elapsed();
        assert!(solution_matches(&m_rows, 2 * L, &target, &solution));
        eprintln!("expand_r1_sparse M={M}: {expand:?}");
        eprintln!("gf2 rref {}x{}: {rref:?}", L, 2 * L);
    }
}
