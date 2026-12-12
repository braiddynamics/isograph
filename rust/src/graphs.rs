//! Cubic host sampling, girth repair, and the balanced planted public graph.

#[cfg(not(miri))]
use rayon::prelude::*;
use zeroize::{Zeroize, Zeroizing};

use crate::xof::XofRng;

#[derive(Default, Debug, Clone, PartialEq, Eq, zeroize::ZeroizeOnDrop)]
pub struct InjectionCounts {
    pub requested: [usize; 6],
    pub realized: [usize; 6],
}
impl Drop for PlantedGraph {
    fn drop(&mut self) {
        self.v_rows.zeroize();
    }
}

/// One lexicographically sorted planted biregular graph and its secret row blocks.
pub struct PlantedGraph {
    /// Accepted blocks only, indexed by host length minus two.
    pub injections: Vec<InjectionCounts>,
    pub n: usize,
    pub m: usize,
    pub k: usize,
    pub l: usize,
    /// Lexicographically sorted public rows. Each row is three strictly ascending columns.
    pub h_cols: Vec<[u32; 3]>,
    /// Secret check row indices after the canonical row permutation. `l` blocks of `k` rows.
    pub v_rows: Vec<Vec<u32>>,
}

/// `true` when every vertex is reachable from `0` and some edge closes an odd cycle.
pub fn is_connected_nonbipartite(edges: &[(u8, u8)], k: usize) -> bool {
    if k == 0 {
        return false;
    }
    let mut neighbors = vec![Vec::new(); k];
    for &(u, v) in edges {
        neighbors[u as usize].push(v);
        neighbors[v as usize].push(u);
    }
    let mut color = vec![None; k];
    color[0] = Some(false);
    let mut queue = Vec::with_capacity(k);
    queue.push(0u8);
    let mut head = 0;
    let mut odd_cycle = false;
    while head < queue.len() {
        let u = queue[head] as usize;
        head += 1;
        let cu = color[u].unwrap();
        for &v in &neighbors[u] {
            let v = v as usize;
            match color[v] {
                None => {
                    color[v] = Some(!cu);
                    queue.push(v as u8);
                }
                Some(cv) if cv == cu => odd_cycle = true,
                Some(_) => {}
            }
        }
    }
    queue.len() == k && odd_cycle
}

/// Lowest-triangle simple cubic host on `k` vertices. `k` is even and in `6..=255`.
pub fn sample_cubic_host(k: usize, rng: &mut XofRng) -> Vec<(u8, u8)> {
    assert!((6..=255).contains(&k) && k.is_multiple_of(2));
    let mut base = Vec::with_capacity(3 * k / 2);
    for u in 0..k {
        let v = (u + 1) % k;
        base.push(ordered(u as u8, v as u8));
    }
    for u in 0..k / 2 {
        base.push((u as u8, (u + k / 2) as u8));
    }
    let num_edges = base.len();
    let tries = if k == 6 { 1 } else { 8 };
    let mut best_edges = base.clone();
    let mut best_triangles = u32::MAX;
    for _ in 0..tries {
        let mut edges = base.clone();
        let mut adj = [BitSet256::ZERO; 256];
        for &(u, v) in &edges {
            link(&mut adj, u, v);
        }
        let attempts = 25 * num_edges;
        for _ in 0..attempts {
            let i = rng.gen_range_u32(num_edges as u32);
            let j = rng.gen_range_u32(num_edges as u32);
            if i == j {
                continue;
            }
            let (u, v) = edges[i];
            let (x0, y0) = edges[j];
            let (mut x, mut y) = (x0, y0);
            if rng.next_u32_le() & 1 == 1 {
                std::mem::swap(&mut x, &mut y);
            }
            if u == x || v == y {
                continue;
            }
            let e1 = ordered(u, x);
            let e2 = ordered(v, y);
            if e1 == e2 || linked(&adj, e1.0, e1.1) || linked(&adj, e2.0, e2.1) {
                continue;
            }
            unlink(&mut adj, u, v);
            unlink(&mut adj, x0, y0);
            link(&mut adj, e1.0, e1.1);
            link(&mut adj, e2.0, e2.1);
            edges[i] = e1;
            edges[j] = e2;
        }
        let triangles = triangle_count(&edges, &adj);
        if triangles < best_triangles {
            best_triangles = triangles;
            best_edges = edges;
        }
        if best_triangles == 0 {
            break;
        }
    }
    best_edges
}

/// Degree-preserving repair to girth at least `target_girth` (`6`, `7`, or `8`).
pub fn repair_host_girth(
    edges: &[(u8, u8)],
    k: usize,
    target_girth: usize,
    rng: &mut XofRng,
    max_steps: usize,
) -> Option<Vec<(u8, u8)>> {
    assert!((6..=8).contains(&target_girth) && k <= 255);
    let left_r = (target_girth - 2) / 2;
    let right_r = (target_girth - 1) / 2;
    let mut current: Vec<(u8, u8)> = edges.iter().map(|&(u, v)| ordered(u, v)).collect();
    let mut adj = [BitSet256::ZERO; 256];
    for &(u, v) in &current {
        assert!(
            u < v && (v as usize) < k && !linked(&adj, u, v),
            "expected a simple host"
        );
        link(&mut adj, u, v);
    }
    for step in 0..=max_steps {
        let Some(i) = pick_short_edge(&current, &adj, left_r, right_r, rng) else {
            return Some(current);
        };
        if step == max_steps {
            break;
        }
        let (u, v) = current[i];
        let mut escape: Option<(usize, u8, u8)> = None;
        let mut repaired = false;
        for _ in 0..40 {
            let j = rng.gen_range_u32(current.len() as u32);
            let (x0, y0) = current[j];
            let (mut x, mut y) = (x0, y0);
            if rng.gen_range_u32(2) == 1 {
                std::mem::swap(&mut x, &mut y);
            }
            if !four_distinct(u, v, x, y) || linked(&adj, u, y) || linked(&adj, x, v) {
                continue;
            }
            unlink(&mut adj, u, v);
            unlink(&mut adj, x, y);
            if target_girth > 6
                && (is_short(&adj, u, y, left_r, right_r) || is_short(&adj, x, v, left_r, right_r))
            {
                link(&mut adj, u, v);
                link(&mut adj, x, y);
                escape = Some((j, x, y));
                continue;
            }
            link(&mut adj, u, y);
            link(&mut adj, x, v);
            if !is_short(&adj, u, y, left_r, right_r) && !is_short(&adj, x, v, left_r, right_r) {
                current[i] = ordered(u, y);
                current[j] = ordered(x, v);
                repaired = true;
                break;
            }
            unlink(&mut adj, u, y);
            unlink(&mut adj, x, v);
            link(&mut adj, u, v);
            link(&mut adj, x, y);
            escape = Some((j, x, y));
        }
        if !repaired {
            if let Some((j, x, y)) = escape {
                if rng.next_f64_unit() < 0.02 {
                    unlink(&mut adj, u, v);
                    unlink(&mut adj, x, y);
                    link(&mut adj, u, y);
                    link(&mut adj, x, v);
                    current[i] = ordered(u, y);
                    current[j] = ordered(x, v);
                }
            }
        }
    }
    None
}

/// Turn `target_doubles` simple edges into parallel edges with degree-preserving swaps,
/// avoiding vertices in `protected` and marking the touched endpoints protected.
pub fn inject_matched_double_edges(
    edges: &[(u8, u8)],
    k: usize,
    target_doubles: usize,
    protected: &mut BitSet256,
    rng: &mut XofRng,
) -> Vec<(u8, u8)> {
    assert!(k <= 255);
    if target_doubles == 0 {
        return edges.to_vec();
    }
    let mut counts: Vec<((u8, u8), u8)> = Vec::new();
    for &edge in edges {
        let edge = ordered(edge.0, edge.1);
        if let Some((_, count)) = counts.iter_mut().find(|(key, _)| *key == edge) {
            *count += 1;
        } else {
            counts.push((edge, 1));
        }
    }
    let mut blocked = *protected;
    for &((u, v), count) in &counts {
        if count > 1 {
            blocked.insert(u);
            blocked.insert(v);
        }
    }
    for _ in 0..target_doubles {
        let mut singles: Vec<(u8, u8)> = counts
            .iter()
            .filter(|&&((u, v), count)| count == 1 && !blocked.contains(u) && !blocked.contains(v))
            .map(|(edge, _)| *edge)
            .collect();
        if singles.is_empty() {
            break;
        }
        singles.sort_unstable();
        let mut single_adj = vec![Vec::new(); k];
        for &(u, v) in &singles {
            single_adj[u as usize].push(v);
            single_adj[v as usize].push(u);
        }
        let mut injected = false;
        for _attempt in 0..250 {
            let (u, x) = singles[rng.gen_range_u32(singles.len() as u32)];
            let u_nbrs: Vec<u8> = single_adj[u as usize]
                .iter()
                .copied()
                .filter(|&v| v != x)
                .collect();
            let x_nbrs: Vec<u8> = single_adj[x as usize]
                .iter()
                .copied()
                .filter(|&y| y != u)
                .collect();
            if u_nbrs.is_empty() || x_nbrs.is_empty() {
                continue;
            }
            let v = u_nbrs[rng.gen_range_u32(u_nbrs.len() as u32)];
            let y = x_nbrs[rng.gen_range_u32(x_nbrs.len() as u32)];
            if v == y {
                continue;
            }
            let e_vy = ordered(v, y);
            if count_of(&counts, e_vy) != 0 {
                continue;
            }
            let mut adj = [BitSet256::ZERO; 256];
            for &((i, j), _) in &counts {
                link(&mut adj, i, j);
            }
            if !dist_at_least_7_without(&mut adj, u, v, x, y) {
                continue;
            }
            let e_uv = ordered(u, v);
            let e_xy = ordered(x, y);
            let e_ux = ordered(u, x);
            remove_edge(&mut counts, e_uv);
            remove_edge(&mut counts, e_xy);
            set_count(&mut counts, e_ux, 2);
            set_count(&mut counts, e_vy, 1);
            for vert in [u, x, v, y] {
                protected.insert(vert);
                blocked.insert(vert);
            }
            injected = true;
            break;
        }
        if !injected {
            break;
        }
    }
    let mut out = Vec::with_capacity(edges.len());
    for (edge, count) in counts {
        out.extend(std::iter::repeat_n(edge, count as usize));
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn dfs_simple_paths_le6(
    adj: &[BitSet256],
    cur: u8,
    depth: usize,
    target_dist: usize,
    visited: BitSet256,
    path_count: &mut [u16; 256],
    min_dist: &mut [u8; 256],
    path_nodes: &mut [BitSet256; 256],
) {
    let mut nbrs = adj[cur as usize];
    nbrs.and_not_assign(visited);
    let next_depth = depth + 1;
    while let Some(nxt_usize) = nbrs.pop_lsb() {
        let nxt = nxt_usize as u8;
        let mut next_visited = visited;
        next_visited.insert(nxt);
        path_count[nxt_usize] = path_count[nxt_usize].saturating_add(1);
        if (next_depth as u8) < min_dist[nxt_usize] {
            min_dist[nxt_usize] = next_depth as u8;
        }
        if next_depth == target_dist && path_count[nxt_usize] == 1 {
            path_nodes[nxt_usize] = next_visited;
        }
        if next_depth < 6 {
            dfs_simple_paths_le6(
                adj,
                nxt,
                next_depth,
                target_dist,
                next_visited,
                path_count,
                min_dist,
                path_nodes,
            );
        }
    }
}

fn dist_at_least_7_without(adj: &mut [BitSet256], a: u8, u: u8, b: u8, v: u8) -> bool {
    unlink(adj, a, u);
    unlink(adj, b, v);
    let left = ball_mask(adj, u, u, 3);
    let right = ball_mask(adj, v, v, 3);
    link(adj, a, u);
    link(adj, b, v);
    !left.intersects(right)
}

/// Inject `count` host `r`-cycles (`r` in `3..=7`) via exact degree-preserving 2-edge swaps
/// `(a, u), (b, v) -> (a, b), (u, v)` that each add +1 host `r`-cycle and 0 unintended cycles
/// of length <= 7 while avoiding `protected` vertices.
pub fn inject_matched_cycles(
    edges: &[(u8, u8)],
    k: usize,
    r: usize,
    count: usize,
    protected: &mut BitSet256,
    rng: &mut XofRng,
) -> Vec<(u8, u8)> {
    assert!((3..=7).contains(&r), "cycle length r must be in 3..=7");
    assert!(k <= 255);
    if count == 0 || r > k {
        return edges.to_vec();
    }
    let target_dist = r - 1;
    let mut counts: Vec<((u8, u8), u8)> = Vec::new();
    for &edge in edges {
        let edge = ordered(edge.0, edge.1);
        if let Some((_, c)) = counts.iter_mut().find(|(key, _)| *key == edge) {
            *c += 1;
        } else {
            counts.push((edge, 1));
        }
    }
    let mut blocked = *protected;
    let mut adj = [BitSet256::ZERO; 256];
    for &((u, v), c) in &counts {
        if c > 1 {
            blocked.insert(u);
            blocked.insert(v);
        }
        if c >= 1 {
            link(&mut adj, u, v);
        }
    }

    let mut path_count = [0u16; 256];
    let mut min_dist = [u8::MAX; 256];
    let mut path_nodes = [BitSet256::ZERO; 256];

    for _ in 0..count {
        let mut eligible = Vec::with_capacity(k);
        for v in 0..k {
            let v_u8 = v as u8;
            if !blocked.contains(v_u8) && adj[v].count_ones() >= 2 {
                eligible.push(v_u8);
            }
        }
        if eligible.is_empty() {
            break;
        }
        let mut injected = false;
        for _attempt in 0..500 {
            let a = eligible[rng.gen_range_u32(eligible.len() as u32)];
            path_count[..k].fill(0);
            min_dist[..k].fill(u8::MAX);
            dfs_simple_paths_le6(
                &adj,
                a,
                0,
                target_dist,
                BitSet256::bit(a),
                &mut path_count,
                &mut min_dist,
                &mut path_nodes,
            );
            let mut candidates_b = Vec::new();
            for b_idx in 0..k {
                let b = b_idx as u8;
                if !blocked.contains(b)
                    && min_dist[b_idx] as usize == target_dist
                    && path_count[b_idx] == 1
                    && !path_nodes[b_idx].intersects(blocked)
                {
                    candidates_b.push(b);
                }
            }
            if candidates_b.is_empty() {
                continue;
            }
            let b = candidates_b[rng.gen_range_u32(candidates_b.len() as u32)];
            let path_mask = path_nodes[b as usize];

            let mut u_nbrs = Vec::with_capacity(4);
            let mut u_bits = adj[a as usize];
            while let Some(x) = u_bits.pop_lsb() {
                let x_u8 = x as u8;
                if !blocked.contains(x_u8) && !path_mask.contains(x_u8) {
                    u_nbrs.push(x_u8);
                }
            }
            let mut v_nbrs = Vec::with_capacity(4);
            let mut v_bits = adj[b as usize];
            while let Some(x) = v_bits.pop_lsb() {
                let x_u8 = x as u8;
                if !blocked.contains(x_u8) && !path_mask.contains(x_u8) {
                    v_nbrs.push(x_u8);
                }
            }
            if u_nbrs.is_empty() || v_nbrs.is_empty() {
                continue;
            }
            let u = u_nbrs[rng.gen_range_u32(u_nbrs.len() as u32)];
            let v = v_nbrs[rng.gen_range_u32(v_nbrs.len() as u32)];
            if u == v || adj[u as usize].contains(v) {
                continue;
            }
            let e_au = ordered(a, u);
            let e_bv = ordered(b, v);
            let e_ab = ordered(a, b);
            let e_uv = ordered(u, v);
            if count_of(&counts, e_au) != 1
                || count_of(&counts, e_bv) != 1
                || count_of(&counts, e_ab) != 0
                || count_of(&counts, e_uv) != 0
            {
                continue;
            }
            if !dist_at_least_7_without(&mut adj, a, u, b, v) {
                continue;
            }
            remove_edge(&mut counts, e_au);
            remove_edge(&mut counts, e_bv);
            set_count(&mut counts, e_ab, 1);
            set_count(&mut counts, e_uv, 1);
            unlink(&mut adj, a, u);
            unlink(&mut adj, b, v);
            link(&mut adj, a, b);
            link(&mut adj, u, v);
            protected.bitor_assign(path_mask);
            protected.insert(u);
            protected.insert(v);
            blocked.bitor_assign(path_mask);
            blocked.insert(u);
            blocked.insert(v);
            injected = true;
            break;
        }
        if !injected {
            break;
        }
    }
    let mut out = Vec::with_capacity(edges.len());
    for (edge, c) in counts {
        out.extend(std::iter::repeat_n(edge, c as usize));
    }
    out
}

/// Inject `Poisson(lam_triangles)` triangles into a 3-regular host via `inject_matched_cycles`.
pub fn inject_matched_triangles(
    edges: &[(u8, u8)],
    k: usize,
    lam_triangles: f64,
    rng: &mut XofRng,
) -> Vec<(u8, u8)> {
    let n_tri = rng.sample_poisson(lam_triangles);
    inject_matched_triangles_count(edges, k, n_tri, rng)
}

/// Inject `target_triangles` triangles via `inject_matched_cycles(r = 3)`.
pub fn inject_matched_triangles_count(
    edges: &[(u8, u8)],
    k: usize,
    target_triangles: usize,
    rng: &mut XofRng,
) -> Vec<(u8, u8)> {
    let mut protected = BitSet256::ZERO;
    inject_matched_cycles(edges, k, 3, target_triangles, &mut protected, rng)
}

/// `2` when a parallel edge is present, otherwise the shortest simple cycle (`3..=k`, or `k + 1`).
pub fn host_min_cycle_len(edges: &[(u8, u8)], k: usize) -> usize {
    assert!(k <= 255);
    let mut adj = vec![BitSet256::ZERO; k];
    for &(u, v) in edges {
        if u == v {
            return 1;
        }
        if adj[u as usize].contains(v) {
            return 2;
        }
        adj[u as usize].insert(v);
        adj[v as usize].insert(u);
    }
    let mut best = k + 1;
    for start in 0..k {
        let mut dist = vec![u16::MAX; k];
        let mut parent = vec![usize::MAX; k];
        dist[start] = 0;
        let mut queue = Vec::with_capacity(k);
        queue.push(start);
        let mut head = 0;
        while head < queue.len() {
            let u = queue[head];
            head += 1;
            if dist[u] as usize >= best {
                continue;
            }
            let mut bits = adj[u];
            while let Some(v) = bits.pop_lsb() {
                if dist[v] == u16::MAX {
                    dist[v] = dist[u] + 1;
                    parent[v] = u;
                    queue.push(v);
                } else if parent[u] != v {
                    best = best.min(dist[u] as usize + dist[v] as usize + 1);
                }
            }
        }
    }
    best
}

fn sample_block_host(
    k: usize,
    p: usize,
    min_host_girth: usize,
    lambdas: &[f64; 6],
    block: usize,
    host_master_seed: &[u8; 32],
) -> (Vec<(u8, u8)>, InjectionCounts) {
    assert!((6..=8).contains(&min_host_girth));
    let mut block_rng = XofRng::new_indexed(
        b"Isograph Host Block v3\x00",
        host_master_seed,
        block as u32,
    );
    let mut host = None;
    let max_steps = if k <= 128 { 2_400 } else { 4_800 };
    for _ in 0..16 {
        let mut edges = sample_cubic_host(k, &mut block_rng);
        if (6..=8).contains(&min_host_girth) {
            match repair_host_girth(&edges, k, min_host_girth, &mut block_rng, max_steps) {
                Some(repaired) => edges = repaired,
                None => continue,
            }
        }
        let mut protected = BitSet256::ZERO;
        let mut stats = InjectionCounts::default();
        let doubles = block_rng.sample_poisson(lambdas[0]);
        stats.requested[0] = doubles;
        if doubles > 0 {
            edges = inject_matched_double_edges(&edges, k, doubles, &mut protected, &mut block_rng);
        }
        stats.realized[0] = protected.count_ones() as usize / 4;
        for r in 3..=7 {
            let count = block_rng.sample_poisson(lambdas[r - 2]);
            stats.requested[r - 2] = count;
            let before = protected.count_ones();
            if count > 0 {
                edges = inject_matched_cycles(&edges, k, r, count, &mut protected, &mut block_rng);
                stats.realized[r - 2] = (protected.count_ones() - before) as usize / (r + 2);
            }
        }
        if is_connected_nonbipartite(&edges, k) {
            host = Some((edges, stats));
            break;
        }
    }
    let (edges, stats) =
        host.unwrap_or_else(|| panic!("block {block}: no connected non-bipartite host at k={k}"));
    assert_eq!(edges.len(), p);
    (edges, stats)
}

/// Balanced `(3, c)`-biregular graph with `l` planted cubic blocks.
pub fn sample_planted_graph(
    n: usize,
    m: usize,
    k: usize,
    l: usize,
    min_host_girth: usize,
    rng: &mut XofRng,
) -> PlantedGraph {
    assert!((6..=8).contains(&min_host_girth));
    assert!(
        (3..=crate::wire::MAX_COLUMNS).contains(&n)
            && m <= 4 * crate::wire::MAX_COLUMNS
            && (1..=16320).contains(&l)
            && k <= 255
            && l * k < m
            && 3 * k / 2 <= n
    );
    assert!((6..=255).contains(&k) && k.is_multiple_of(2));
    let total_edges = 3 * m;
    let base_c = total_edges / n;
    let extra = total_edges % n;
    let mut rem_deg = vec![base_c as u32; n];
    let mut columns: Vec<u32> = (0..n as u32).collect();
    for i in 0..extra {
        let j = i + rng.gen_range_u32((n - i) as u32);
        columns.swap(i, j);
        rem_deg[columns[i] as usize] += 1;
    }

    let mut weights = Fenwick::new(n);
    for (col, &deg) in rem_deg.iter().enumerate() {
        if deg >= 2 {
            weights.add(col, deg as i32);
        }
    }

    let mut h_cols = Zeroizing::new(vec![[0u32; 3]; m]);
    let mut v_rows: Vec<Vec<u32>> = Vec::with_capacity(l);
    let p = 3 * k / 2;
    let c_avg = (3.0 * m as f64) / (n as f64);
    let mut lambdas = [0.0f64; 6];
    for r in 2..=7 {
        lambdas[r - 2] =
            (k as f64) * 2.0f64.powi(r as i32) * (c_avg - 2.0).max(0.0) / (2.0 * m as f64);
    }

    // Place planted blocks at random rows so a stable sort of identical triples
    // does not keep every planted row before every background row.
    let mut row_perm = Zeroizing::new((0..m).collect::<Vec<usize>>());
    for i in (1..m).rev() {
        let j = rng.gen_range_u32((i + 1) as u32);
        row_perm.swap(i, j);
    }

    // Column supports are drawn sequentially. Each host is then sampled from its own
    // indexed stream so a later parallel scheduler cannot change the bytes.
    let mut chosen_cols = Zeroizing::new(Vec::<Vec<u32>>::with_capacity(l));
    for block in 0..l {
        let mut chosen = Vec::with_capacity(p);
        for _ in 0..p {
            let total = weights.total();
            assert!(total > 0, "column degree budget exhausted at block {block}");
            let col = weights.find(rng.gen_range_u32(total) as u32);
            let weight = if rem_deg[col] >= 2 { rem_deg[col] } else { 0 };
            weights.add(col, -(weight as i32));
            chosen.push(col as u32);
        }
        for &col in &chosen {
            let col = col as usize;
            rem_deg[col] -= 2;
            let restored = if rem_deg[col] >= 2 { rem_deg[col] } else { 0 };
            if restored != 0 {
                weights.add(col, restored as i32);
            }
        }
        chosen_cols.push(chosen);
    }
    let mut host_master_seed = Zeroizing::new([0u8; 32]);
    rng.fill_bytes(&mut *host_master_seed);

    #[cfg(not(miri))]
    let blocks = (0..l).into_par_iter();
    #[cfg(miri)]
    let blocks = 0..l;
    let hosts: Vec<_> = blocks
        .map(|block| sample_block_host(k, p, min_host_girth, &lambdas, block, &host_master_seed))
        .collect();
    let mut injections = Vec::with_capacity(l);
    for (block, (chosen, (edges, stats))) in chosen_cols.iter().zip(hosts).enumerate() {
        let edges = Zeroizing::new(edges);
        injections.push(stats);
        let row0 = block * k;
        assert_eq!(edges.len(), p);
        let mut fill = vec![0u8; k];
        for (&(a, b), &col) in edges.iter().zip(chosen) {
            let a = a as usize;
            let b = b as usize;
            let row_a = row_perm[row0 + a];
            let row_b = row_perm[row0 + b];
            h_cols[row_a][fill[a] as usize] = col;
            fill[a] += 1;
            h_cols[row_b][fill[b] as usize] = col;
            fill[b] += 1;
        }
        assert!(fill.iter().all(|&count| count == 3));
        v_rows.push(
            (0..k)
                .map(|offset| row_perm[row0 + offset] as u32)
                .collect::<Vec<_>>(),
        );
    }

    let bg = m - l * k;
    let mut stubs = Zeroizing::new(Vec::with_capacity(bg * 3));
    for (col, &deg) in rem_deg.iter().enumerate() {
        stubs.extend(std::iter::repeat_n(col as u32, deg as usize));
    }
    assert_eq!(stubs.len(), bg * 3);
    for i in (1..stubs.len()).rev() {
        let j = rng.gen_range_u32((i + 1) as u32);
        stubs.swap(i, j);
    }
    let (rows, remainder) = stubs.as_chunks::<3>();
    assert!(remainder.is_empty());
    let mut bg_rows = Zeroizing::new(rows.to_vec());
    repair_background_duplicates(&mut bg_rows, rng);
    for (row, triple) in bg_rows.iter().copied().enumerate() {
        h_cols[row_perm[l * k + row]] = triple;
    }

    for row in h_cols.iter_mut() {
        row.sort_unstable();
    }
    let mut order = Zeroizing::new((0..m).collect::<Vec<usize>>());
    order.sort_by(|&left, &right| h_cols[left].cmp(&h_cols[right]));
    let mut inverse = Zeroizing::new(vec![0u32; m]);
    for (new_index, &old) in order.iter().enumerate() {
        inverse[old] = new_index as u32;
    }
    let h_cols: Vec<[u32; 3]> = order.iter().map(|&index| h_cols[index]).collect();
    for block in &mut v_rows {
        for row in block.iter_mut() {
            *row = inverse[*row as usize];
        }
        block.sort_unstable();
    }
    PlantedGraph {
        injections,
        n,
        m,
        k,
        l,
        h_cols,
        v_rows,
    }
}

struct Fenwick {
    n: usize,
    bit: Vec<u32>,
}

impl Fenwick {
    fn new(n: usize) -> Self {
        Self {
            n,
            bit: vec![0; n + 1],
        }
    }

    fn add(&mut self, mut index: usize, delta: i32) {
        index += 1;
        while index <= self.n {
            self.bit[index] = self.bit[index].wrapping_add(delta as u32);
            index += index & index.wrapping_neg();
        }
    }

    fn total(&self) -> u32 {
        self.prefix(self.n)
    }

    fn prefix(&self, mut index: usize) -> u32 {
        let mut sum = 0u32;
        while index > 0 {
            sum += self.bit[index];
            index &= index - 1;
        }
        sum
    }

    /// Smallest index whose prefix sum is strictly greater than `target` (`target < total`).
    fn find(&self, target: u32) -> usize {
        let mut rank = target + 1;
        let mut idx = 0usize;
        let mut step = self.n.next_power_of_two();
        while step > 0 {
            let next = idx + step;
            if next <= self.n && self.bit[next] < rank {
                idx = next;
                rank -= self.bit[next];
            }
            step >>= 1;
        }
        idx
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct BitSet256([u64; 4]);

impl BitSet256 {
    pub const ZERO: Self = Self([0; 4]);

    #[inline(always)]
    fn bit(v: u8) -> Self {
        let mut words = [0u64; 4];
        words[(v >> 6) as usize] = 1u64 << (v & 63);
        Self(words)
    }

    #[inline(always)]
    fn contains(self, v: u8) -> bool {
        self.0[(v >> 6) as usize] & (1u64 << (v & 63)) != 0
    }

    #[inline(always)]
    fn insert(&mut self, v: u8) {
        self.0[(v >> 6) as usize] |= 1u64 << (v & 63);
    }

    #[inline(always)]
    fn remove(&mut self, v: u8) {
        self.0[(v >> 6) as usize] &= !(1u64 << (v & 63));
    }

    #[inline(always)]
    fn bitor_assign(&mut self, other: Self) {
        self.0[0] |= other.0[0];
        self.0[1] |= other.0[1];
        self.0[2] |= other.0[2];
        self.0[3] |= other.0[3];
    }

    #[inline(always)]
    fn and_not_assign(&mut self, other: Self) {
        self.0[0] &= !other.0[0];
        self.0[1] &= !other.0[1];
        self.0[2] &= !other.0[2];
        self.0[3] &= !other.0[3];
    }

    #[inline(always)]
    fn intersects(self, other: Self) -> bool {
        ((self.0[0] & other.0[0])
            | (self.0[1] & other.0[1])
            | (self.0[2] & other.0[2])
            | (self.0[3] & other.0[3]))
            != 0
    }

    #[inline(always)]
    fn count_ones(self) -> u32 {
        self.0[0].count_ones()
            + self.0[1].count_ones()
            + self.0[2].count_ones()
            + self.0[3].count_ones()
    }

    #[inline(always)]
    fn common_ones(self, other: Self) -> u32 {
        (self.0[0] & other.0[0]).count_ones()
            + (self.0[1] & other.0[1]).count_ones()
            + (self.0[2] & other.0[2]).count_ones()
            + (self.0[3] & other.0[3]).count_ones()
    }

    #[inline(always)]
    fn pop_lsb(&mut self) -> Option<usize> {
        for (word_idx, word) in self.0.iter_mut().enumerate() {
            if *word != 0 {
                let tz = word.trailing_zeros() as usize;
                *word &= *word - 1;
                return Some(word_idx * 64 + tz);
            }
        }
        None
    }
}

fn ordered(u: u8, v: u8) -> (u8, u8) {
    if u < v {
        (u, v)
    } else {
        (v, u)
    }
}

fn linked(adj: &[BitSet256], u: u8, v: u8) -> bool {
    adj[u as usize].contains(v)
}

fn link(adj: &mut [BitSet256], u: u8, v: u8) {
    adj[u as usize].insert(v);
    adj[v as usize].insert(u);
}

fn unlink(adj: &mut [BitSet256], u: u8, v: u8) {
    adj[u as usize].remove(v);
    adj[v as usize].remove(u);
}

fn triangle_count(edges: &[(u8, u8)], adj: &[BitSet256]) -> u32 {
    edges
        .iter()
        .map(|&(u, v)| adj[u as usize].common_ones(adj[v as usize]))
        .sum::<u32>()
        / 3
}

fn ball_mask(adj: &[BitSet256], start: u8, exclude: u8, radius: usize) -> BitSet256 {
    let exclude_bit = BitSet256::bit(exclude);
    let mut reached = BitSet256::bit(start);
    let mut frontier = reached;
    for _ in 0..radius {
        let mut next = BitSet256::ZERO;
        let mut bits = frontier;
        while let Some(node) = bits.pop_lsb() {
            next.bitor_assign(adj[node]);
        }
        next.and_not_assign(reached);
        next.and_not_assign(exclude_bit);
        frontier = next;
        reached.bitor_assign(frontier);
    }
    reached
}

fn is_short(adj: &[BitSet256], u: u8, v: u8, left_r: usize, right_r: usize) -> bool {
    ball_mask(adj, u, v, left_r).intersects(ball_mask(adj, v, u, right_r))
}

fn pick_short_edge(
    edges: &[(u8, u8)],
    adj: &[BitSet256],
    left_r: usize,
    right_r: usize,
    rng: &mut XofRng,
) -> Option<usize> {
    let mut bad = [0u16; 384];
    let mut count = 0usize;
    for (index, &(u, v)) in edges.iter().enumerate() {
        if is_short(adj, u, v, left_r, right_r) {
            bad[count] = index as u16;
            count += 1;
        }
    }
    if count == 0 {
        None
    } else {
        Some(bad[rng.gen_range_u32(count as u32)] as usize)
    }
}

fn four_distinct(a: u8, b: u8, c: u8, d: u8) -> bool {
    let mut verts = [a, b, c, d];
    verts.sort_unstable();
    verts.windows(2).all(|pair| pair[0] != pair[1])
}

fn count_of(counts: &[((u8, u8), u8)], edge: (u8, u8)) -> u8 {
    counts
        .iter()
        .find(|(key, _)| *key == edge)
        .map_or(0, |(_, count)| *count)
}

fn remove_edge(counts: &mut Vec<((u8, u8), u8)>, edge: (u8, u8)) {
    let index = counts
        .iter()
        .position(|(key, _)| *key == edge)
        .expect("edge to remove");
    counts.swap_remove(index);
}

fn set_count(counts: &mut Vec<((u8, u8), u8)>, edge: (u8, u8), count: u8) {
    if let Some((_, slot)) = counts.iter_mut().find(|(key, _)| *key == edge) {
        *slot = count;
    } else {
        counts.push((edge, count));
    }
}

fn repair_background_duplicates(rows: &mut [[u32; 3]], rng: &mut XofRng) {
    let row_count = rows.len();
    for row in 0..row_count {
        let mut guard = 0u32;
        while !distinct_row(rows[row]) {
            guard += 1;
            assert!(
                guard < 20_000,
                "background duplicate repair stalled on row {row}"
            );
            let dup_idx = first_duplicate(rows[row]);
            let duplicated = rows[row][dup_idx];
            for _ in 0..500 {
                let other = rng.gen_range_u32(row_count as u32);
                if other == row {
                    continue;
                }
                let slot = rng.gen_range_u32(3);
                let replacement = rows[other][slot];
                if !rows[row].contains(&replacement) && !rows[other].contains(&duplicated) {
                    rows[row][dup_idx] = replacement;
                    rows[other][slot] = duplicated;
                    break;
                }
            }
        }
    }
}

fn distinct_row(row: [u32; 3]) -> bool {
    row[0] != row[1] && row[0] != row[2] && row[1] != row[2]
}

fn first_duplicate(row: [u32; 3]) -> usize {
    if row[1] == row[0] {
        1
    } else {
        2
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{K, L, M, N};
    use std::time::Instant;

    fn rng(seed: u8) -> XofRng {
        XofRng::new(b"graphs", &[seed; 32])
    }

    fn prism(shift: u8) -> Vec<(u8, u8)> {
        let mut edges = vec![
            (shift, shift + 1),
            (shift + 1, shift + 2),
            (shift, shift + 2),
        ];
        edges.extend([
            (shift + 3, shift + 4),
            (shift + 4, shift + 5),
            (shift + 3, shift + 5),
        ]);
        edges.extend([
            (shift, shift + 3),
            (shift + 1, shift + 4),
            (shift + 2, shift + 5),
        ]);
        edges
    }

    fn k33() -> Vec<(u8, u8)> {
        let mut edges = Vec::new();
        for left in 0..3u8 {
            for right in 3..6u8 {
                edges.push((left, right));
            }
        }
        edges
    }

    fn assert_cubic(edges: &[(u8, u8)], k: usize) {
        let mut degree = vec![0u8; k];
        for &(u, v) in edges {
            assert!(u != v && (u as usize) < k && (v as usize) < k);
            degree[u as usize] += 1;
            degree[v as usize] += 1;
        }
        assert!(degree.iter().all(|&value| value == 3));
        assert_eq!(edges.len(), 3 * k / 2);
    }

    #[test]
    fn connectivity_guard_rejects_bipartite_and_disconnected_hosts() {
        assert!(!is_connected_nonbipartite(&k33(), 6));
        assert_eq!(host_min_cycle_len(&k33(), 6), 4);
        let mut disconnected = prism(0);
        disconnected.extend(prism(6));
        assert!(!is_connected_nonbipartite(&disconnected, 12));
        let connected = prism(0);
        assert!(is_connected_nonbipartite(&connected, 6));
        assert_eq!(host_min_cycle_len(&connected, 6), 3);
    }

    #[test]
    fn fenwick_find_matches_a_linear_prefix_scan() {
        let weights = [1u32, 0, 3, 2, 0, 4, 1];
        let mut tree = Fenwick::new(weights.len());
        for (index, weight) in weights.iter().enumerate() {
            tree.add(index, *weight as i32);
        }
        let total: u32 = weights.iter().sum();
        assert_eq!(tree.total(), total);
        for target in 0..total {
            let mut acc = 0u32;
            let mut expect = 0usize;
            for (index, weight) in weights.iter().enumerate() {
                acc += weight;
                if acc > target {
                    expect = index;
                    break;
                }
            }
            assert_eq!(tree.find(target), expect, "target {target}");
        }
    }

    #[test]
    fn cubic_sampler_is_regular_and_repair_meets_girth() {
        for k in [6usize, 24, 32, 88] {
            let host = sample_cubic_host(k, &mut rng(k as u8));
            assert_cubic(&host, k);
            assert!(host_min_cycle_len(&host, k) >= 3);
        }
        let tangled = sample_cubic_host(32, &mut rng(9));
        assert!(repair_host_girth(&tangled, 32, 8, &mut rng(9), 0).is_none());
        for (girth, seed) in [(6usize, 1u8), (7, 2), (8, 3), (8, 4)] {
            let mut stream = rng(seed);
            let host = sample_cubic_host(88, &mut stream);
            let repaired =
                repair_host_girth(&host, 88, girth, &mut stream, 2400).expect("girth repair");
            assert_cubic(&repaired, 88);
            assert!(host_min_cycle_len(&repaired, 88) >= girth);
        }
        let mut stream196 = rng(196);
        let host196 = sample_cubic_host(196, &mut stream196);
        let repaired196 =
            repair_host_girth(&host196, 196, 8, &mut stream196, 4800).expect("k=196 girth 8");
        assert_cubic(&repaired196, 196);
        assert!(host_min_cycle_len(&repaired196, 196) >= 8);
    }

    #[test]
    fn exhausted_double_switch_leaves_host_unchanged() {
        let mut stream = rng(12);
        let host = sample_cubic_host(24, &mut stream);
        let mut protected = BitSet256::ZERO;
        let mut after = inject_matched_double_edges(&host, 24, 1, &mut protected, &mut stream);
        let mut before = host;
        before.sort_unstable();
        after.sort_unstable();
        assert_eq!(before, after);
        assert_eq!(protected.count_ones(), 0);
    }

    #[test]
    fn matched_doubles_preserve_degree_and_edge_count() {
        let mut stream = rng(12);
        let host = sample_cubic_host(112, &mut stream);
        let mut protected = BitSet256::ZERO;
        let doubled = inject_matched_double_edges(&host, 112, 1, &mut protected, &mut stream);
        assert_eq!(doubled.len(), host.len());
        assert_cubic(&doubled, 112);
        assert_eq!(host_min_cycle_len(&doubled, 112), 2);
    }

    fn assert_planted(graph: &PlantedGraph) {
        assert_eq!(graph.h_cols.len(), graph.m);
        assert_eq!(graph.v_rows.len(), graph.l);
        let base = 3 * graph.m / graph.n;
        let extra = 3 * graph.m % graph.n;
        let mut degree = vec![0u32; graph.n];
        for (index, row) in graph.h_cols.iter().enumerate() {
            assert!(row[0] < row[1] && row[1] < row[2] && (row[2] as usize) < graph.n);
            if index + 1 < graph.h_cols.len() {
                assert!(row <= &graph.h_cols[index + 1]);
            }
            for &col in row {
                degree[col as usize] += 1;
            }
        }
        assert_eq!(
            degree
                .iter()
                .filter(|&&value| value == base as u32 + 1)
                .count(),
            extra
        );
        assert!(degree
            .iter()
            .all(|&value| value == base as u32 || value == base as u32 + 1));

        let mut seen_rows = vec![false; graph.m];
        for block in &graph.v_rows {
            assert_eq!(block.len(), graph.k);
            let mut local = vec![u8::MAX; graph.m];
            for (vertex, &row) in block.iter().enumerate() {
                assert!(!seen_rows[row as usize]);
                seen_rows[row as usize] = true;
                local[row as usize] = vertex as u8;
            }
            let mut endpoints: Vec<(u32, u8, u8)> = Vec::new();
            let mut columns = Vec::new();
            for &row in block {
                for &col in &graph.h_cols[row as usize] {
                    columns.push(col);
                }
            }
            columns.sort_unstable();
            let mut cursor = 0;
            while cursor < columns.len() {
                let col = columns[cursor];
                let end = columns[cursor..]
                    .iter()
                    .position(|&value| value != col)
                    .map_or(columns.len(), |offset| cursor + offset);
                assert_eq!(end - cursor, 2, "column {col} should meet the block twice");
                let mut verts = [0u8; 2];
                let mut slot = 0;
                for &row in block {
                    if graph.h_cols[row as usize].contains(&col) {
                        verts[slot] = local[row as usize];
                        slot += 1;
                    }
                }
                assert_eq!(slot, 2);
                assert_ne!(verts[0], verts[1]);
                endpoints.push((col, verts[0], verts[1]));
                cursor = end;
            }
            assert_eq!(endpoints.len(), 3 * graph.k / 2);
            let edges: Vec<(u8, u8)> = endpoints.iter().map(|&(_, a, b)| ordered(a, b)).collect();
            assert!(is_connected_nonbipartite(&edges, graph.k));
        }
    }

    #[test]
    #[cfg(not(miri))]
    fn thread_count_preserves_graph() {
        let run = |threads| {
            rayon::ThreadPoolBuilder::new()
                .num_threads(threads)
                .build()
                .unwrap()
                .install(|| sample_planted_graph(600, 2400, 24, 40, 6, &mut rng(20)))
        };
        let a = run(1);
        let b = run(4);
        assert_eq!(a.h_cols, b.h_cols);
        assert_eq!(a.v_rows, b.v_rows);
        assert_eq!(a.injections, b.injections);
        for stats in &a.injections {
            for i in 0..6 {
                assert!(stats.realized[i] <= stats.requested[i]);
            }
        }
    }

    #[test]
    fn small_planted_graph_has_balanced_degrees_and_even_blocks() {
        let graph = sample_planted_graph(600, 2_400, 24, 40, 6, &mut rng(20));
        assert_planted(&graph);
    }

    #[test]
    fn hardened_planted_graph_meets_preset_invariants() {
        let started = Instant::now();
        let graph = sample_planted_graph(N, M, K, L, 8, &mut rng(21));
        let elapsed = started.elapsed();
        assert_eq!((graph.n, graph.m, graph.k, graph.l), (N, M, K, L));
        assert_planted(&graph);
        assert!(graph.v_rows.iter().all(|block| {
            let edges = block_edges(&graph, block);
            edges.len() == 3 * K / 2 && is_connected_nonbipartite(&edges, K)
        }));
        eprintln!("sample_planted_graph hardened g8: {elapsed:?}");
    }

    #[test]
    fn static_planted_graph_meets_preset_invariants() {
        let params = crate::Preset::Static.params();
        let started = Instant::now();
        let graph = sample_planted_graph(params.n, params.m, params.k, params.l, 8, &mut rng(22));
        let elapsed = started.elapsed();
        assert_eq!(
            (graph.n, graph.m, graph.k, graph.l),
            (params.n, params.m, params.k, params.l)
        );
        assert_planted(&graph);
        let mut degree = vec![0u32; graph.n];
        for row in &graph.h_cols {
            for &col in row {
                degree[col as usize] += 1;
            }
        }
        assert!(degree.iter().all(|&value| value == 12));
        let mut even_blocks = 0usize;
        for block in &graph.v_rows {
            assert!(block.windows(2).all(|pair| pair[0] < pair[1]));
            let edges = block_edges(&graph, block);
            assert_eq!(edges.len(), 3 * params.k / 2);
            assert!(is_connected_nonbipartite(&edges, params.k));
            even_blocks += 1;
        }
        assert_eq!(even_blocks, params.l);
        eprintln!("sample_planted_graph static g8: {elapsed:?}");
    }

    #[test]
    fn inject_matched_triangles_adds_exact_triangles_without_parallel_edges() {
        let mut r = rng(77);
        let k = 112usize;
        let raw = sample_cubic_host(k, &mut r);
        let g8 = repair_host_girth(&raw, k, 8, &mut r, 2_400).expect("girth-8 host");
        let mut protected = BitSet256::ZERO;
        let with_dbl = inject_matched_double_edges(&g8, k, 1, &mut protected, &mut r);
        let with_tri = inject_matched_cycles(&with_dbl, k, 3, 2, &mut protected, &mut r);
        assert_eq!(with_tri.len(), 3 * k / 2);
        let mut deg = vec![0usize; k];
        let mut adj = [BitSet256::ZERO; 256];
        let mut parallel = 0usize;
        for &(u, v) in &with_tri {
            assert_ne!(u, v);
            deg[u as usize] += 1;
            deg[v as usize] += 1;
            if adj[u as usize].contains(v) {
                parallel += 1;
            } else {
                link(&mut adj, u, v);
            }
        }
        assert!(deg.iter().all(|&d| d == 3));
        assert_eq!(parallel, 1);
        let mut simple_edges = Vec::new();
        for &(u, v) in &with_tri {
            if !simple_edges.contains(&ordered(u, v)) {
                simple_edges.push(ordered(u, v));
            }
        }
        assert_eq!(triangle_count(&simple_edges, &adj), 2);
    }

    #[test]
    fn post_injection_histogram() {
        // Count undirected simple cycles by minimum vertex, retaining edge
        // identities so a parallel pair counts once as a length-two cycle.
        fn visit(
            adj: &[Vec<(usize, usize)>],
            root: usize,
            u: usize,
            last: usize,
            path: &mut Vec<usize>,
            counts: &mut [usize; 6],
        ) {
            for &(v, id) in &adj[u] {
                if id == last {
                    continue;
                }
                if v == root {
                    counts[path.len() - 2] += 1;
                } else if v > root && path.len() < 7 && !path.contains(&v) {
                    path.push(v);
                    visit(adj, root, v, id, path, counts);
                    path.pop();
                }
            }
        }
        let k = 196;
        let mut random = rng(88);
        let raw = sample_cubic_host(k, &mut random);
        let mut edges = repair_host_girth(&raw, k, 8, &mut random, 4800).unwrap();
        let mut protected = BitSet256::ZERO;
        for r in 2..=7 {
            edges = if r == 2 {
                inject_matched_double_edges(&edges, k, 1, &mut protected, &mut random)
            } else {
                inject_matched_cycles(&edges, k, r, 1, &mut protected, &mut random)
            };
            let mut adj = vec![vec![]; k];
            for (id, &(u, v)) in edges.iter().enumerate() {
                adj[u as usize].push((v as usize, id));
                adj[v as usize].push((u as usize, id));
            }
            let mut counts = [0; 6];
            for i in 0..k {
                visit(&adj, i, i, usize::MAX, &mut vec![i], &mut counts);
            }
            assert_eq!(
                counts,
                std::array::from_fn(|i| if i + 2 <= r { 2 } else { 0 })
            );
        }
    }

    #[test]
    fn inject_matched_cycles_r3_to_r7_preserve_degrees_and_inject_exact_cycles() {
        let mut r = rng(88);
        let k = 112usize;
        let raw = sample_cubic_host(k, &mut r);
        let g8 = repair_host_girth(&raw, k, 8, &mut r, 2_400).expect("girth-8 host");
        assert!(host_min_cycle_len(&g8, k) >= 8);
        for cycle_len in 3..=7usize {
            let mut protected = BitSet256::ZERO;
            let injected = inject_matched_cycles(&g8, k, cycle_len, 1, &mut protected, &mut r);
            assert_cubic(&injected, k);
            assert_eq!(host_min_cycle_len(&injected, k), cycle_len);
        }
    }

    fn block_edges(graph: &PlantedGraph, block: &[u32]) -> Vec<(u8, u8)> {
        let mut local = vec![u8::MAX; graph.m];
        for (vertex, &row) in block.iter().enumerate() {
            local[row as usize] = vertex as u8;
        }
        let mut columns: Vec<u32> = block
            .iter()
            .flat_map(|&row| graph.h_cols[row as usize])
            .collect();
        columns.sort_unstable();
        let mut edges = Vec::new();
        let mut cursor = 0;
        while cursor < columns.len() {
            let col = columns[cursor];
            let end = columns[cursor..]
                .iter()
                .position(|&value| value != col)
                .map_or(columns.len(), |offset| cursor + offset);
            assert_eq!(end - cursor, 2);
            let mut verts = [0u8; 2];
            let mut slot = 0;
            for &row in block {
                if graph.h_cols[row as usize].contains(&col) {
                    verts[slot] = local[row as usize];
                    slot += 1;
                }
            }
            edges.push(ordered(verts[0], verts[1]));
            cursor = end;
        }
        edges
    }
}
