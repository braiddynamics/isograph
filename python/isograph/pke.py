"""Experimental binary (GF(2)) Bethe-style combinatorial PKE."""

from hashlib import shake_256
import math
from struct import iter_unpack
from time import perf_counter
from typing import Protocol

import numpy as np

from .codecs.golay import decode_payload, encode_payload
from .graphs import (
    fill_background_stubs,
    init_column_budget,
    inject_matched_cycles,
    inject_matched_double_edges,
    is_connected_nonbipartite,
    minimum_background_rows,
    repair_host_girth,
    repair_host_girth6,
    sample_d_regular_host,
    sample_poisson_knuth,
)

FRONTIER_DIMENSIONS = (28_230, 112_920, 3, 64, 1280)
HARDENED_DIMENSIONS = (46_382, 185_528, 3, 112, 1_408)
STATIC_DIMENSIONS = (59_032, 236_128, 3, 112, 1_792)
STATIC256_DIMENSIONS = (221_366, 885_464, 3, 196, 3_840)
HARDENED_NOISE_WEIGHT = 302
STATIC_NOISE_WEIGHT = 338
STATIC256_NOISE_WEIGHT = 682
HARDENED_HOST_GIRTH = 8


class PayloadCodec(Protocol):
    @property
    def nsym(self) -> int: ...

    def encode(self, payload: bytes) -> np.ndarray: ...

    def decode(self, bits: np.ndarray) -> tuple[bytes | None, int]: ...


def _minimize_host_cycles(
    edges: list[tuple[int, int]],
    k: int,
    rng: np.random.Generator,
    steps: int = 2000,
) -> list[tuple[int, int]]:
    """Run additional double-edge swaps to minimize 3-cycles + 4-cycles in a k-node host."""
    B = np.zeros((k, k), dtype=np.int32)
    for u, v in edges:
        B[u, v] = 1
        B[v, u] = 1

    def _cycle_score(mat: np.ndarray) -> int:
        m2 = mat @ mat
        c3 = int(np.trace(m2 @ mat)) // 6
        np.fill_diagonal(m2, 0)
        c4 = int(np.sum(m2 * (m2 - 1))) // 4
        return c3 + c4

    cur_edges = list(edges)
    edge_set = set(cur_edges)
    num_edges = len(cur_edges)
    cur_score = _cycle_score(B)

    for _ in range(steps):
        if cur_score == 0:
            break
        i = int(rng.integers(0, num_edges))
        j = int(rng.integers(0, num_edges))
        if i == j:
            continue
        u1, v1 = cur_edges[i]
        u2, v2 = cur_edges[j]
        if len({u1, v1, u2, v2}) < 4:
            continue
        e1 = (u1, v2) if u1 < v2 else (v2, u1)
        e2 = (u2, v1) if u2 < v1 else (v1, u2)
        if e1 in edge_set or e2 in edge_set:
            continue

        B[u1, v1] = B[v1, u1] = 0
        B[u2, v2] = B[v2, u2] = 0
        B[u1, v2] = B[v2, u1] = 1
        B[u2, v1] = B[v1, u2] = 1
        new_score = _cycle_score(B)
        if new_score <= cur_score:
            edge_set.remove((u1, v1))
            edge_set.remove((u2, v2))
            edge_set.add(e1)
            edge_set.add(e2)
            cur_edges[i] = e1
            cur_edges[j] = e2
            cur_score = new_score
        else:
            B[u1, v2] = B[v2, u1] = 0
            B[u2, v1] = B[v1, u2] = 0
            B[u1, v1] = B[v1, u1] = 1
            B[u2, v2] = B[v2, u2] = 1

    return cur_edges


def gf2_inv(M: np.ndarray) -> np.ndarray | None:
    """Invert a square matrix over GF(2), returning None when it is singular."""
    if M.ndim != 2 or M.shape[0] != M.shape[1]:
        raise ValueError("Expected a square matrix")
    size = M.shape[0]
    reduced, pivots = _gf2_rref(M, np.eye(size, dtype=np.uint8))
    return reduced[:, size:] if len(pivots) == size else None


def _gf2_rref(M: np.ndarray, target: np.ndarray) -> tuple[np.ndarray, list[int]]:
    rows, cols = M.shape
    augmented = np.column_stack((M, target)).astype(np.uint8) & 1
    packed = np.packbits(augmented, axis=1, bitorder="little")
    packed = np.pad(packed, ((0, 0), (0, -packed.shape[1] % 8)))
    words = packed.view("<u8")
    pivots = []
    for col in range(cols):
        row = len(pivots)
        if row == rows:
            break
        word, offset = divmod(col, 64)
        mask = np.uint64(1) << np.uint64(offset)
        candidates = np.flatnonzero(words[row:, word] & mask)
        if not candidates.size:
            continue
        pivot = row + candidates[0]
        words[[row, pivot]] = words[[pivot, row]]
        affected = np.flatnonzero(words[:, word] & mask)
        words[affected[affected != row], word:] ^= words[row, word:]
        pivots.append(col)
    return np.unpackbits(packed, axis=1, bitorder="little", count=augmented.shape[1]), pivots


def solve_underdetermined_gf2(M: np.ndarray, target: np.ndarray, rng: np.random.Generator) -> np.ndarray | None:
    """Sample uniformly from the solutions of a full-row-rank binary system."""
    if M.ndim != 2 or target.ndim != 2 or M.shape[0] != target.shape[0] or M.shape[0] >= M.shape[1]:
        raise ValueError("Expected an underdetermined matrix and compatible right-hand sides")
    reduced, pivots = _gf2_rref(M, target)
    rows, cols = M.shape
    if len(pivots) != rows:
        return None
    free = np.setdiff1d(np.arange(cols), pivots)
    solution = np.empty((cols, target.shape[1]), dtype=np.uint8)
    solution[free] = rng.integers(0, 2, size=(len(free), target.shape[1]), dtype=np.uint8)
    solution[pivots] = ((reduced[:, free].astype(float) @ solution[free]).astype(np.int64) & 1) ^ reduced[:, cols:]
    assert np.array_equal((M.astype(float) @ solution).astype(np.int64) & 1, target)
    return solution


def expand_R(seed_bytes: bytes, m: int, L: int) -> np.ndarray:
    """Expand a public 32-byte seed into row-major binary coefficients."""
    if len(seed_bytes) != 32:
        raise ValueError("R seed must be 32 bytes")
    stream = shake_256(b"Isograph GF2 R v1\x00" + seed_bytes)
    packed = np.frombuffer(stream.digest((m * L + 7) // 8), dtype=np.uint8)
    return np.unpackbits(packed, count=m * L).reshape(m, L)


def public_injection_gf2(pk: dict) -> np.ndarray:
    """Materialize the effective injection matrix for public-key analysis."""
    if pk.get("injection_mode") == "sparse_factored":
        return compile_sender_cache(pk)
    if pk["U"] is not None:
        return pk["U"]
    return (expand_R(pk["r_seed"], pk["m"], pk["L"]) @ pk["W_inv"]) & 1


def expand_R1_sparse(seed_bytes: bytes, m: int, t: int, d1: int = 30) -> tuple[np.ndarray, np.ndarray]:
    """Expand variable-parity row supports (weight in `{d1-1, d1}`) matching Rust `R1Cursor`."""
    supports, lengths, _, _ = _expand_R1_with_sizes(seed_bytes, m, t, d1)
    return supports, lengths


def _expand_R1_with_sizes(
    seed_bytes: bytes, m: int, t: int, d1: int
) -> tuple[np.ndarray, np.ndarray, int, int]:
    if len(seed_bytes) != 32 or not (m >= 0 and 2 <= d1 <= t <= 65536):
        raise ValueError("Expected a 32-byte seed and 2 <= d1 <= t <= 65536")
    stream = shake_256(b"Isograph GF2 R1 v2\x00" + seed_bytes)
    limit = 65536 // t * t
    expected_draws = m * (
        1.0
        + math.fsum(65536 * t / (limit * (t - slot)) for slot in range(d1 - 1))
        + 0.5 * (65536 * t / (limit * (t - (d1 - 1))))
    )
    stop = max(2, 2 * math.ceil(expected_draws + 8 * math.sqrt(max(expected_draws, 1.0))))
    generated = stop
    consumed = 0
    draws = iter_unpack("<H", stream.digest(stop))

    def _next_u16() -> int:
        nonlocal draws, stop, generated, consumed
        draw = next(draws, None)
        if draw is None:
            draws = iter_unpack("<H", stream.digest(2 * stop)[stop:])
            stop *= 2
            generated += stop
            draw = next(draws)
        consumed += 2
        return draw[0]

    supports = np.zeros((m, d1), dtype=np.uint16)
    lengths = np.empty(m, dtype=np.uint8)
    for row_idx in range(m):
        row = supports[row_idx]
        seen = set()
        for slot in range(d1 - 1):
            while True:
                value = _next_u16()
                col = value % t
                if value < limit and col not in seen:
                    seen.add(col)
                    row[slot] = col
                    break
        coin = _next_u16()
        if coin & 1:
            while True:
                value = _next_u16()
                col = value % t
                if value < limit and col not in seen:
                    seen.add(col)
                    row[d1 - 1] = col
                    break
            lengths[row_idx] = d1
        else:
            lengths[row_idx] = d1 - 1
    return supports, lengths, consumed, generated


class SenderCache(np.ndarray):
    """Read-only matrix carrying the originating public-key digest."""
    digest: bytes


def _cache_digest(pk):
    from .wire import serialize_public_key
    if pk["d1"] in (30, 38, 46) and np.all(np.lexsort(pk["H_cols"].T[::-1]) == np.arange(pk["m"])):
        return shake_256(serialize_public_key(pk)).digest(32)
    # Experimental non-wire parameter sets.
    h = shake_256(repr((pk["n"], pk["m"], pk["L"], pk["d1"])).encode())
    for part in (pk["r_seed"], pk["P_tilde"].tobytes(), pk["H_cols"].tobytes()):
        h.update(part)
    return h.digest(32)


def compile_sender_cache(pk: dict) -> np.ndarray:
    """Build the payload injection matrix for a trusted cache of this public key."""
    if pk.get("injection_mode") != "sparse_factored":
        raise ValueError("Sender caching requires a sparse-factored key")
    factor = pk["P_tilde"]
    cols, lengths = expand_R1_sparse(pk["r_seed"], pk["m"], factor.shape[0], pk["d1"])
    d1 = cols.shape[1]
    result = factor[cols[:, 0]].copy()
    for slot in range(1, d1 - 1):
        result ^= factor[cols[:, slot]]
    extra = lengths == d1
    if np.any(extra):
        result[extra] ^= factor[cols[extra, -1]]
    cache = np.frombuffer(result.tobytes(), dtype=np.uint8).reshape(result.shape).view(SenderCache)
    cache.digest = _cache_digest(pk)
    return cache


def keygen_gf2(
    n: int,
    m: int,
    d: int,
    k: int,
    L: int,
    mode: str = "bethe_gf2",
    min_host_girth: int = 3,
    seed: int = 42,
    compress_u: bool = True,
    *, batch_host_sampling: bool = False, injection_mode: str | None = None,
    G_ecc: np.ndarray | None = None, canonical_sort_h: bool = False, d1: int = 30,
    match_triangles: bool = True,
    injection_counts: list | None = None,
) -> tuple[dict, dict]:
    """Generate binary GF(2) public/secret keypair with L planted vantage points."""
    if not 0 < k <= 255 or min_host_girth not in (3, 5, 6, 7, 8):
        raise ValueError("Unsupported host size or girth")
    assert L * k < m, "Need room for background rows."
    injection = ("compressed" if compress_u else "dense") if injection_mode is None else injection_mode
    if injection not in ("dense", "compressed", "sparse_factored"):
        raise ValueError("Unknown injection mode")
    if injection == "sparse_factored" and (
        mode == "null_control" or G_ecc is None or G_ecc.ndim != 2
        or G_ecc.shape[0] != L or G_ecc.shape[1] not in (128, 256)
        or np.any((G_ecc != 0) & (G_ecc != 1)) or not 2 <= d1 <= 2 * L <= 65536
    ):
        raise ValueError("Sparse-factored injection requires planted checks, a binary L-by-128/256 generator, and valid d1")
    if mode in ("bethe_gf2", "matched_bethe_gf2") and m - L * k < minimum_background_rows(n, m, d):
        raise ValueError("Not enough background rows to absorb odd column degrees and repair stubs")
    preset_id = {(46382, 185528, 1408): 1, (59032, 236128, 1792): 2,
                 (221366, 885464, 3840): 3}.get((n, m, L))
    rng = np.random.default_rng([seed, preset_id] if preset_id else seed)
    rem_deg = init_column_budget(n, m, d, rng)
    perm_rows = rng.permutation(m)
    V_rows = np.array([perm_rows[i * k : (i + 1) * k] for i in range(L)], dtype=np.int32)

    H_cols = np.zeros((m, d), dtype=np.int32)
    H_vals = np.zeros((m, d), dtype=np.uint8)

    if mode == "null_control":
        fill_background_stubs(perm_rows, rem_deg, d, rng, H_cols, H_vals)
        H_vals.fill(1)
    elif mode in ("bethe_gf2", "matched_bethe_gf2"):
        bg_rows = perm_rows[L * k :]
        c_avg = (m * d) / n
        lambdas = [
            k * ((d - 1) ** r) * max(0.0, c_avg - 2.0) / (2.0 * m)
            for r in range(2, 8)
        ]
        p = (k * d) // 2
        # At k=6, preferring the fewest triangles strongly favors bipartite K(3,3).
        host_tries = 1 if k == 6 and d == 3 else 8

        for i in range(L):
            S = V_rows[i]
            eligible = np.where(rem_deg >= 2)[0]
            if len(eligible) < p:
                raise ValueError("Insufficient column degree budget for bethe_gf2.")
            probs = rem_deg[eligible].astype(np.float64)
            probs /= probs.sum()
            chosen_cols = rng.choice(eligible, size=p, replace=False, p=probs)
            rem_deg[chosen_cols] -= 2

            for _ in range(16):
                reg_edges = sample_d_regular_host(k, d, rng, tries=host_tries, batch_proposals=batch_host_sampling)
                if min_host_girth == 6:
                    reg_edges = repair_host_girth6(reg_edges, k, rng)
                elif min_host_girth in (7, 8):
                    try:
                        max_steps = 2400 if k <= 128 else 4800
                        reg_edges = repair_host_girth(reg_edges, k, min_host_girth, rng, max_steps=max_steps)
                    except RuntimeError:
                        continue
                elif min_host_girth >= 5:
                    reg_edges = _minimize_host_cycles(reg_edges, k, rng)
                if mode == "matched_bethe_gf2":
                    requested, realized = [0]*6, [0]*6
                    protected: set[int] = set()
                    t_dbl = sample_poisson_knuth(lambdas[0], rng)
                    requested[0] = t_dbl
                    if t_dbl > 0:
                        reg_edges = inject_matched_double_edges(
                            reg_edges, k, t_dbl, rng, protected=protected
                        )
                    realized[0] = len(protected) // 4
                    if match_triangles:
                        for r in range(3, 8):
                            n_cyc = sample_poisson_knuth(lambdas[r - 2], rng)
                            requested[r-2] = n_cyc
                            before = len(protected)
                            if n_cyc > 0:
                                reg_edges = inject_matched_cycles(
                                    reg_edges, k, r, n_cyc, protected, rng
                                )
                            realized[r-2] = (len(protected) - before) // (r+2)
                if is_connected_nonbipartite(reg_edges, k):
                    if mode == "matched_bethe_gf2" and injection_counts is not None:
                        injection_counts.append((tuple(requested), tuple(realized)))
                    break
            else:
                raise RuntimeError(f"Block {i}: no connected non-bipartite host at k={k} after 16 attempts")

            row_fill = [0] * k
            for edge_idx, (a, b) in enumerate(reg_edges):
                col = int(chosen_cols[edge_idx])
                H_cols[S[a], row_fill[a]] = col
                H_vals[S[a], row_fill[a]] = 1
                row_fill[a] += 1
                H_cols[S[b], row_fill[b]] = col
                H_vals[S[b], row_fill[b]] = 1
                row_fill[b] += 1

        fill_background_stubs(bg_rows, rem_deg, d, rng, H_cols, H_vals)
        H_vals.fill(1)
    else:
        raise ValueError(f"Unknown GF(2) mode: {mode}")

    H_cols = np.sort(H_cols, axis=1)
    if canonical_sort_h:
        order = np.lexsort(H_cols.T[::-1])
        inverse = np.empty_like(order)
        inverse[order] = np.arange(m)
        H_cols = H_cols[order]
        V_rows = inverse[V_rows].astype(np.int32)

    pk = {"H_cols": H_cols, "U": None, "n": n, "m": m, "d": d, "L": L}
    sk = {"V_rows": V_rows, "n": n, "m": m, "d": d, "k": k, "L": L}
    if mode == "null_control":
        pk["U"] = rng.integers(0, 2, size=(m, L), dtype=np.uint8)
        return pk, sk

    for rows in V_rows:
        column_counts = np.bincount(H_cols[rows].ravel(), minlength=n)
        assert not np.any(column_counts & 1), "V @ H != 0 (mod 2)"

    if injection == "sparse_factored":
        t = 2 * L
        for _ in range(16):
            r_seed = rng.bytes(32)
            cols, lengths = expand_R1_sparse(r_seed, m, t, d1)
            restricted = np.zeros((L, t), dtype=np.uint8)
            np.bitwise_xor.at(restricted, (np.arange(L)[:, None], cols[V_rows, :-1].reshape(L, -1)), 1)
            v_extra = lengths[V_rows] == d1
            if np.any(v_extra):
                blk_idx, _ = np.nonzero(v_extra)
                np.bitwise_xor.at(restricted, (blk_idx, cols[V_rows[v_extra], -1]), 1)
            factor = solve_underdetermined_gf2(restricted, G_ecc, rng)
            if factor is not None:
                pk.update(injection_mode=injection, r_seed=r_seed, P_tilde=factor, d1=d1)
                return pk, sk
        raise RuntimeError("Sparse factor did not have full projected row rank after 16 seeds")

    identity = np.eye(L, dtype=np.uint8)
    if injection == "compressed":
        while True:
            r_seed = rng.bytes(32)
            R = expand_R(r_seed, m, L)
            W = np.bitwise_xor.reduce(R[V_rows], axis=1)
            W_inv = gf2_inv(W)
            if W_inv is not None:
                break
        pk.update(r_seed=r_seed, W_inv=W_inv)
        # V(R W_inv) = (V R) W_inv. Check the exact identity with the smaller product.
        # Binary dot products have integer sums that are exactly represented in float64.
        product = (W.astype(np.float64) @ W_inv.astype(np.float64)).astype(np.int64)
        assert np.array_equal(product & 1, identity), "V @ U != I (mod 2)"
    else:
        U = rng.integers(0, 2, size=(m, L), dtype=np.uint8)
        U[V_rows[:, 0]] ^= np.bitwise_xor.reduce(U[V_rows], axis=1) ^ identity
        assert np.array_equal(np.bitwise_xor.reduce(U[V_rows], axis=1), identity)
        pk["U"] = U
    return pk, sk


def keygen_frontier_gf2(seed: int) -> tuple[dict, dict]:
    """Generate the matched, compressed girth-six research baseline."""
    return keygen_gf2(*FRONTIER_DIMENSIONS, mode="matched_bethe_gf2", min_host_girth=6,
                      seed=seed, compress_u=True, batch_host_sampling=True)


def keygen_hardened_gf2(seed: int = 101) -> tuple[dict, dict]:
    """Generate the sorted sparse-factored research preset selected by the sizing proxies."""
    from .codecs.rm_rs import RMRSCodec

    return keygen_gf2(*HARDENED_DIMENSIONS, mode="matched_bethe_gf2", min_host_girth=HARDENED_HOST_GIRTH,
                      seed=seed, batch_host_sampling=True, injection_mode="sparse_factored",
                      G_ecc=RMRSCodec(44, 7).generator_matrix(), canonical_sort_h=True)


def encrypt_gf2(
    msg_bytes: bytes,
    pk: dict,
    nsym: int,
    noise_rate: float,
    rng: np.random.Generator,
    *, codec: PayloadCodec | None = None, sender_cache: np.ndarray | None = None,
) -> np.ndarray:
    """Encrypt a coded payload, using Golay–Reed–Solomon by default."""
    n, m, L = pk["n"], pk["m"], pk["L"]
    sparse = pk.get("injection_mode") == "sparse_factored"
    if sparse:
        payload_bits = int(pk["P_tilde"].shape[1])
        expected_bytes = payload_bits // 8
        if len(msg_bytes) != expected_bytes:
            raise ValueError(f"Expected a {expected_bytes}-byte payload for sparse-factored injection")
        M = np.unpackbits(np.frombuffer(msg_bytes, dtype=np.uint8))
        if sender_cache is not None and getattr(sender_cache, "digest", None) != _cache_digest(pk):
            raise ValueError("Invalid sparse-factored sender cache binding")
        if sender_cache is not None and (sender_cache.shape != (m, payload_bits) or sender_cache.dtype != np.uint8):
            raise ValueError("Invalid sparse-factored sender cache layout")
    else:
        if sender_cache is not None:
            raise ValueError("Sender caching requires a sparse-factored key")
        M = encode_payload(msg_bytes, nsym) if codec is None else codec.encode(msg_bytes)
        if M.size != L:
            raise ValueError(f"Encoded payload has {M.size} bits, expected {L}")
    x = rng.integers(0, 2, size=n, dtype=np.uint8)
    Hx = (x[pk["H_cols"]].sum(axis=1) & 1).astype(np.uint8)
    if sparse:
        if sender_cache is not None:
            UM = (sender_cache @ M) & 1
        else:
            factor = pk["P_tilde"]
            y = (factor @ M) & 1
            cols, lengths = expand_R1_sparse(pk["r_seed"], m, factor.shape[0], pk["d1"])
            UM = np.bitwise_xor.reduce(y[cols[:, :-1]], axis=1)
            extra = lengths == cols.shape[1]
            if np.any(extra):
                UM[extra] ^= y[cols[extra, -1]]
    elif pk["U"] is None:
        transformed = (pk["W_inv"] @ M) & 1
        UM = (expand_R(pk["r_seed"], m, L) @ transformed) & 1
    else:
        UM = (pk["U"] @ M) & 1
    if isinstance(noise_rate, (int, np.integer)):
        e = np.zeros(m, dtype=np.uint8)
        if noise_rate > 0:
            e[rng.choice(m, size=int(noise_rate), replace=False)] = 1
    else:
        e = (rng.random(m) < noise_rate).astype(np.uint8)
    return (Hx ^ UM ^ e).astype(np.uint8)


def encrypt_seeded_gf2(
    msg_bytes: bytes,
    pk: dict,
    noise_weight: int,
    seed: bytes,
    *, sender_cache: np.ndarray | None = None,
) -> bytes:
    """Deterministic SHAKE-256 sparse-factored encryption matching Rust `pke::encrypt_seeded`."""
    if len(seed) != 32:
        raise ValueError("Expected a 32-byte seed")
    n, m = pk["n"], pk["m"]
    if not (0 <= noise_weight <= m):
        raise ValueError("Expected 0 <= noise_weight <= m")
    factor = pk["P_tilde"]
    payload_bits = int(factor.shape[1])
    if len(msg_bytes) != payload_bits // 8:
        raise ValueError(f"Expected a {payload_bits // 8}-byte payload")
    M = np.unpackbits(np.frombuffer(msg_bytes, dtype=np.uint8))
    x_bytes = (n + 7) // 8
    raw = shake_256(b"Isograph Encrypt v2\x00" + seed).digest(x_bytes + 24 * noise_weight)
    x = np.unpackbits(np.frombuffer(raw[:x_bytes], dtype=np.uint8), bitorder="little")[:n]
    errors = np.zeros(m, dtype=np.uint8)
    if noise_weight > 0:
        pos = [0] * noise_weight
        cursor = x_bytes
        for i in range(noise_weight - 1, -1, -1):
            u192 = int.from_bytes(raw[cursor : cursor + 24], "little")
            cursor += 24
            cand = i + ((u192 * (m - i)) >> 192)
            pos[i] = i if cand in pos[i + 1 :] else cand
        errors[pos] = 1
    hx = (x[pk["H_cols"]].sum(axis=1) & 1).astype(np.uint8)
    if sender_cache is not None:
        if getattr(sender_cache, "digest", None) != _cache_digest(pk):
            raise ValueError("Invalid sender cache binding")
        um = (sender_cache @ M) & 1
    else:
        y = (factor @ M) & 1
        cols, lengths = expand_R1_sparse(pk["r_seed"], m, factor.shape[0], pk["d1"])
        um = np.bitwise_xor.reduce(y[cols[:, :-1]], axis=1)
        extra = lengths == cols.shape[1]
        if np.any(extra):
            um[extra] ^= y[cols[extra, -1]]
    syndrome = (hx ^ um ^ errors).astype(np.uint8)
    return np.packbits(syndrome, bitorder="little").tobytes()


def decrypt_gf2(
    ct: np.ndarray, sk: dict, nsym: int, expected_bits: np.ndarray | None = None,
    *, codec: PayloadCodec | None = None,
) -> tuple[bytes | None, int] | tuple[bytes | None, int, float]:
    """Decrypt by projection, optionally reporting the known-payload raw BER."""
    raw_bits = np.bitwise_xor.reduce(ct[sk["V_rows"]], axis=1)
    decoded, corrections = decode_payload(raw_bits, nsym) if codec is None else codec.decode(raw_bits)
    if expected_bits is None:
        return decoded, corrections
    if expected_bits.shape != raw_bits.shape:
        raise ValueError("Expected bits must match the projected ciphertext shape")
    return decoded, corrections, float(np.mean(raw_bits != expected_bits))


def exercise_pke_gf2(
    codec: PayloadCodec, pk: dict, sk: dict, projected_p: float,
    rng: np.random.Generator, trials: int,
) -> dict:
    """Measure round trips at a crossover rate chosen by the projected BSC model."""
    if trials < 1 or not 0 <= projected_p < 0.5:
        raise ValueError("Expected positive trials and a projected BER in [0, 0.5)")
    eta = -0.5 * math.expm1(math.log1p(-2 * projected_p) / sk["k"])
    decrypt_times = []
    encrypt_times = []
    passes = 0
    rates = []
    for _ in range(trials):
        payload = rng.bytes(16)
        expected = codec.encode(payload)
        start = perf_counter()
        ct = encrypt_gf2(payload, pk, codec.nsym, eta, rng, codec=codec)
        encrypt_times.append(perf_counter() - start)
        start = perf_counter()
        decoded, _, ber = decrypt_gf2(ct, sk, codec.nsym, expected_bits=expected, codec=codec)
        decrypt_times.append(perf_counter() - start)
        rates.append(ber)
        passes += decoded == payload
    return {"passes": passes, "trials": trials, "noise_rate": eta, "ber": float(np.mean(rates)),
            "encrypt_max_seconds": max(encrypt_times), "decrypt_max_seconds": max(decrypt_times)}
