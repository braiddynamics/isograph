from collections import deque

import numpy as np
import pytest

from isograph import HARDENED_NOISE_WEIGHT, RMRSCodec, decrypt_gf2, encrypt_gf2, keygen_gf2
from isograph.sizing.dumer import _log_comb, dumer_isd_bitops
from isograph.sizing.peeling import kikuchi_nc_work, peeling_isd_bitops
from isograph.sizing.packing import projected_ber
from isograph.graphs import repair_host_girth, sample_d_regular_host
from isograph.pke import HARDENED_DIMENSIONS, compile_sender_cache, expand_R1_sparse, solve_underdetermined_gf2


@pytest.mark.parametrize(("k", "girth"), ((64, 7), (64, 8), (88, 7), (88, 8)))
def test_girth_repair(k, girth):
    rng = np.random.default_rng(101)
    edges = repair_host_girth(sample_d_regular_host(k, 3, rng, batch_proposals=True), k, girth, rng)
    adj = [set() for _ in range(k)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(neighbors) == 3 for neighbors in adj)
    for u, v in edges:
        pending = deque([(u, 0)])
        seen = {u}
        while pending:
            node, depth = pending.popleft()
            assert node != v
            if depth < girth - 2:
                for child in adj[node] - seen:
                    if node == u and child == v:
                        continue
                    seen.add(child)
                    pending.append((child, depth + 1))


def test_rmrs_generator_matches_payload_encoding():
    codec = RMRSCodec(40, 7)
    G = codec.generator_matrix()
    rng = np.random.default_rng(166)
    for _ in range(12):
        payload = rng.bytes(16)
        mu = np.unpackbits(np.frombuffer(payload, dtype=np.uint8))
        assert np.array_equal((G @ mu) & 1, codec.encode(payload))
    assert G is RMRSCodec(40, 6).generator_matrix()
    assert not G.flags.writeable


def test_affine_solver_with_free_columns_across_word_boundary():
    rng = np.random.default_rng(72)
    M = np.zeros((65, 130), dtype=np.uint8)
    M[:, 1:66] = np.eye(65, dtype=np.uint8)
    M[:, 66:] = rng.integers(0, 2, size=(65, 64), dtype=np.uint8)
    target = rng.integers(0, 2, size=(65, 19), dtype=np.uint8)
    for _ in range(2):
        solution = solve_underdetermined_gf2(M, target, rng)
        assert np.array_equal((M @ solution) & 1, target)
    M[1] = M[0]
    assert solve_underdetermined_gf2(M, target, rng) is None


@pytest.mark.parametrize("t", (30, 40001))
def test_sparse_expansion_is_reproducible_and_distinct(t):
    seed = bytes(range(32))
    cols, lengths = expand_R1_sparse(seed, 40, t)
    cols2, lengths2 = expand_R1_sparse(seed, 40, t)
    assert np.array_equal(cols, cols2) and np.array_equal(lengths, lengths2)
    assert cols.max() < t
    assert set(lengths.tolist()).issubset({29, 30})
    for row, length in zip(cols, lengths):
        active = row[: int(length)]
        assert np.unique(active).size == int(length)


def test_sparse_factored_canonical_round_trip_and_cache():
    codec = RMRSCodec(40, 7)
    G = codec.generator_matrix()
    pk, sk = keygen_gf2(2560, 10240, 3, 6, codec.block_bits, mode="matched_bethe_gf2",
                       injection_mode="sparse_factored", G_ecc=G, canonical_sort_h=True, seed=41,
                       batch_host_sampling=True)
    assert np.array_equal(np.lexsort(pk["H_cols"].T[::-1]), np.arange(pk["m"]))
    cache = compile_sender_cache(pk)
    assert np.array_equal(np.bitwise_xor.reduce(cache[sk["V_rows"]], axis=1), G)
    payload = b"0123456789abcdef"
    cold = encrypt_gf2(payload, pk, codec.nsym, 0.002, np.random.default_rng(42), codec=codec)
    warm = encrypt_gf2(payload, pk, codec.nsym, 0.002, np.random.default_rng(42), codec=codec, sender_cache=cache)
    with pytest.raises(ValueError, match="cache binding"):
        encrypt_gf2(payload, dict(pk, r_seed=bytes(32)), codec.nsym, 0.002,
                    np.random.default_rng(42), codec=codec, sender_cache=cache)
    assert np.array_equal(cold, warm)
    assert decrypt_gf2(warm, sk, codec.nsym, codec=codec)[0] == payload


def test_baseline_sizing_proxies():
    estimate = peeling_isd_bitops(28230, 112920, 3, 64, 1280)
    assert 104 < estimate["log2_bitops"] < 107
    assert kikuchi_nc_work(28230, 12, 64)["ell_star"] == 8


def test_sparse_factored_preset_clears_proposed_sizing_filters():
    n, m, d, k, length = HARDENED_DIMENSIONS
    assert peeling_isd_bitops(n, m, d, k, length, extra_eqs=128)["log2_bitops"] >= 140
    kikuchi = kikuchi_nc_work(n, d * m // n, k)
    assert kikuchi["ell_star"] >= 10
    assert kikuchi["log2_states"] >= 128
    assert kikuchi["branching_bulk"] is not None


def test_sparse_factored_preset_noise_meets_dfr_and_ciphertext_work_targets():
    import math
    n, m, _, k, _ = HARDENED_DIMENSIONS
    codec = RMRSCodec(44, 7)
    eta = 0.72 * HARDENED_NOISE_WEIGHT / m
    log2_dfr_tilted = (
        math.log2(codec.failure_probability(projected_ber(k, eta)))
        - (_log_comb(m, HARDENED_NOISE_WEIGHT)
           + HARDENED_NOISE_WEIGHT * math.log2(eta)
           + (m - HARDENED_NOISE_WEIGHT) * math.log2(1.0 - eta))
    )
    assert log2_dfr_tilted < -48.0
    work = dumer_isd_bitops(m, n + 128, HARDENED_NOISE_WEIGHT, gauss_model="amortized")
    assert work["log2_bitops"] >= 128
