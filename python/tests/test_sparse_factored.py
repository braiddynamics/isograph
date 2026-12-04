from collections import deque

import numpy as np
import pytest

from isograph import HARDENED_NOISE_RATE, RMRSCodec, decrypt_gf2, encrypt_gf2, keygen_gf2
from isograph.audit.dumer_isd import dumer_isd_bitops
from isograph.audit.peeling_isd import kikuchi_nc_work, peeling_isd_bitops
from isograph.audit.sizing import projected_ber
from isograph.graphs import repair_host_girth, sample_d_regular_host
from isograph.pke_gf2 import HARDENED_DIMENSIONS, compile_sender_cache, expand_R1_sparse, solve_underdetermined_gf2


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


@pytest.mark.parametrize("t", (6, 40001))
def test_sparse_expansion_is_reproducible_and_distinct(t):
    seed = bytes(range(32))
    cols = expand_R1_sparse(seed, 40, t)
    assert np.array_equal(cols, expand_R1_sparse(seed, 40, t))
    assert cols.max() < t
    assert np.all(np.diff(np.sort(cols, axis=1), axis=1) > 0)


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
    n, m, _, k, _ = HARDENED_DIMENSIONS
    codec = RMRSCodec(40, 7)
    assert codec.failure_probability(projected_ber(k, HARDENED_NOISE_RATE)) < 2**-40
    work = dumer_isd_bitops(m, n + 128, round(m * HARDENED_NOISE_RATE), gauss_model="amortized")
    assert work["log2_bitops"] >= 128
