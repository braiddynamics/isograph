import numpy as np
import pytest
from scipy.sparse import csr_matrix

from isograph.sizing.dumer import calibrate_dumer_isd, gallager_max_ber
from isograph.diagnostics.metrics import compute_auroc, folded_auroc, tail_precision
from isograph.diagnostics.motifs import _exact_simple_6cycles_per_row, motif_counts
from isograph.diagnostics.cycles import nb_1hop_cycle_attack
from isograph.diagnostics.global_audit import (
    exact_biregular_hashimoto_traces,
    factorization_cryptanalysis,
    gilbert_varshamov_weight,
    two_sample_distinguisher_stats,
)


def test_auc_inversion_ties_and_tail_precision():
    labels = np.array([0, 0, 1, 1])
    scores = np.arange(4)
    assert compute_auroc(scores, labels) == 1
    assert folded_auroc(compute_auroc(-scores, labels)) == 1
    assert compute_auroc(np.ones(4), labels) == 0.5
    assert tail_precision(scores, labels, frac=0.5) == 1
    assert tail_precision(np.ones(4), labels, frac=0.5) == 0


def test_exact_cycles_in_k33():
    A = csr_matrix(np.ones((3, 3)))
    M = csr_matrix(np.full((3, 3), 3.0) - np.eye(3) * 3)
    Q = M.copy()
    Q.data -= 1
    c4, _, c6 = motif_counts(A)
    assert np.array_equal(c4, [6, 6, 6])
    # K3,3 has (3! * 3!)/6 = 6 simple 6-cycles, each through all rows.
    assert np.array_equal(_exact_simple_6cycles_per_row(A, M, Q), [6, 6, 6])
    assert np.array_equal(c6, [6, 6, 6])


def test_labeled_pair_cycle_metrics_on_synthetic_cycles():
    edges = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 6), (6, 3), (0, 3)]
    A = csr_matrix((np.ones(2 * len(edges)), (np.ravel(edges), np.repeat(np.arange(len(edges)), 2))),
                   shape=(8, len(edges)))
    blocks = np.array([[0, 1, 2, 7], [3, 4, 5, 6]])
    audit = nb_1hop_cycle_attack(A, blocks, sample_anchors=8, rng=np.random.default_rng(101))
    assert audit["positive_pairs"] == 14
    assert audit["pairs"] == 16
    assert audit["nb6_mean_pos"] == pytest.approx(6 / 14)
    assert audit["nb8_mean_pos"] == pytest.approx(8 / 14)
    assert audit["nb6_mean_bg"] == audit["nb8_mean_bg"] == audit["nb10_mean_pos"] == 0


@pytest.mark.parametrize("model", ("naive", "amortized"))
def test_dumer_calibration_and_gallager_bound(model):
    assert len(calibrate_dumer_isd(model)) == 3
    assert 0.19 < gallager_max_ber(1024, 128, 40) < 0.20


def test_exact_biregular_hashimoto_traces_on_k33():
    A = csr_matrix(np.ones((3, 3), dtype=np.int64))
    res = exact_biregular_hashimoto_traces(A, d=3, c=3, max_r=3, compute_spectrum=False)
    assert res["cycles"]["C4_exact"] == 9
    assert res["cycles"]["C6_exact"] == 6
    assert res["tr_B"]["4"] == 72
    assert res["tr_B"]["6"] == 72


def test_factorization_cryptanalysis_and_two_sample_stats():
    assert 10 < gilbert_varshamov_weight(2816, 128) < 25
    st = two_sample_distinguisher_stats([10.0, 11.0, 12.0], [10.0, 11.0, 12.0])
    assert st["auroc"] == pytest.approx(0.5)
    assert not st["statistically_detectable"]
    fc = factorization_cryptanalysis("Test", 46_382, 185_528, 1_408, 112, 128, n_trials=1)
    assert fc["p_tilde_alone"]["information_theoretically_flooded"] is True
    assert fc["p_tilde_alone"]["log2_ambient_coset_at_wM"] > 2000.0
