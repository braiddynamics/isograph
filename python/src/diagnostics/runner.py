"""Red Team v2 orchestrator combining spectral, motif, and ISD audits."""

import numpy as np

from ..graphs import build_biadjacency
from .holonomy import holonomy_attack
from ..sizing.baselines import isd_audit
from .metrics import folded_auroc
from .motifs import motif_attack
from .spectral import hashimoto_attack, laplacian_phi_attack


def run_red_team_v2(pk: dict, sk: dict, noise_rate: float) -> dict:
    """Execute full Red Team v2 attack suite against a public key."""
    n, m, d, L, k = pk["n"], pk["m"], pk["d"], pk["L"], sk["k"]
    c_avg = (m * d) / n
    A = build_biadjacency(pk["H_cols"], n)

    planted_mask = np.zeros(m, dtype=np.int32)
    planted_mask[sk["V_rows"].ravel()] = 1
    first_vantage = np.zeros(m, dtype=np.int32)
    first_vantage[sk["V_rows"][0]] = 1

    res = {}
    res.update(laplacian_phi_attack(A, planted_mask, first_vantage, d=d, c_avg=c_avg))
    res.update(hashimoto_attack(A, planted_mask, first_vantage, d=d, c_avg=c_avg))
    res.update(motif_attack(A, planted_mask))
    res.update(holonomy_attack(pk["H_cols"], pk["H_vals"], n, planted_mask))
    res.update(isd_audit(n=n, m=m, k=k, L=L, noise_rate=noise_rate))
    auroc_keys = (
        "auroc_phi_all",
        "auroc_nb_all",
        "auroc_c4",
        "auroc_q",
        "auroc_c6",
        "auroc_hol4",
        "auroc_hol6",
        "auroc_hol_comb",
    )
    res["max_eff_auroc"] = max(folded_auroc(res[key]) for key in auroc_keys)
    return res