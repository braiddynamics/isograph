"""Compare three sparse complexes with their degree-matched null graphs."""

import numpy as np

from isograph.archive.complexes import audit_complex, hypergraph_product_complex, mix_columns, partition_cycle_complex
from isograph.diagnostics.metrics import folded_auroc
from isograph.diagnostics.telemetry import create_run_id, default_log_path, log_experiment

SCORES = ("auroc_phi_all", "auroc_nb_all", "auroc_c4", "auroc_c6", "auroc_c8_resid", "auroc_kik2_all")


def main() -> None:
    seed = 407
    rng = np.random.default_rng(seed)
    run_id = create_run_id()
    print("Sparse-sparse complex audit | one key per construction, matched row and column degrees")
    print("AUROCs score the union of four seeded secret checks and are folded around 0.5.")
    print("Hashimoto selects eigenvalues by real part; gaps are adjacent among the 40 leading centered singular values.")
    V, H = partition_cycle_complex(rng)
    V_hgp, H_hgp = hypergraph_product_complex(rng)
    cases = (("Partition-cycle", V, H), ("Permuted HGP", V_hgp, H_hgp),
             ("Column-mixed HGP", V_hgp, mix_columns(H_hgp, rng)))
    hgp_checks = None
    for name, checks, public in cases:
        row = audit_complex(name, checks, public, rng, selected_checks=hgp_checks)
        if name == "Permuted HGP":
            hgp_checks = row["selected_checks"]
        log_experiment({"run_id": run_id, "regime": "Sparse-sparse complex audit", "seed": seed, **row})
        print(f"\n{name} | H={row['m']}x{row['n']} rank {row['rank_h']} | V checks={row['r']} rank {row['rank_v']}"
              f" | gamma={row['check_incidence']} | k={row['check_weights']} | VH=0")
        print(f"Row degrees min/mean/max={row['row_degrees']} | column degrees={row['col_degrees']}"
              f" | labeled positive rows={row['positive_rows']}")
        print(f"{'Graph':<14} {'Phi':>6} {'Hashi':>6} {'C4':>6} {'C6':>6} {'C8res':>6} {'Kik2':>6}"
              f" {'Gap ratio':>10} {'Near ties':>10} {'Num. ties':>10}")
        for variant in ("planted", "null_control"):
            scores = row[variant]
            values = [f"{folded_auroc(scores[metric]):.3f}" if scores.get(metric) is not None else "-" for metric in SCORES]
            print(f"{variant:<14} " + " ".join(f"{value:>6}" for value in values)
                  + f" {scores['mean_gap_ratio']:10.3f} {scores['near_duplicate_gaps']:10}"
                    f" {scores['numerical_tie_gaps']:10}", flush=True)
    print(f"\nTelemetry logged to {default_log_path()} (run_id={run_id})")


if __name__ == "__main__":
    main()
