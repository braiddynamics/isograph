"""Blue Team vs. Red Team v2 experiment runner for Isograph."""

import time
import numpy as np

from isograph.archive.pke_gf256 import decrypt, encrypt, keygen
from isograph.diagnostics import run_red_team_v2
from isograph.diagnostics.metrics import folded_auroc
from isograph.diagnostics.telemetry import create_run_id, default_log_path, log_experiment


def _fmt_eff(val: float) -> str:
    eff = folded_auroc(val)
    flag = "*" if eff >= 0.58 else " "
    return f"{eff:.3f}{flag}"


def run_regime(
    title: str,
    run_id: str,
    log_path: str,
    n: int,
    m: int,
    d: int,
    k: int,
    L: int,
    nsym: int,
    noise_rate: float,
    trials: int = 20,
) -> None:
    print(f"\n{'=' * 106}")
    print(title)
    print(
        f"Params: n={n}, m={m} (m/n={m/n:.1f}x), d={d}, k={k}, L={L} "
        f"({L-nsym}B+{nsym}B RS), noise={noise_rate:.3f}"
    )
    print(f"{'=' * 106}")
    header = (
        f"{'Mode':<20} | {'Dec%':>4} | {'Phi_K':>6} | {'Hashi (top/blk)':>19} | "
        f"{'C4':>6} | {'C6':>6} | {'Hol4 (p/bg)':>17} | {'Hol6 (p/bg)':>17} | {'MaxEff':>6}"
    )
    print(header)
    print("-" * len(header))

    msg = (b"SpectralHorizon_PureCombinatorialPKE_" * 4)[: L - nsym]
    modes = ["null_control", "matched_even_cover", "bethe_triple", "matched_bethe_triple"]
    params = {
        "n": n,
        "m": m,
        "d": d,
        "k": k,
        "L": L,
        "nsym": nsym,
        "noise_rate": noise_rate,
        "trials": trials,
    }

    for mode in modes:
        t0 = time.time()
        pk, sk = keygen(n=n, m=m, d=d, k=k, L=L, mode=mode, seed=1337)
        t_kg = time.time() - t0

        if mode == "null_control":
            dec_str = "N/A"
            blue_team = {"status": "null_control"}
        else:
            rng = np.random.default_rng(999)
            passes, total_errs = 0, 0
            for _ in range(trials):
                ct = encrypt(msg, pk, nsym=nsym, noise_rate=noise_rate, rng=rng)
                rec, n_err = decrypt(ct, sk, nsym=nsym)
                if rec == msg:
                    passes += 1
                    total_errs += n_err
            dec_pct = 100.0 * passes / trials
            avg_errs = total_errs / passes if passes > 0 else float("nan")
            dec_str = f"{dec_pct:.0f}%"
            blue_team = {
                "passes": passes,
                "trials": trials,
                "dec_pct": dec_pct,
                "avg_rs_err": avg_errs,
            }

        t1 = time.time()
        rt = run_red_team_v2(pk, sk, noise_rate=noise_rate)
        t_rt = time.time() - t1

        hashi_str = f"{_fmt_eff(rt['auroc_nb_all'])} ({rt['nb_top']:.2f}/{rt['nb_bulk']:.2f})"
        hol4_str = f"{_fmt_eff(rt['auroc_hol4'])} ({rt['hol4_mean_planted']:.1f}/{rt['hol4_mean_bg']:.1f})"
        hol6_str = f"{_fmt_eff(rt['auroc_hol6'])} ({rt['hol6_mean_planted']:.1f}/{rt['hol6_mean_bg']:.1f})"
        max_flag = "*" if rt["max_eff_auroc"] >= 0.58 else " "
        max_str = f"{rt['max_eff_auroc']:.3f}{max_flag}"

        print(
            f"{mode:<20} | {dec_str:>4} | {_fmt_eff(rt['auroc_phi_all']):>6} | "
            f"{hashi_str:>19} | {_fmt_eff(rt['auroc_c4']):>6} | "
            f"{_fmt_eff(rt['auroc_c6']):>6} | {hol4_str:>17} | {hol6_str:>17} | {max_str:>6}"
        )

        log_experiment(
            {
                "run_id": run_id,
                "regime": title,
                "mode": mode,
                "params": params,
                "timing_sec": {"keygen": round(t_kg, 4), "redteam": round(t_rt, 4)},
                "blue_team": blue_team,
                "red_team": rt,
            },
            log_path=log_path,
        )


if __name__ == "__main__":
    run_id = create_run_id()
    log_path = default_log_path()
    run_regime(
        title="REGIME A: Below Hashimoto Horizon (m = 2n, d = 3, c = 6)",
        run_id=run_id,
        log_path=log_path,
        n=256,
        m=512,
        d=3,
        k=16,
        L=16,
        nsym=8,
        noise_rate=0.008,
        trials=20,
    )
    run_regime(
        title="REGIME B: Above Hashimoto Horizon (m = 4n, d = 3, c = 12)",
        run_id=run_id,
        log_path=log_path,
        n=256,
        m=1024,
        d=3,
        k=16,
        L=16,
        nsym=8,
        noise_rate=0.008,
        trials=20,
    )
    run_regime(
        title="REGIME C: Deep Bethe Expander (m = 8n, d = 3, c = 24)",
        run_id=run_id,
        log_path=log_path,
        n=256,
        m=2048,
        d=3,
        k=16,
        L=16,
        nsym=8,
        noise_rate=0.008,
        trials=20,
    )
    print(f"\nTelemetry logged to {log_path} (run_id={run_id})")
