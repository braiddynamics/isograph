"""Generate publication-grade vector figures for the Isograph manuscript.

The figures use the preset sizes, published comparison sizes, and verified
work factors and empirical results reported in the manuscript.

Usage:
    python paper/make_figures.py
"""

from __future__ import annotations

import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


REPO_ROOT = Path(__file__).resolve().parents[2]
RESULTS_DIR = REPO_ROOT / "experiments" / "results"
OUT_DIR = Path(__file__).resolve().parents[1] / "figures"


def load_v08_data() -> tuple[dict, dict]:
    """Load locked v0.8 sizing and baseline JSON artifacts."""
    sizing = json.loads((RESULTS_DIR / "sizing.json").read_text(encoding="utf-8"))["data"]
    baselines = json.loads((RESULTS_DIR / "baselines.json").read_text(encoding="utf-8"))["data"]
    return sizing, baselines


def get_locked_presets(sizing: dict) -> dict[str, dict]:
    eph = next(c for c in sizing["ephemeral_top_candidates"] if c["label"] == "Ephemeral-T48-RS44-k112")
    sta = next(c for c in sizing["static_top_candidates"] if c["label"] == "Static-T128-RS56-k112")
    s256 = sizing["static256_audit"]
    return {"ephemeral": eph, "static": sta, "static256": s256}


def get_security_matched_baselines(baselines: dict) -> dict[str, dict]:
    sec = baselines["dual_lpn"]["security_matched_baselines"]
    return {
        "ephemeral": next(b for b in sec if "Ephemeral-T48-RS44-k112" in b["name"]),
        "static": next(b for b in sec if "Static-T128-RS56-k112" in b["name"]),
        "static256": next(b for b in sec if "Static256-RS60x2-k196" in b["name"]),
    }

# Colorblind-safe Okabe-Ito palette
PALETTE = {
    "blue": "#0072B2",
    "vermilion": "#D55E00",
    "green": "#009E73",
    "purple": "#CC79A7",
    "orange": "#E69F00",
    "sky": "#56B4E9",
    "grey": "#555555",
    "dark": "#222222",
}


def configure_rc() -> None:
    plt.rcParams.update(
        {
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
            "font.family": "serif",
            "font.serif": ["DejaVu Serif", "Times New Roman", "Georgia"],
            "mathtext.fontset": "dejavuserif",
            "font.size": 9.5,
            "axes.titlesize": 10.5,
            "axes.labelsize": 10.0,
            "xtick.labelsize": 8.7,
            "ytick.labelsize": 8.7,
            "legend.fontsize": 8.3,
            "axes.linewidth": 0.8,
            "grid.linewidth": 0.5,
            "grid.alpha": 0.32,
            "savefig.bbox": "tight",
            "savefig.pad_inches": 0.06,
        }
    )


def make_fig1_size_frontier(out_path: Path, presets: dict[str, dict], sec_baselines: dict[str, dict]) -> None:
    """Figure 1: Log-log scatter of Public Key vs. Ciphertext (v0.8 vs. security-/codec-matched Dual-LPN)."""
    fig, (ax, ax5) = plt.subplots(2, 1, figsize=(7.0, 8.6), height_ratios=(1.22, 1))

    # Structured / lattice reference schemes
    structured = [
        ("ML-KEM-512\n(Module-LWE)", 0.78, 0.75, (10, -12), "left"),
        ("HQC-128\n(Quasi-cyclic code)", 2.19, 4.33, (10, -6), "left"),
        ("FrodoKEM-640\n(Unstructured LWE)", 9.39, 9.52, (10, -2), "left"),
        ("Classic McEliece 348864\n(Binary Goppa code)", 255.00, 0.09, (-10, 8), "right"),
    ]

    # Locked v0.8 presets and security-/codec-matched square 2-overlap Dual-LPN baselines
    eph = presets["ephemeral"]
    sta = presets["static"]
    s256 = presets["static256"]
    b_eph = sec_baselines["ephemeral"]
    b_sta = sec_baselines["static"]
    b_256 = sec_baselines["static256"]

    iso_eph = ("Isograph Ephemeral", eph["wires"]["pk_kib"], eph["wires"]["ct_kib"])
    iso_sta = ("Isograph Static", sta["wires"]["pk_kib"], sta["wires"]["ct_kib"])
    dl_eph = ("Dual-LPN (Ephemeral-matched)", b_eph["pk_kib"], b_eph["ct_kib"])
    dl_sta = ("Dual-LPN (Static-matched)", b_sta["pk_kib"], b_sta["ct_kib"])

    r_eph = b_eph["reduction_ratios_vs_isograph"]
    r_sta = b_sta["reduction_ratios_vs_isograph"]
    r_256 = b_256["reduction_ratios_vs_isograph"]

    # Subtle constant-(PK + CT) reference contours placed away from data labels
    pk_grid = np.logspace(-0.4, 4.1, 500)
    contour_specs = [
        (10, 1.9, 1.14, "bottom"),
        (100, 4.8, 1.12, "bottom"),
        (1000, 185.0, 0.80, "top"),
    ]
    for total_kib, lbl_x, y_mult, va_mode in contour_specs:
        ct_grid = total_kib - pk_grid
        mask = ct_grid > 0.03
        ax.plot(
            pk_grid[mask],
            ct_grid[mask],
            linestyle=":",
            linewidth=0.75,
            color="#BBBBBB",
            zorder=1,
        )
        ct_at = total_kib - lbl_x
        if ct_at > 0.05:
            ax.text(
                lbl_x,
                ct_at * y_mult,
                f"PK+CT = {total_kib} KiB",
                fontsize=7.3,
                color="#888888",
                ha="center",
                va=va_mode,
            )

    # Plot structured / lattice schemes
    ax.scatter(
        [s[1] for s in structured],
        [s[2] for s in structured],
        marker="s",
        s=58,
        facecolor="white",
        edgecolor=PALETTE["blue"],
        linewidth=1.6,
        zorder=4,
        label="Lattice / Algebraic or Quasi-Cyclic Code",
    )
    for label, x, y, offset, ha in structured:
        ax.annotate(
            label,
            xy=(x, y),
            xytext=offset,
            textcoords="offset points",
            fontsize=8.1,
            color=PALETTE["dark"],
            ha=ha,
            va="center",
        )

    # Plot security- and codec-matched Dual-LPN baselines
    ax.scatter(
        [dl_eph[1], dl_sta[1]],
        [dl_eph[2], dl_sta[2]],
        marker="^",
        s=76,
        facecolor=PALETTE["orange"],
        edgecolor=PALETTE["dark"],
        linewidth=0.9,
        zorder=5,
        label="Matched Dual-LPN (sq., 2-overlap)",
    )
    ax.annotate(
        f"Dual-LPN (Ephemeral-matched)\n{dl_eph[1]:,.1f} KiB PK / {dl_eph[2]:,.1f} KiB CT",
        xy=(dl_eph[1], dl_eph[2]),
        xytext=(3100.0, 360.0),
        textcoords="data",
        fontsize=7.6,
        color=PALETTE["dark"],
        ha="left",
        va="center",
        arrowprops=dict(arrowstyle="-", color="#777777", lw=0.75),
    )
    ax.annotate(
        f"Dual-LPN (Static-matched)\n{dl_sta[1]:,.1f} KiB PK / {dl_sta[2]:,.1f} KiB CT",
        xy=(dl_sta[1], dl_sta[2]),
        xytext=(3100.0, 2200.0),
        textcoords="data",
        fontsize=7.6,
        color=PALETTE["dark"],
        ha="left",
        va="center",
        arrowprops=dict(arrowstyle="-", color="#777777", lw=0.75),
    )

    # Plot Isograph presets
    ax.scatter(
        [iso_eph[1], iso_sta[1]],
        [iso_eph[2], iso_sta[2]],
        marker="o",
        s=82,
        facecolor=[PALETTE["vermilion"], PALETTE["green"]],
        edgecolor=PALETTE["dark"],
        linewidth=1.0,
        zorder=6,
    )
    ax.scatter(
        [], [], marker="o", s=72, facecolor=PALETTE["vermilion"],
        edgecolor=PALETTE["dark"], linewidth=1.0,
        label=r"Isograph Ephemeral ($\mathrm{DFR} < 2^{-48.34}$)",
    )
    ax.scatter(
        [], [], marker="o", s=72, facecolor=PALETTE["green"],
        edgecolor=PALETTE["dark"], linewidth=1.0,
        label=r"Isograph Static ($\mathrm{DFR} < 2^{-128.33}$)",
    )

    ax.annotate(
        f"Isograph Ephemeral\n({iso_eph[1]:.1f} KiB PK, {iso_eph[2]:.1f} KiB CT)",
        xy=(iso_eph[1], iso_eph[2]),
        xytext=(240.0, 3.6),
        textcoords="data",
        fontsize=7.8,
        fontweight="bold",
        color=PALETTE["vermilion"],
        ha="center",
        va="top",
        arrowprops=dict(arrowstyle="-", color=PALETTE["vermilion"], lw=0.85),
    )
    ax.annotate(
        f"Isograph Static\n({iso_sta[1]:.1f} KiB PK, {iso_sta[2]:.1f} KiB CT)",
        xy=(iso_sta[1], iso_sta[2]),
        xytext=(3100.0, 38.0),
        textcoords="data",
        fontsize=7.8,
        fontweight="bold",
        color=PALETTE["green"],
        ha="left",
        va="center",
        arrowprops=dict(arrowstyle="-", color=PALETTE["green"], lw=0.85),
    )

    # Reduction arrows from matched Dual-LPN baselines to Isograph presets
    ax.annotate(
        "",
        xy=(iso_eph[1] * 1.06, iso_eph[2] * 1.20),
        xytext=(dl_eph[1] * 0.94, dl_eph[2] * 0.80),
        arrowprops=dict(
            arrowstyle="->,head_width=0.24,head_length=0.38",
            color=PALETTE["vermilion"],
            lw=1.15,
            ls="--",
            connectionstyle="arc3,rad=0.12",
        ),
        zorder=3,
    )
    ax.annotate(
        "",
        xy=(iso_sta[1] * 1.08, iso_sta[2] * 1.18),
        xytext=(dl_sta[1] * 0.98, dl_sta[2] * 0.82),
        arrowprops=dict(
            arrowstyle="->,head_width=0.24,head_length=0.38",
            color=PALETTE["green"],
            lw=1.15,
            ls="--",
            connectionstyle="arc3,rad=-0.10",
        ),
        zorder=3,
    )
    ax.text(
        8500.0,
        0.24,
        f"Ephemeral: {r_eph['square_pk_ratio']:.2f}x PK / {r_eph['square_ct_ratio']:.2f}x CT\n"
        f"Static: {r_sta['square_pk_ratio']:.2f}x PK / {r_sta['square_ct_ratio']:.2f}x CT",
        fontsize=7.5,
        fontweight="bold",
        color=PALETTE["dark"],
        ha="center",
        va="center",
        bbox=dict(
            boxstyle="round,pad=0.30",
            facecolor="#FFFDF8",
            edgecolor="#999999",
            linewidth=0.8,
        ),
        zorder=7,
    )

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(0.45, 280000.0)
    ax.set_ylim(0.045, 11000.0)
    ax.set_xlabel("Serialized Public Key Size (KiB)")
    ax.set_ylabel("Serialized Ciphertext Size (KiB)")
    ax.set_title("Category-1 (128-Bit Classical) Key and Ciphertext Footprint (v0.8)", pad=10)
    ax.grid(True, which="major", linestyle="-")
    ax.grid(True, which="minor", linestyle=":", alpha=0.18)
    ax.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#CCCCCC", fontsize=7.3)

    s256_pk_mib = s256["wires"]["pk_bytes"] / (1 << 20)
    s256_ct_kib = s256["wires"]["ct_kib"]
    b256_pk_mib = b_256["pk_bytes"] / (1 << 20)
    b256_ct_kib = b_256["ct_kib"]

    category5 = [
        ("Classic McEliece 8192128 (pc)\n1.29 MiB PK, 240 B CT",
         1_357_824, 240, "s", PALETTE["blue"], (10, 1)),
        (f"Isograph Static256\n{s256_pk_mib:.2f} MiB PK, {s256_ct_kib:.1f} KiB CT",
         s256["wires"]["pk_bytes"], s256["wires"]["ct_bytes"], "o", PALETTE["green"], (10, -8)),
        (f"Dual-LPN (Static256-matched)\n{b256_pk_mib:.2f} MiB PK, {b256_ct_kib:,.1f} KiB CT",
         b_256["pk_bytes"], b_256["ct_bytes"], "^", PALETTE["orange"], (-10, 8)),
    ]
    for label, pk_bytes, ct_bytes, marker, color, offset in category5:
        point = (pk_bytes / (1 << 20), ct_bytes / 1024)
        ax5.scatter(*point, marker=marker, s=56, color=color, edgecolor=PALETTE["dark"], zorder=3)
        ax5.annotate(
            label, point, xytext=offset, textcoords="offset points",
            ha="left" if offset[0] > 0 else "right", va="center",
            fontsize=8.1, color=color if marker == "o" else PALETTE["dark"],
        )

    static256_pt = (s256_pk_mib, s256_ct_kib)
    dual_lpn_pt = (b256_pk_mib, b256_ct_kib)
    ax5.annotate(
        "", xy=static256_pt, xytext=dual_lpn_pt,
        arrowprops=dict(arrowstyle="->", linestyle="--", color=PALETTE["grey"], lw=1.2),
    )
    ax5.text(
        6.8, 220,
        f"{r_256['square_pk_ratio']:.2f}x smaller PK\n{r_256['square_ct_ratio']:.2f}x smaller CT",
        fontsize=8.1, fontweight="bold", color=PALETTE["dark"],
    )
    ax5.set(xscale="log", yscale="log", xlim=(0.95, 21), ylim=(0.13, 45_000))
    ax5.set_xticks([1, 2, 4, 8, 16], ["1", "2", "4", "8", "16"])
    ax5.set_xlabel("Serialized Public Key Size (MiB)")
    ax5.set_ylabel("Serialized Ciphertext Size (KiB)")
    ax5.set_title("Category-5 (256-Bit Classical) Key and Ciphertext Footprint (v0.8)", pad=12)
    ax5.grid(True, which="major")
    fig.subplots_adjust(top=0.92, hspace=0.38)
    fig.savefig(out_path, format="pdf", bbox_inches="tight", pad_inches=0.25)
    plt.close(fig)


def make_kikuchi_localization(out_path: Path) -> None:
    fig, ax = plt.subplots(figsize=(6.5, 3.65))

    k_spec = np.array([8, 12, 16])
    curves = [
        ("n=48, c=6",  [0.6676, 0.5767, 0.5470], PALETTE["blue"],      "o", "-"),
        ("n=48, c=9",  [0.6163, 0.5379, 0.5404], PALETTE["vermilion"], "s", "-"),
        ("n=48, c=12", [0.6084, 0.5301, 0.5383], PALETTE["green"],     "^", "-"),
        ("n=60, c=6",  [0.6161, 0.5702, 0.5284], PALETTE["blue"],      "o", "--"),
        ("n=60, c=9",  [0.6184, 0.5960, 0.5107], PALETTE["vermilion"], "s", "--"),
        ("n=60, c=12", [0.6226, 0.5568, 0.5328], PALETTE["green"],     "^", "--"),
    ]
    for label, vals, color, marker, ls in curves:
        ax.plot(
            k_spec,
            vals,
            label=label,
            color=color,
            marker=marker,
            linestyle=ls,
            linewidth=1.45,
            markersize=5.5,
        )

    # Chance line
    ax.axhline(0.50, color=PALETTE["grey"], linestyle=":", linewidth=1.0, label="Chance (0.50)")

    # Exact root of beta_3^bal(1.5*k) = 1: 12*(1.5k - 3)^2 = (1.5k - 4)^3 => k approx 11.848
    k_beta1 = 11.848
    ax.axvline(k_beta1, color=PALETTE["purple"], linestyle="-.", linewidth=1.35)
    ax.axvspan(7.2, k_beta1, color=PALETTE["purple"], alpha=0.06)
    ax.annotate(
        r"$\beta_3^{\mathrm{bal}} = 1$" + "\n(NC threshold)",
        xy=(k_beta1, 0.706),
        xytext=(9.55, 0.722),
        color=PALETTE["purple"],
        fontsize=8.0,
        fontweight="bold",
        ha="center",
        va="top",
        arrowprops=dict(arrowstyle="->", color=PALETTE["purple"], lw=0.85),
    )

    # Raw degree crossing d_3^pl = 1 near k approx 15.14
    k_raw1 = 15.14
    ax.axvline(k_raw1, color="#777777", linestyle="--", linewidth=0.95)
    ax.text(
        k_raw1 - 0.16,
        0.446,
        r"$\bar{d}_3^{\mathrm{pl}} = 1$" + "\n(raw degree)",
        color="#555555",
        fontsize=7.8,
        ha="right",
        va="bottom",
    )

    # Annotate k=12 subcritical collapse
    ax.annotate(
        r"$k=12$: $\beta_3^{\mathrm{bal}}=0.984 < 1$"
        + "\n"
        + r"(despite $\bar{d}_3^{\mathrm{pl}}=1.235 > 1$)",
        xy=(12.0, 0.5301),
        xytext=(10.1, 0.476),
        fontsize=7.7,
        color=PALETTE["dark"],
        ha="center",
        va="top",
        bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor="#CCCCCC", lw=0.7),
        arrowprops=dict(arrowstyle="->", color="#555555", lw=0.8),
    )

    ax.set_xticks([8, 12, 16])
    ax.set_xticklabels([
        "8\n" + r"($\beta_3=1.90$)",
        "12\n" + r"($\beta_3=0.98$)",
        "16\n" + r"($\beta_3=0.66$)",
    ])
    ax.set_xlim(7.3, 16.7)
    ax.set_ylim(0.435, 0.735)
    ax.set_xlabel("Planted Block Weight $k$")
    ax.set_ylabel(r"Eigenvector Localization $\mathrm{AUROC}_{\max}(v_2,v_3,v_4)$")
    ax.set_title(r"Exact $K_3^{\mathrm{bal}}$ Kikuchi Spectral Localization")
    ax.grid(True, linestyle="-")
    ax.legend(
        loc="upper right",
        ncol=2,
        frameon=True,
        framealpha=0.95,
        edgecolor="#CCCCCC",
        fontsize=7.3,
        handlelength=1.5,
        columnspacing=0.8,
    )

    fig.savefig(out_path, format="pdf")
    plt.close(fig)


def make_xor_sat_scaling(out_path: Path) -> None:
    fig, ax = plt.subplots(figsize=(6.5, 3.65))

    k_sat = np.array([4, 6, 8, 10, 12])
    med_planted = np.array([0.20, 13.73, 45.00, 45.00, 45.00])
    med_unstruct = np.array([0.42, 15.24, 45.00, 45.00, 45.00])
    med_null = np.array([1.22, 42.14, 45.00, 45.00, 45.00])
    timeout_limit = 45.0
    observed_medians = [0, 1]

    ax.plot(
        k_sat, med_planted, color=PALETTE["vermilion"], marker="o", linewidth=1.7,
        markersize=6.0, markevery=observed_medians, label="Planted Isograph (cubic host)", zorder=5,
    )
    ax.plot(
        k_sat, med_unstruct, color=PALETTE["blue"], marker="s", linestyle="--",
        linewidth=1.5, markersize=5.5, markevery=observed_medians,
        label="Unstructured Even Cover", zorder=4,
    )
    ax.plot(
        k_sat, med_null, color=PALETTE["green"], marker="^", linestyle="-.",
        linewidth=1.4, markersize=5.5, markevery=observed_medians,
        label="Degree-Matched Null", zorder=3,
    )

    # All three series share the censored points. The null median at k=6
    # remains observed because four of the five trials completed.
    censored = k_sat >= 8
    ax.plot(
        k_sat[censored], np.full(np.count_nonzero(censored), timeout_limit),
        color=PALETTE["dark"], marker="o", markerfacecolor="white", linestyle="none",
        markersize=6, label="Open marker: median exceeds 45 s", zorder=6,
    )
    ax.axhline(timeout_limit, color="#AA0000", linestyle=":", linewidth=1.25, zorder=2)
    ax.text(
        4.10, 51.0, "45 s solver time limit",
        color="#AA0000", fontsize=8.1, fontweight="bold", ha="left", va="bottom",
    )

    # Annotate the 68.7x scaling jump on Planted Isograph from k=4 to k=6
    ax.annotate(
        r"68.7x jump ($0.20\,\mathrm{s} \rightarrow 13.73\,\mathrm{s}$)" + "\n" + r"slope = $3.05\;\log_2(\mathrm{s})/k$",
        xy=(5.2, 2.2),
        xytext=(6.45, 1.10),
        fontsize=7.9,
        color=PALETTE["vermilion"],
        fontweight="bold",
        ha="left",
        va="center",
        bbox=dict(boxstyle="round,pad=0.24", facecolor="#FFF8F4", edgecolor=PALETTE["vermilion"], lw=0.75),
        arrowprops=dict(arrowstyle="->", color=PALETTE["vermilion"], lw=1.0),
    )

    # Annotate solved fractions on Planted Isograph
    ax.text(4.0, 0.135, "5/5", fontsize=7.6, color=PALETTE["vermilion"], ha="center", va="top")
    ax.text(6.0, 9.2, "5/5", fontsize=7.6, color=PALETTE["vermilion"], ha="center", va="top")
    ax.text(8.0, 31.0, "1/5", fontsize=7.6, color=PALETTE["vermilion"], ha="center", va="top")
    ax.text(10.0, 31.0, "0/5", fontsize=7.6, color=PALETTE["vermilion"], ha="center", va="top")
    ax.text(12.0, 31.0, "0/5", fontsize=7.6, color=PALETTE["vermilion"], ha="center", va="top")

    ax.set_yscale("log")
    ax.set_xticks(k_sat)
    ax.set_xticklabels([f"{k}\n(n={36*k})" for k in k_sat])
    ax.set_xlim(3.5, 12.5)
    ax.set_ylim(0.08, 98.0)
    ax.set_xlabel(r"Planted Block Weight $k$ ($c=6,\; n=36k,\; m=72k,\; L=1$)")
    ax.set_ylabel("CryptoMiniSat 5.18.1 Median Time (s)", fontsize=9.5)
    ax.set_title("Sub-GV Unique-Cover XOR-SAT Scaling Ladder")
    ax.grid(True, which="major", linestyle="-")
    ax.grid(True, which="minor", linestyle=":", alpha=0.18)
    ax.legend(loc="lower right", frameon=True, framealpha=0.95, edgecolor="#CCCCCC", fontsize=7.9)

    fig.savefig(out_path, format="pdf", pad_inches=0.20)
    plt.close(fig)


def make_fig3_security_comparison(out_path: Path, presets: dict[str, dict]) -> None:
    """Figure 3: Grouped horizontal bar chart (v0.8 CryptographicEstimators 2.1.1 bit=0 vs. bit=1)."""
    fig, ax = plt.subplots(figsize=(7.8, 6.0))

    eph = presets["ephemeral"]
    sta = presets["static"]
    s256 = presets["static256"]

    categories = [
        "Dual Key Recovery (Static256)",
        "Dual Key Recovery (Static)",
        "Dual Key Recovery (Ephemeral)",
        "2-Core Peeling Mode A (Static256)",
        "2-Core Peeling Mode A (Static)",
        "2-Core Peeling Mode A (Ephemeral)",
        "Ciphertext ISD (Static256)",
        "Ciphertext ISD (Static)",
        "Ciphertext ISD (Ephemeral)",
    ]
    # Pulled directly from experiments/results/sizing.json (v0.8)
    bit0_vals = np.array([
        s256["classical"]["dual_bit0"],
        sta["classical"]["dual_bit0"],
        eph["classical"]["dual_bit0"],
        s256["peeling"]["mode_A_multi_target"]["sdest_bit0_best"]["bit0_total"],
        sta["peeling"]["mode_A_multi_target"]["sdest_bit0_best"]["bit0_total"],
        eph["peeling"]["mode_A_multi_target"]["sdest_bit0_best"]["bit0_total"],
        s256["classical"]["ct_bit0"],
        sta["classical"]["ct_bit0"],
        eph["classical"]["ct_bit0"],
    ])
    bit1_vals = np.array([
        s256["classical"]["dual_bit1"],
        sta["classical"]["dual_bit1"],
        eph["classical"]["dual_bit1"],
        s256["peeling"]["mode_A_multi_target"]["sdest_bit1_best"]["bit1_total"],
        sta["peeling"]["mode_A_multi_target"]["sdest_bit1_best"]["bit1_total"],
        eph["peeling"]["mode_A_multi_target"]["sdest_bit1_best"]["bit1_total"],
        s256["classical"]["ct_bit1"],
        sta["classical"]["ct_bit1"],
        eph["classical"]["ct_bit1"],
    ])

    y = np.arange(len(categories))
    height = 0.35

    bars_int = ax.barh(
        y + height / 2,
        bit0_vals,
        height=height,
        color=PALETTE["sky"],
        edgecolor=PALETTE["dark"],
        linewidth=0.75,
        label="CryptographicEstimators 2.1.1 SDEstimator (bit_complexities=0, word ops)",
        zorder=3,
    )
    bars_sd = ax.barh(
        y - height / 2,
        bit1_vals,
        height=height,
        color=PALETTE["blue"],
        edgecolor=PALETTE["dark"],
        linewidth=0.75,
        label="CryptographicEstimators 2.1.1 SDEstimator (bit_complexities=1, bit ops)",
        zorder=3,
    )

    for target, color in [(128, PALETTE["vermilion"]), (256, PALETTE["purple"])]:
        ax.axvline(target, color=color, linestyle="--", linewidth=1.25, zorder=4)
        ax.text(
            target + 2, len(categories) - 0.2, f"{target}-bit target",
            color=color, fontsize=8.1, va="center", fontweight="bold",
        )

    for b_int, b_sd in zip(bars_int, bars_sd):
        v_i = b_int.get_width()
        v_s = b_sd.get_width()
        delta = v_s - v_i
        ax.text(
            v_i + 1.2,
            b_int.get_y() + b_int.get_height() / 2,
            f"{v_i:.2f}",
            va="center",
            ha="left",
            fontsize=8.0,
            color="#333333",
        )
        ax.text(
            v_s + 1.2,
            b_sd.get_y() + b_sd.get_height() / 2,
            f"{v_s:.2f} (+{delta:.1f})",
            va="center",
            ha="left",
            fontsize=8.0,
            fontweight="bold",
            color=PALETTE["blue"],
            bbox=dict(facecolor="white", edgecolor="none", pad=0.25),
            zorder=5,
        )

    ax.set_yticks(y)
    ax.set_yticklabels(categories)
    ax.set_xlim(0, 485)
    ax.set_ylim(-0.65, len(categories) + 0.25)
    ax.set_xlabel(r"Classical Work Factor ($\log_2$ operations)")
    fig.suptitle(
        "v0.8 Classical Work Factors: CryptographicEstimators 2.1.1 (bit=0 vs. bit=1)",
        y=0.97,
        fontsize=10.5,
    )
    ax.grid(True, axis="x", linestyle="-")
    ax.legend(
        bbox_to_anchor=(0.5, 1.02),
        loc="lower center",
        ncol=1,
        frameon=True,
        framealpha=0.96,
        edgecolor="#CCCCCC",
        fontsize=8.1,
    )
    fig.subplots_adjust(top=0.80)

    fig.savefig(out_path, format="pdf", bbox_inches="tight", pad_inches=0.22)
    plt.close(fig)


def main() -> None:
    configure_rc()
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    sizing, baselines = load_v08_data()
    presets = get_locked_presets(sizing)
    sec_baselines = get_security_matched_baselines(baselines)
    targets = [
        ("fig1_size_frontier.pdf", lambda p: make_fig1_size_frontier(p, presets, sec_baselines)),
        ("fig_kikuchi_localization.pdf", make_kikuchi_localization),
        ("fig_xor_sat_scaling.pdf", make_xor_sat_scaling),
        ("fig3_security_comparison.pdf", lambda p: make_fig3_security_comparison(p, presets)),
    ]
    for filename, builder in targets:
        path = OUT_DIR / filename
        builder(path)
        size = path.stat().st_size
        print(f"Generated {path} ({size:,} bytes)")


if __name__ == "__main__":
    main()
