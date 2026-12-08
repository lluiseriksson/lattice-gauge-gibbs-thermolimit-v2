#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures from verified exact certificates."""
from __future__ import annotations

from fractions import Fraction
import json
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    cert_path = root / "data" / "verification_certificates.json"
    certs = json.loads(cert_path.read_text(encoding="utf-8"))
    fig_dir = root / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.5,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "grid.linestyle": "--",
    })

    # ------------------------------------------------------------------
    # Figure 1: Rooted Plaquette-Animal Growth & SU(2) KP Coupling Domains
    # ------------------------------------------------------------------
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.0))

    ab = certs["suite_1_geometry_and_animals"]["animal_bounds"]
    m2 = [1, 2, 3, 4]
    a2_exact = [ab["d2"][str(m)]["exact"] for m in m2]
    a2_cat = [ab["d2"][str(m)]["catalan_D_bound"] for m in m2]
    a2_pow = [ab["d2"][str(m)]["power_4D_bound"] for m in m2]
    a2_v1 = [1089 ** (m - 1) for m in m2]

    m4 = [1, 2, 3]
    a4_exact = [ab["d4"][str(m)]["exact"] for m in m4]
    a4_pow = [ab["d4"][str(m)]["power_4D_bound"] for m in m4]
    a4_v1 = [4225 ** (m - 1) for m in m4]

    ax1.semilogy(m2, a2_exact, "o-", color="#1b4f72", lw=2.0, label=r"$d=2$ exact $A_2(m)$")
    ax1.semilogy(m2, a2_cat, "s--", color="#2e86c1", lw=1.4, label=r"$d=2$ Catalan $C_{m-1} 4^{m-1}$")
    ax1.semilogy(m2, a2_pow, "^-.", color="#5dade2", lw=1.4, label=r"$d=2$ v2 bound $16^{m-1}$")
    ax1.semilogy(m4, a4_exact, "D-", color="#922b21", lw=2.0, label=r"$d=4$ exact $A_4(m)$")
    ax1.semilogy(m4, a4_pow, "v-.", color="#e74c3c", lw=1.4, label=r"$d=4$ v2 bound $80^{m-1}$")
    ax1.semilogy(m4, a4_v1, "x:", color="#7f8c8d", lw=1.2, label=r"$d=4$ v1 bound $4225^{m-1}$")
    ax1.set_xticks([1, 2, 3, 4])
    ax1.set_xlabel(r"Polymer size $m = |\gamma|$ (plaquettes)")
    ax1.set_ylabel(r"Rooted plaquette-animal count / bound")
    ax1.set_title(r"(a) Rooted Plaquette Animals $A_d(m)$ vs. Bounds")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    su2 = certs["suite_3_su2_and_haar"]["su2_certificates"]
    dims = [2, 3, 4]
    v2_betas = [float(Fraction(su2[f"d{d}"]["beta_max"])) for d in dims]
    v1_betas = [1e-5, np.nan, 1e-6]

    x = np.arange(len(dims))
    width = 0.34
    bars_v2 = ax2.bar(x - width / 2, v2_betas, width, color="#1f618d", label=r"v2 certified $\beta_{\max}(d)$")
    bars_v1 = ax2.bar([0 + width / 2, 2 + width / 2], [1e-5, 1e-6], width, color="#aab7b8", label=r"v1 certified $\beta_{\max}(d)$")
    ax2.set_yscale("log")
    ax2.set_ylim(3e-7, 4e-2)
    ax2.set_xticks(x)
    ax2.set_xticklabels([r"$d=2$", r"$d=3$", r"$d=4$"])
    ax2.set_ylabel(r"Certified coupling radius $\beta_{\max}(d)$")
    ax2.set_title(r"(b) Non-Vacuous $\mathrm{SU}(2)$ KP Coupling Radii")
    for idx, val in enumerate(v2_betas):
        lbl = su2[f"d{dims[idx]}"]["beta_max"]
        ax2.text(x[idx] - width / 2, val * 1.25, lbl, ha="center", va="bottom", fontsize=8.5, fontweight="bold", color="#1b4f72")
    ax2.text(0 + width / 2, 1e-5 * 1.25, r"$10^{-5}$", ha="center", va="bottom", fontsize=8, color="#566573")
    ax2.text(2 + width / 2, 1e-6 * 1.25, r"$10^{-6}$", ha="center", va="bottom", fontsize=8, color="#566573")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(fig_dir / "fig1_kp_domains_and_animals.pdf")
    plt.close(fig)

    # ------------------------------------------------------------------
    # Figure 2: Cauchy / Free-Box Modulus & Two-Plaquette Correlation Decay
    # ------------------------------------------------------------------
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.0))

    s4 = certs["suite_4_cauchy_and_correlations"]["single_plaquette_observables"]
    pref_d2 = float(Fraction(s4["d2"]["Delta_O_prefactor"]))
    pref_d4 = float(Fraction(s4["d4"]["Delta_O_prefactor"]))
    c2_d2 = float(Fraction(s4["d2"]["C_2pl_prefactor"]))
    c2_d4 = float(Fraction(s4["d4"]["C_2pl_prefactor"]))
    lam = float(Fraction(certs["suite_3_su2_and_haar"]["decay_base_lambda"]))  # 4/5

    qs = np.arange(1, 45)
    ax1.semilogy(qs, pref_d2 * (lam ** qs), "-", color="#1b4f72", lw=2.0, label=r"$d=2$: $\Delta_{p_0}(q)$")
    ax1.semilogy(qs, pref_d4 * (lam ** qs), "--", color="#922b21", lw=2.0, label=r"$d=4$: $\Delta_{p_0}(q)$")
    ax1.axhline(1e-2, color="#27ae60", ls=":", lw=1.2, label=r"Tolerance $10^{-2}$ (reached by $q=40$)")
    ax1.set_xlabel(r"Window cutoff $q$ (box side $N \geq 2R + 4q + 5$, all parities)")
    ax1.set_ylabel(r"Certified error modulus $\Delta_{p_0}(q)$")
    ax1.set_title(r"(a) Full-Sequence Cauchy & Free-Boundary Modulus")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    ks = np.arange(1, 45)
    ax2.semilogy(ks, c2_d2 * (lam ** ks), "-", color="#1b4f72", lw=2.0, label=r"$d=2$: $C_{2\mathrm{pl}}(2)\,(4/5)^k$")
    ax2.semilogy(ks, c2_d4 * (lam ** ks), "--", color="#922b21", lw=2.0, label=r"$d=4$: $C_{2\mathrm{pl}}(4)\,(4/5)^k$")
    ax2.set_xlabel(r"Separation index $k = \lfloor(\|z\|_\infty - 1)/3\rfloor$")
    ax2.set_ylabel(r"Truncated correlation upper bound")
    ax2.set_title(r"(b) Infinite-Volume Two-Plaquette Clustering Bound")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(fig_dir / "fig2_cauchy_and_correlations.pdf")
    plt.close(fig)

    print("FIGURES GENERATED:", fig_dir / "fig1_kp_domains_and_animals.pdf", fig_dir / "fig2_cauchy_and_correlations.pdf")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
