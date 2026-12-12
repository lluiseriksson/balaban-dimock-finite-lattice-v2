#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for ARR-2026-5FCQWZC9RM9TF9DV v2."""
from __future__ import annotations

import math
import pathlib
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches


ROOT = pathlib.Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update(
    {
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "grid.linestyle": "--",
        "figure.dpi": 300,
    }
)


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1))

    # Panel (a): Cube averaging constant d(L-1)/2 vs naive diameter d(L-1)
    Ls = [2, 3, 4, 5, 6]
    colors = {2: "#1b9e77", 3: "#d95f02", 4: "#7570b3"}
    for d in (2, 3, 4):
        sharp = [d * (L - 1) / 2.0 for L in Ls]
        naive = [d * (L - 1) for L in Ls]
        ax1.plot(Ls, sharp, marker="o", lw=2.0, color=colors[d], label=f"Sharp $d={d}$: $d(L-1)/2$")
        ax1.plot(Ls, naive, marker="s", lw=1.2, ls="--", alpha=0.65, color=colors[d], label=f"Diameter $d={d}$: $d(L-1)$")
    ax1.set_xlabel("Cube side length $L$")
    ax1.set_ylabel("Block-averaging oscillation constant")
    ax1.set_title("(a) Factor-2 Sharpened Cube Averaging ($Q_{L,d}$)")
    ax1.set_xticks(Ls)
    ax1.legend(ncol=2, loc="upper left", frameon=True, framealpha=0.92)

    # Panel (b): Dimension-independent L^2 Poincare constants on Q_{L,d}
    Ls2 = list(range(2, 9))
    exact_cp = [1.0 / (2.0 - 2.0 * math.cos(math.pi / L)) for L in Ls2]
    bound_l2_8 = [(L * L) / 8.0 for L in Ls2]
    bound_l2_6 = [(L * L - 1) / 6.0 for L in Ls2]
    ax2.plot(Ls2, exact_cp, marker="o", lw=2.2, color="#1f77b4", label=r"Exact spectral $C_P(P_L) = (2-2\cos\frac{\pi}{L})^{-1}$")
    ax2.plot(Ls2, bound_l2_8, marker="^", lw=1.9, ls="-.", color="#d62728", label=r"Proved general-$L$ bound $L^2/8$ (Thm 2.11)")
    ax2.plot(Ls2, bound_l2_6, marker="s", lw=1.4, ls=":", color="#666666", label=r"Naive $(L^2-1)/6$ bound")
    ax2.annotate(
        r"$L=4$ exact rational bracket:" + "\n" + r"$\frac{17}{10} < 1+\frac{\sqrt{2}}{2} < \frac{12}{7}$",
        xy=(4, 1.0 + math.sqrt(2.0) / 2.0),
        xytext=(4.35, 6.2),
        fontsize=8.2,
        bbox=dict(boxstyle="round,pad=0.35", fc="#fff8dc", ec="#b8860b", lw=0.9),
        arrowprops=dict(arrowstyle="->", color="#b8860b", lw=1.0),
    )
    ax2.set_xlabel("Cube side length $L$ (independent of dimension $d$)")
    ax2.set_ylabel(r"Discrete $L^2$ Poincar\'e constant $C_P(Q_{L,d})$")
    ax2.set_title(r"(b) Dimension-Independent Cube Poincar\'e Bounds")
    ax2.set_xticks(Ls2)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.tight_layout(pad=1.3)
    fig.savefig(FIG_DIR / "fig1_cube_oscillation_and_poincare.pdf")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1))

    # Panel (a): 2D axial-gauge spanning tree diagram on 4x4 grid (m1=3, m2=3)
    ax1.set_xlim(-0.45, 3.65)
    ax1.set_ylim(-0.55, 3.55)
    ax1.set_aspect("equal")
    ax1.grid(False)
    # Shaded plaquette stack reconstructing Ax(1, 3)
    for j in range(3):
        rect = mpatches.Rectangle((1.03, j + 0.03), 0.94, 0.94, fc="#ffebd2", ec="#e67e22", lw=0.9, alpha=0.85, zorder=1)
        ax1.add_patch(rect)
        ax1.text(1.5, j + 0.5, f"$F_{{12}}(1,{j})$", ha="center", va="center", fontsize=7.8, color="#8a4500", zorder=4)
    # Draw spanning tree links (blue solid: all vertical + bottom horizontal)
    for x in range(4):
        for y in range(3):
            ax1.plot([x, x], [y, y + 1], color="#1f77b4", lw=2.6, zorder=2)
    for x in range(3):
        ax1.plot([x, x + 1], [0, 0], color="#1f77b4", lw=2.6, zorder=2)
    # Draw non-tree horizontal links (orange dashed)
    for x in range(3):
        for y in range(1, 4):
            lw = 3.2 if (x == 1 and y == 3) else 1.5
            ls = "-" if (x == 1 and y == 3) else "--"
            col = "#c0392b" if (x == 1 and y == 3) else "#e67e22"
            ax1.plot([x, x + 1], [y, y], color=col, lw=lw, ls=ls, zorder=3)
    # Draw vertices
    for x in range(4):
        for y in range(4):
            ax1.scatter([x], [y], s=26, color="#222222", zorder=5)
    ax1.text(1.5, 3.16, r"$A^g_x(1,3) = -\sum_{j=0}^{2} F_{12}(1,j)$", ha="center", va="bottom", fontsize=8.4, color="#922b21", fontweight="bold")
    h_tree = mpatches.Patch(color="#1f77b4", label=r"Spanning tree ($A^g = 0$ / $U^g = \mathbf{1}$)")
    h_rec = mpatches.Patch(color="#e67e22", label="Reconstructed non-tree links")
    h_top = mpatches.Patch(color="#c0392b", label="Highlighted 3-plaquette stack")
    ax1.legend(handles=[h_tree, h_rec, h_top], loc="lower right", fontsize=7.4, framealpha=0.94)
    ax1.set_xticks([0, 1, 2, 3])
    ax1.set_yticks([0, 1, 2, 3])
    ax1.set_xlabel("Lattice coordinate $x$")
    ax1.set_ylabel("Lattice coordinate $y$")
    ax1.set_title("(a) Complete Axial Spanning Tree & Plaquette Reconstruction")

    # Panel (b): Pure-gauge obstruction vs axial-gauge coercivity scaling
    Ls = [2, 3, 4, 5, 6]
    ax2.plot(Ls, [1 * (L - 1) for L in Ls], marker="o", lw=2.0, color="#1b9e77", label=r"Axial $d=2$: $\max |A^g| / F_{\max} = L-1$")
    ax2.plot(Ls, [2 * (L - 1) for L in Ls], marker="^", lw=2.0, color="#d95f02", label=r"Axial $d=3$: $\max |A^g| / F_{\max} = 2(L-1)$")
    ax2.plot(Ls, [3 * (L - 1) for L in Ls], marker="s", lw=2.0, color="#7570b3", label=r"Axial $d=4$: $\max |A^g| / F_{\max} = 3(L-1)$")
    ax2.axhline(0.0, color="#1f77b4", lw=1.8, ls="-.", label=r"Axial gauge on pure gauge $A^{(M)}$: identically $0$")
    ax2.annotate(
        "Unfixed pure-gauge spike $A^{(M)}$:\n"
        r"$F_p \equiv 0$, yet $\max |A_e| = M \to \infty$" + "\n"
        "(ratio $\\max|A|/\\max|F| = +\\infty$, Thm 5.2)",
        xy=(4.2, 13.8),
        xytext=(2.15, 11.4),
        fontsize=8.0,
        bbox=dict(boxstyle="round,pad=0.35", fc="#fdecea", ec="#c0392b", lw=0.9),
    )
    ax2.set_xlabel("Cube side length $L$")
    ax2.set_ylabel(r"Sharp coercivity constant $(d-1)(L-1)$")
    ax2.set_title("(b) Sharp Axial Coercivity vs. Pure-Gauge Obstruction")
    ax2.set_xticks(Ls)
    ax2.set_ylim(-1.2, 16.5)
    ax2.legend(loc="upper left", fontsize=7.6, framealpha=0.92)

    fig.tight_layout(pad=1.3)
    fig.savefig(FIG_DIR / "fig2_axial_gauge_coercivity_and_obstruction.pdf")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.1))

    # Panel (a): 4D Peierls contraction vs entropy-dominated breakdown
    Ns = list(range(1, 16))
    r_peierls = 512.0 / 545.0
    peierls_partial = [sum(r_peierls**n for n in range(1, N + 1)) for N in Ns]
    peierls_ceil = 512.0 / 33.0
    lin_div = [N / 4.0 for N in Ns]
    exp_div = [sum((4.0 ** (n - 1)) * ((1.0 / 3.0) ** n) for n in range(1, N + 1)) for N in Ns]

    ax1.semilogy(Ns, peierls_partial, marker="o", lw=2.0, color="#1b9e77", label=r"4D Peierls ($x=32, C=512$): $r=512/545 < 1$")
    ax1.axhline(peierls_ceil, color="#1b9e77", ls="--", lw=1.3, label=r"Uniform ceiling $512/33 \approx 15.52$")
    ax1.semilogy(Ns, lin_div, marker="s", lw=1.9, color="#d95f02", label=r"4D threshold ($q=1/4$): linear $\geq N/4$")
    ax1.semilogy(Ns, exp_div, marker="^", lw=2.0, color="#c0392b", label=r"4D breakdown ($q=1/3$): exp. $\sum 4^{n-1}(1/3)^n$")
    ax1.annotate(
        "Exact $d=4$ rooted animals:\n$a_4(1)=1,\\ a_4(2)=8,\\ a_4(3)=84$\n(correcting v1's $86$)",
        xy=(10, 15.5),
        xytext=(5.8, 0.45),
        fontsize=7.9,
        bbox=dict(boxstyle="round,pad=0.32", fc="#eef6fc", ec="#2980b9", lw=0.85),
    )
    ax1.set_xlabel("Maximum polymer size $N$")
    ax1.set_ylabel("Partial polymer weight sum (log scale)")
    ax1.set_title("(a) 4D Peierls Contraction vs. Entropy Breakdown")
    ax1.legend(loc="upper left", fontsize=7.6, framealpha=0.92)

    # Panel (b): (M3) summability dichotomy & harmonic vs inverse-square envelopes
    ks = list(range(0, 9))
    N_dyadic = [2**k for k in ks]
    H_vals = [sum(1.0 / j for j in range(1, N + 1)) for N in N_dyadic]
    H_lb = [1.0 + k / 2.0 for k in ks]
    S2_vals = [sum(1.0 / (j * j) for j in range(1, N + 1)) for N in N_dyadic]
    S2_ub = [2.0 - 1.0 / N for N in N_dyadic]

    ax2.plot(ks, H_vals, marker="o", lw=2.0, color="#c0392b", label=r"Harmonic $H_{2^k}$ ($\theta_0=1, A_0=1$: diverges)")
    ax2.plot(ks, H_lb, marker="x", lw=1.5, ls="--", color="#e67e22", label=r"Proved lower bound $1 + k/2$ (Thm 4.11)")
    ax2.plot(ks, S2_vals, marker="s", lw=2.0, color="#1f77b4", label=r"Inverse-square $S_2(2^k)$ ($A_0=2$: converges)")
    ax2.plot(ks, S2_ub, marker="^", lw=1.4, ls=":", color="#1b9e77", label=r"Proved telescoping ceiling $2 - 2^{-k}$ (Thm 4.12)")
    ax2.annotate(
        r"$\beta_{\mathrm{LF}}$ dichotomy (Thm 4.10):" + "\n"
        r"$\beta_{\mathrm{LF}}=100, p_0=\frac{5}{2} \Rightarrow 1 - \frac{5}{101} = \frac{96}{101} > 0.95$",
        xy=(5, 3.5),
        xytext=(0.3, 4.1),
        fontsize=7.9,
        bbox=dict(boxstyle="round,pad=0.32", fc="#fff8dc", ec="#b8860b", lw=0.85),
    )
    ax2.set_xlabel(r"Dyadic scale index $k$ (partial sum up to $N = 2^k$)")
    ax2.set_ylabel("Partial sum value")
    ax2.set_title(r"(b) $(M3)$ Profile Summability & $\beta_{\mathrm{LF}}$ Dichotomy")
    ax2.set_xticks(ks)
    ax2.legend(loc="center right", fontsize=7.4, framealpha=0.92)

    fig.tight_layout(pad=1.3)
    fig.savefig(FIG_DIR / "fig3_peierls_entropy_and_m3_phase_diagram.pdf")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 vector PDF figures in", FIG_DIR)
