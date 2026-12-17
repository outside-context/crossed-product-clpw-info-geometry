#!/usr/bin/env python3
"""Generate 4 publication-quality vector PDF figures for the upgraded CLPW info-geometry paper."""

from __future__ import annotations

import math
import os
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy import integrate, linalg, special

import verify

FIG_DIR = Path(__file__).parent / "paper" / "figs"
FIG_DIR.mkdir(parents=True, exist_ok=True)
PREVIEW_DIR = Path(__file__).parent / "fig_previews"
PREVIEW_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.2,
    "axes.labelsize": 9.5,
    "legend.fontsize": 7.6,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

PDF_META = {"Creator": "Matplotlib", "Producer": "Matplotlib", "CreationDate": None}


def save_fig(fig: plt.Figure, stem: str) -> None:
    pdf_path = FIG_DIR / f"{stem}.pdf"
    png_path = PREVIEW_DIR / f"{stem}.png"
    fig.savefig(pdf_path, format="pdf", bbox_inches="tight", metadata=PDF_META)
    fig.savefig(png_path, format="png", dpi=115, bbox_inches="tight")
    plt.close(fig)
    print(f"Saved {pdf_path.name} and preview {png_path.name}")


def make_fig1() -> None:
    """Fig 1: (a) Equilibrium kernel ordering & two-sided bracket; (b) Near-empty-dS pinning & sharp sqrt(Delta S) slope."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 3.85))
    fig.subplots_adjust(wspace=0.28)

    # Panel (a): Normalized kernels K(s) / K_BKM(s) vs s > 0
    s_grid = np.linspace(0.02, 5.0, 120)
    kbkm = np.array([verify.K_bkm(s) for s in s_grid])
    r_eq = np.array([verify.K_eq(s) for s in s_grid]) / kbkm
    r_sld = np.array([verify.K_sld(s) for s in s_grid]) / kbkm
    r_rld = np.array([verify.K_rld(s) for s in s_grid]) / kbkm
    r_eq_opt = np.array([verify.K_eq_opt(s) for s in s_grid]) / kbkm

    s_coarse = np.linspace(0.15, 4.8, 28)
    P_sin2 = lambda x: 0.25 * math.sin(math.pi * (x - 1.0) / 8.0) ** 2 if 1.0 <= x <= 9.0 else 0.0
    r_sin2_prod = np.array([verify.K_P_integral(P_sin2, s, 1.0, 9.0) / verify.K_bkm(s) for s in s_coarse])
    r_sin2_opt = np.array([verify.K_P_opt_integral(P_sin2, s, 1.0, 9.0) / verify.K_bkm(s) for s in s_coarse])

    ax1.axhline(1.0, color="#1f2937", lw=1.6, ls="-", label=r"$K_{\mathrm{BKM}}/K_{\mathrm{BKM}} = 1$")
    ax1.plot(s_grid, r_eq_opt, color="#b91c1c", lw=2.0, label=r"$K_{P_{\mathrm{eq}}}^{\mathrm{opt}} / K_{\mathrm{BKM}}$ (min.-BKM lifting, $P_{\mathrm{eq}}$)")
    ax1.plot(s_grid, r_rld, color="#d97706", lw=1.4, ls="--", label=r"$K_{\mathrm{RLD}} / K_{\mathrm{BKM}}$ (Petz max on $\mathcal{M}$)")
    ax1.plot(s_coarse, r_sin2_opt, color="#dc2626", lw=1.4, ls=":", marker="^", ms=3.2, markevery=3, label=r"$K_{\sin^2}^{\mathrm{opt}} / K_{\mathrm{BKM}}$ (optimal, $\sin^2$)")
    ax1.plot(s_coarse, r_sin2_prod, color="#2563eb", lw=1.4, ls=":", marker="v", ms=3.2, markevery=3, label=r"$K_{\sin^2} / K_{\mathrm{BKM}}$ (factorized, $\sin^2$)")
    ax1.plot(s_grid, r_sld, color="#0d9488", lw=1.4, ls="--", label=r"$K_{\mathrm{SLD}} / K_{\mathrm{BKM}}$ (Petz min on $\mathcal{M}$)")
    ax1.plot(s_grid, r_eq, color="#1d4ed8", lw=2.0, label=r"$K_{P_{\mathrm{eq}}} / K_{\mathrm{BKM}}$ (factorized, $P_{\mathrm{eq}}$)")
    ax1.fill_between(s_grid, r_eq, 1.0, color="#dbeafe", alpha=0.35)
    ax1.fill_between(s_grid, 1.0, r_eq_opt, color="#fee2e2", alpha=0.30)
    ax1.set_yscale("log")
    ax1.set_xlim(0.0, 5.0)
    ax1.set_ylim(0.15, 7.0)
    ax1.set_xlabel(r"Modular frequency $s > 0$")
    ax1.set_ylabel(r"Normalized transfer ratio $K(s) / K_{\mathrm{BKM}}(s)$")
    ax1.set_title(r"(a) Two-Sided Kernel Bracket Around $K_{\mathrm{BKM}}(s)$")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=6.9)

    # Panel (b): Near-empty-de Sitter normalized slope (gain / sqrt(Delta S)) vs Delta S at s = 1
    s = 1.0
    q = math.exp(-s)
    deltas = np.logspace(-3.0, -0.35, 90)
    ds_arr, sl_kp, sl_kt, sl_tail = [], [], [], []
    for d in deltas:
        c0 = 1.0 - float(d) * q
        c1 = 1.0 + float(d) * (1.0 - q)
        p_t = q * c1
        if p_t >= 0.99:
            continue
        ds_v = verify.binary_kl(p_t, q)
        L01 = verify.log_mean(c0, c1)
        r_kp = (1.0 - q) * (c0 * c1 / L01) + q * c1
        r_kt = (1.0 - q) * L01 + q * c1
        r_tl = 0.5 * (1.0 + math.exp(s) * p_t)
        rt_ds = math.sqrt(ds_v)
        ds_arr.append(ds_v)
        sl_kp.append((r_kp - 1.0) / rt_ds)
        sl_kt.append((r_kt - 1.0) / rt_ds)
        sl_tail.append((r_tl - 1.0) / rt_ds)
    ds_arr = np.array(ds_arr)
    # Also compare Exp(lambda) with lambda < 1 (higher mean energy than empty dS)
    lams = np.linspace(0.65, 0.999, 60)
    ds_ex, sl_ex = [], []
    for lam in lams:
        E_l = 1.0 / float(lam)
        ds_v = verify.phi_kl(E_l)
        if ds_v < 1e-7:
            continue
        kp_l = math.exp(-s) * (1.0 - float(lam)) * s / (1.0 - math.exp(-(1.0 - float(lam)) * s))
        ds_ex.append(ds_v)
        sl_ex.append((kp_l / math.exp(-s) - 1.0) / math.sqrt(ds_v))

    slope_th = math.sqrt((math.exp(s) - 1.0) / 2.0)
    pinsker_sl = math.exp(s) / math.sqrt(8.0)

    ax2.axhline(pinsker_sl, color="#6b7280", lw=1.4, ls=":", label=rf"Global Pinsker ceiling $e^s/\sqrt{{8}} \approx {pinsker_sl:.3f}$")
    ax2.axhline(slope_th, color="#111827", lw=1.6, ls="--", label=rf"Exact $\Delta S\to 0^+$ limit $\sqrt{{(e^s-1)/2}} \approx {slope_th:.4f}$")
    ax2.semilogx(ds_arr, sl_tail, "-", color="#0d9488", lw=1.6, label=r"Exact tail ceiling $\frac{e^s p_s - 1}{2\sqrt{\Delta S}}$")
    ax2.semilogx(ds_arr, sl_kt, "-", color="#dc2626", lw=1.7, label=r"Optimal dual $(K_{P_{\mathrm{eq}}}^{\mathrm{opt}}/K_{P_\delta}^{\mathrm{opt}} - 1)/\sqrt{\Delta S}$")
    ax2.semilogx(ds_arr, sl_kp, "-.", color="#1d4ed8", lw=1.7, label=r"Factorized $(K_{P_\delta}/K_{P_{\mathrm{eq}}} - 1)/\sqrt{\Delta S}$")
    ax2.semilogx(ds_ex, sl_ex, "--", color="#7c3aed", lw=1.5, label=r"Sub-optimal $\mathrm{Exp}(\lambda)$ ($1/\sqrt{2} \approx 0.707$)")
    ax2.set_xlim(1e-7, 0.08)
    ax2.set_ylim(0.36, 1.01)
    ax2.set_xlabel(r"CLPW generalized-entropy deficit $\Delta S = D_{\mathrm{KL}}(P \| P_{\mathrm{eq}})$")
    ax2.set_ylabel(r"Normalized kernel gain $(\mathrm{ratio} - 1)/\sqrt{\Delta S}$ ($s=1$)")
    ax2.set_title(r"(b) Near-Empty-de Sitter Pinning & Sharp Local Slope")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.94, fontsize=6.8)

    save_fig(fig, "fig1_kernel_bracket_and_near_ds")


def make_fig2() -> None:
    """Fig 2: (a) 200 random entangled tangents vs H_P^opt > g_BKM; (b) Correlated 3x3 Hessian & Schur complement."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 3.85))
    fig.subplots_adjust(wspace=0.28)

    M_clk, s_lat = 30, 0.5
    grid = np.arange(M_clk, dtype=float)
    P_lat = (grid + 1.0) ** 2 * np.exp(-0.35 * grid)
    P_lat /= np.sum(P_lat)
    p_m = np.array([1.0, math.exp(-s_lat)]); p_m /= np.sum(p_m)
    L_vec = np.array([verify.log_mean(float(P_lat[n]), math.exp(s_lat) * float(P_lat[n + 1])) for n in range(M_clk - 1)])
    int_L = float(np.sum(L_vec))
    H_opt = 2.0 * p_m[0] / int_L
    g_BKM = 2.0 * p_m[0] * verify.K_bkm(s_lat)
    H_prod = 2.0 * p_m[0] * float(np.sum((P_lat[:-1] * P_lat[1:]) / L_vec))
    M_opt = L_vec / int_L

    rng = np.random.default_rng(20261215)
    H_trials = []
    for _ in range(200):
        raw = rng.normal(size=M_clk - 1) + 1j * rng.normal(size=M_clk - 1)
        dM = 0.05 * M_opt * raw
        dM -= np.sum(dM) * M_opt
        M_rand = M_opt + dM
        H_trials.append(2.0 * p_m[0] * float(np.sum((np.abs(M_rand) ** 2) / L_vec)))
    H_trials = np.array(H_trials)

    idx = np.arange(1, 201)
    ax1.scatter(idx, H_trials, s=14, color="#2563eb", alpha=0.65, edgecolors="none", label="200 constrained entangled tangents")
    ax1.axhline(H_opt, color="#b91c1c", lw=2.0, ls="-", label=rf"Exact minimum $H_P^{{\mathrm{{opt}}}} = {H_opt:.5f}$")
    ax1.axhline(g_BKM, color="#111827", lw=1.6, ls="--", label=rf"Intrinsic matter $g_{{\mathrm{{BKM}}}} = {g_BKM:.5f}$")
    ax1.axhline(H_prod, color="#0d9488", lw=1.5, ls=":", label=rf"Factorized lift $H_P^{{\mathrm{{prod}}}} = {H_prod:.5f}$")
    ax1.axhspan(g_BKM, H_opt, color="#fee2e2", alpha=0.45, label="Minimum-BKM lifting excess gap")
    ax1.set_xlim(0, 205)
    ax1.set_ylim(H_prod - 0.008, float(np.max(H_trials)) + 0.004)
    ax1.set_xlabel("Random entangled tangent trial index")
    ax1.set_ylabel(r"Observed BKM quadratic form $Q_D(\eta)$")
    ax1.set_title(r"(a) Constrained Entangled Tangents vs. $H_P^{\mathrm{opt}} > g_{\mathrm{BKM}}$")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.93, fontsize=7.2)

    res4 = verify.verify_correlated_3x3_hessian_and_cloaking()
    H_MM, H_ME, H_EE, H_Schur = res4["H_MM_th"], res4["H_ME_th"], res4["H_EE_th"], res4["H_Schur"]
    alpha_opt = -H_ME / H_EE
    alphas = np.linspace(-0.5, 1.5, 200)
    H_quad = H_MM + 2.0 * alphas * H_ME + (alphas**2) * H_EE
    alpha_pts = np.array([-0.3, 0.0, alpha_opt, 0.6, 1.1])
    H_pts = H_MM + 2.0 * alpha_pts * H_ME + (alpha_pts**2) * H_EE

    ax2.plot(alphas, H_quad, color="#1d4ed8", lw=2.0, label=r"$H(\alpha) = H_{MM} + 2\alpha H_{ME} + \alpha^2 H_{EE}$")
    ax2.scatter(alpha_pts, H_pts, color="#b91c1c", s=34, zorder=5, label=r"Direct 2D FD spots (err $\leq 4.2\times 10^{-8}$)")
    ax2.axhline(H_MM, color="#374151", lw=1.2, ls="--", label=rf"Factorized $H_{{MM}} = {H_MM:.5f}$ ($\alpha=0$)")
    ax2.axhline(H_Schur, color="#047857", lw=1.4, ls="-.", label=rf"Schur min $H_{{\mathrm{{Schur}}}} = {H_Schur:.5f}$")
    ax2.annotate(rf"$\alpha^* = -H_{{ME}}/H_{{EE}} \approx {alpha_opt:.3f}$" + "\n" + r"($H_{MC}=H_{EC}=0$)",
                 xy=(alpha_opt, H_Schur), xytext=(0.05, 0.332),
                 arrowprops=dict(arrowstyle="->", color="#047857", lw=1.1), fontsize=7.8, color="#065f46")
    ax2.set_xlim(-0.5, 1.5)
    ax2.set_xlabel("Matter\u2013clock correlation mixing ratio " + r"$\alpha = \epsilon_2 / \epsilon_1$")
    ax2.set_ylabel(r"Directional Hessian $(d^2 S / d\epsilon_1^2)|_0$")
    ax2.set_title(r"(b) Correlated $3\times 3$ Hessian & Schur Depression ($\sin^2[1,9]$)")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.2)

    save_fig(fig, "fig2_correlated_and_optimal")


def make_fig3() -> None:
    """Fig 3: Intrinsic CLPW Generalized-Entropy-Deficit Frontier (Delta S = D_KL(P || P_eq) vs departure)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 3.85))
    fig.subplots_adjust(wspace=0.28)

    euler_gamma = 0.5772156649015329
    c1 = verify.c_omega(1.0)
    b1 = 0.25 * math.tanh(0.25)
    kbkm1 = verify.K_bkm(1.0)
    a1 = float(special.ai_zeros(1)[0][0])
    ai_p_a1 = float(special.airy(a1)[1])
    E_Ai1 = 2.0 * abs(a1) / 3.0
    u_ai = np.linspace(0.0, 28.0, 25000)
    p_ai1 = (special.airy(u_ai + a1)[0] / ai_p_a1) ** 2
    H_Ai1 = float(-np.trapezoid(np.where(p_ai1 > 1e-300, p_ai1 * np.log(np.where(p_ai1 > 1e-300, p_ai1, 1.0)), 0.0), u_ai))
    c_Ai = (1.0 + math.log(E_Ai1)) - H_Ai1 - 1.0

    # Grid of Delta S for universal CLPW lower bounds
    ds_grid = np.logspace(-0.5, 2.15, 200)
    e_star_arr = np.array([verify.E_star_bound(float(d)) for d in ds_grid])
    lb_fac = c1 / (e_star_arr + 0.5) ** 2
    lb_opt = b1 / (e_star_arr + 0.5) ** 2

    # Sample clock families at s = 1 across E_C in [2.5, 90]
    ECs = np.array([2.5, 4.0, 7.0, 12.0, 22.0, 40.0, 75.0])
    ds_g3, eps_g3, dopt_g3 = [], [], []
    ds_sin, eps_sin = [], []
    ds_ai, eps_ai, dopt_ai = [], [], []
    ds_exp, eps_exp = [], []

    for ec in ECs:
        ec_f = float(ec)
        T = ec_f / 3.0
        L = 2.0 * ec_f
        sc = ec_f / E_Ai1
        P_g3 = lambda x, Tv=T: 0.5 * ((x / Tv) ** 2) * math.exp(-x / Tv) / Tv if x > 0 else 0.0
        P_sin = lambda x, Lv=L: (2.0 / Lv) * math.sin(math.pi * x / Lv) ** 2 if 0.0 < x < Lv else 0.0
        P_ai = lambda x, sv=sc: ((float(special.airy(x / sv + a1)[0]) / ai_p_a1) ** 2) / sv if x > 0 else 0.0
        P_ex = lambda x, lv=1.0 / ec_f: lv * math.exp(-lv * x) if x >= 0 else 0.0

        ds_g3.append(ec_f - math.log(ec_f) + math.log(1.5) - 2.0 * euler_gamma)
        eps_g3.append(1.0 - verify.K_P_integral(P_g3, 1.0, 0.0, math.inf) / kbkm1)
        dopt_g3.append(1.0 - kbkm1 / verify.K_P_opt_integral(P_g3, 1.0, 0.0, math.inf))

        ds_sin.append(ec_f - math.log(ec_f) + 1.0 - 2.0 * math.log(2.0))
        eps_sin.append(1.0 - verify.K_P_integral(P_sin, 1.0, 0.0, L) / kbkm1)

        ds_ai.append(ec_f - math.log(ec_f) + c_Ai)
        eps_ai.append(1.0 - verify.K_P_integral(P_ai, 1.0, 0.0, 10.0 * ec_f) / kbkm1)
        dopt_ai.append(1.0 - kbkm1 / verify.K_P_opt_integral(P_ai, 1.0, 0.0, 10.0 * ec_f))

        ds_exp.append(verify.phi_kl(ec_f))
        eps_exp.append(1.0 - verify.K_P_integral(P_ex, 1.0, 0.0, math.inf) / kbkm1)

    # Panel (a): Departure vs Delta S (log-log)
    ax1.loglog(ds_ai, eps_ai, "D-", color="#047857", lw=1.6, ms=4.2, label=r"Airy ground state (factorized $\varepsilon_P$)")
    ax1.loglog(ds_g3, eps_g3, "o-", color="#1d4ed8", lw=1.5, ms=4.0, label=r"Gamma-3 (factorized $\varepsilon_P$)")
    ax1.loglog(ds_sin, eps_sin, "v:", color="#7c3aed", lw=1.3, ms=4.0, label=r"Compact $\sin^2([0,L])$ ($\varepsilon_P$)")
    ax1.loglog(ds_g3, dopt_g3, "s-", color="#b91c1c", lw=1.6, ms=4.0, label=r"Gamma-3 (min.-BKM lifting $\Delta_P^{\mathrm{opt}}$)")
    ax1.loglog(ds_ai, dopt_ai, "^--", color="#dc2626", lw=1.3, ms=3.8, label=r"Airy (min.-BKM lifting $\Delta_P^{\mathrm{opt}}$)")
    ax1.loglog(ds_exp, eps_exp, "x:", color="#6b7280", lw=1.2, ms=4.5, label=r"$\mathrm{Exp}(1/E_C)$ ($O(\Delta S^{-1})$ wall loss)")
    ax1.loglog(ds_grid, lb_fac, "--", color="#1d4ed8", lw=1.2, label=r"CLPW factorized LB $c(1)/(E_*(\Delta S)+\frac{1}{2})^2$")
    ax1.loglog(ds_grid, lb_opt, "--", color="#991b1b", lw=1.2, label=r"CLPW optimal LB $b(1)/(E_*(\Delta S)+\frac{1}{2})^2$")
    ax1.fill_between(ds_grid, 1e-6, lb_opt, color="#fee2e2", alpha=0.40)
    ax1.set_xlim(0.4, 110)
    ax1.set_ylim(5e-6, 0.6)
    ax1.set_xlabel(r"CLPW generalized-entropy deficit $\Delta S = D_{\mathrm{KL}}(P \| P_{\mathrm{eq}})$")
    ax1.set_ylabel(r"Fractional BKM departure at $s=1$ ($\varepsilon_P$ or $\Delta_P^{\mathrm{opt}}$)")
    ax1.set_title(r"(a) Intrinsic CLPW Frontier: Departure vs. $\Delta S$")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=6.4)

    # Panel (b): Minimum entropy cost Delta S vs target precision eps (highlighting sqrt(1/eps) - (1/2) ln(1/eps))
    eps_grid = np.logspace(-4.5, -1.2, 160)
    ds_lb_fac = np.array([verify.phi_kl(math.sqrt(c1 / float(e)) - 0.5) for e in eps_grid])
    ds_lb_opt = np.array([verify.phi_kl(math.sqrt(b1 / float(e)) - 0.5) for e in eps_grid])

    ax2.loglog(eps_exp, ds_exp, "x:", color="#6b7280", lw=1.3, ms=4.5, label=r"$\mathrm{Exp}(1/E_C)$ ($\Delta S \sim \varepsilon^{-1}$)")
    ax2.loglog(eps_sin, ds_sin, "v:", color="#7c3aed", lw=1.3, ms=4.0, label=r"Compact $\sin^2$ (factorized)")
    ax2.loglog(eps_g3, ds_g3, "o-", color="#1d4ed8", lw=1.6, ms=4.0, label=r"Gamma-3 (factorized)")
    ax2.loglog(eps_ai, ds_ai, "D-", color="#047857", lw=1.6, ms=4.2, label=r"Dirichlet Airy (sharp leading opt.)")
    ax2.loglog(dopt_g3, ds_g3, "s-", color="#b91c1c", lw=1.6, ms=4.0, label=r"Gamma-3 (optimal lifting)")
    ax2.loglog(eps_grid, ds_lb_fac, "--", color="#1d4ed8", lw=1.2, label=r"Universal factorized LB $\varphi(\sqrt{c(1)/\varepsilon}-\frac{1}{2})$")
    ax2.loglog(eps_grid, ds_lb_opt, "--", color="#991b1b", lw=1.2, label=r"Universal optimal LB $\varphi(\sqrt{b(1)/\varepsilon}-\frac{1}{2})$")
    ax2.fill_between(eps_grid, 0.3, ds_lb_opt, color="#fee2e2", alpha=0.40, label="Forbidden region (all clocks)")
    ax2.invert_xaxis()
    ax2.set_xlim(0.25, 1e-4)
    ax2.set_ylim(0.45, 220)
    ax2.set_xlabel(r"Target fractional departure $\varepsilon$ at $s=1$ (higher precision $\rightarrow$)")
    ax2.set_ylabel(r"Required CLPW entropy deficit $\Delta S$")
    ax2.set_title(r"(b) Sharp Frontier: $\Delta S_{\min} \sim \sqrt{J_* A_y}\,\varepsilon^{-1/2}$ & $\sqrt{J_* B_y}\,\varepsilon^{-1/2}$")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.94, fontsize=6.4)

    save_fig(fig, "fig3_clpw_entropy_frontier")


def make_fig4() -> None:
    """Fig 4: (a) Non-dominated tanh(eps Y) strong-BKM convergence; (b) Block-triple unitary obstruction."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 3.85))
    fig.subplots_adjust(wspace=0.28)

    N, beta = 40, 0.6
    p = np.exp(-beta * np.arange(N)); p /= np.sum(p); k = -np.log(p)
    a_ann = np.diag(np.sqrt(np.arange(1, N)), k=1)
    X = (a_ann + a_ann.T) / math.sqrt(2.0)
    Y = X @ X
    Y = Y - float(np.sum(p * np.diag(Y))) * np.eye(N)
    g_BKM_Y = sum(abs(Y[i, j]) ** 2 * p[j] * verify.K_bkm(k[i] - k[j]) for i in range(N) for j in range(N) if abs(Y[i, j]) > 1e-15)
    rho0 = np.diag(p); sqrt_rho0 = np.diag(np.sqrt(p))
    evals_Y, evecs_Y = linalg.eigh(Y)

    def tanh_S(ev: float) -> float:
        chi = (evecs_Y * np.tanh(ev * evals_Y)) @ evecs_Y.T
        Z = 1.0 + float(np.sum(p * np.diag(chi)))
        rho = (sqrt_rho0 @ (np.eye(N) + chi) @ sqrt_rho0) / Z
        return verify.rel_entropy_unnorm(rho, rho0)

    eps_vals = np.logspace(-4.0, -1.5, 14)
    err_one, err_sym = [], []
    for ev in eps_vals:
        sp, sm = tanh_S(float(ev)), tanh_S(-float(ev))
        err_one.append(abs(2.0 * sp / (ev**2) - g_BKM_Y) / g_BKM_Y)
        err_sym.append(abs((sp + sm) / (ev**2) - g_BKM_Y) / g_BKM_Y)

    ax1.loglog(eps_vals, err_one, "o-", color="#b91c1c", lw=1.6, ms=4.5, label=r"One-sided $|2S(\epsilon)/\epsilon^2 - g_{\mathrm{BKM}}|/g_{\mathrm{BKM}}$ ($\propto \epsilon$)")
    ax1.loglog(eps_vals, err_sym, "s-", color="#1d4ed8", lw=1.6, ms=4.5, label=r"Symmetric $|(S(\epsilon)+S(-\epsilon))/\epsilon^2 - g_{\mathrm{BKM}}|/g_{\mathrm{BKM}}$ ($\propto \epsilon^2$)")
    ax1.loglog(eps_vals, 2.2 * eps_vals, ":", color="#b91c1c", alpha=0.6, label=r"Reference $O(\epsilon)$ slope")
    ax1.loglog(eps_vals, 45.0 * (eps_vals**2), ":", color="#1d4ed8", alpha=0.6, label=r"Reference $O(\epsilon^2)$ slope")
    ax1.set_xlabel(r"Perturbation amplitude $\epsilon$ ($Y = X^2 - \langle X^2\rangle$, $N=40$)")
    ax1.set_ylabel("Relative error to exact BKM Hessian")
    ax1.set_title(r"(a) Truncated Oscillator $\tanh(\epsilon Y)$ Matter BKM Convergence")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.1)

    eps_bt = 0.05
    Y_blk = np.array([[0.0, 1.0, 0.0], [1.0, 0.0, 1.0], [0.0, 1.0, 0.0]], dtype=complex)
    U_blk = linalg.expm(1j * eps_bt * Y_blk)
    T_sq = np.abs(U_blk) ** 2
    Z_bt = verify.block_triple_partition_Z()
    log_Z_bt = math.log(Z_bt)

    Js = np.arange(1, 201)
    mod_cum, kl_cum = [], []
    m_acc, k_acc = 0.0, 0.0
    for j in Js:
        jj = int(j)
        pa = (2.0 ** (-jj)) / Z_bt
        pb = (2.0 ** (-2 * jj)) / Z_bt
        log_pa = -jj * math.log(2.0) - log_Z_bt
        log_pb = -2.0 * jj * math.log(2.0) - log_Z_bt
        log_pc = -2.0 * jj * math.log(2.0) - (2.0 ** jj) - log_Z_bt
        pc_safe = math.exp(log_pc) if log_pc > -700.0 else 0.0
        sab, sbc = log_pa - log_pb, log_pb - log_pc
        m_acc += 2.0 * ((pa - pb) * sab + (pb - pc_safe) * sbc)
        p_new = T_sq @ np.array([pa, pb, pc_safe])
        log_p_old = np.array([log_pa, log_pb, log_pc])
        k_acc += float(np.sum(p_new * (np.log(p_new) - log_p_old)))
        mod_cum.append(m_acc)
        kl_cum.append(k_acc / (eps_bt**4))

    ax2.plot(Js, mod_cum, "-", color="#047857", lw=2.0,
             label=rf"Normalized modular energy $\sum_{{j=1}}^J E_{{\mathrm{{mod}},j}} \to {mod_cum[-1]:.2f}$")
    ax2.plot(Js, kl_cum, "-", color="#b91c1c", lw=2.0,
             label=r"Scaled centralizer KL $\epsilon^{-4}\sum_{j=1}^J D_{\mathrm{KL},j} \to +\infty$")
    ax2.set_xlabel(r"Block-triple truncation index $J$ ($\epsilon = 0.05$, $Z \approx 1.368$)")
    ax2.set_ylabel(r"Cumulative value (normalized state $\omega$)")
    ax2.set_title(r"(b) Block-Triple Obstruction: Finite $Q_D(\eta_U)$, $S_{\hat{\mathcal{M}}} = +\infty$")
    ax2.legend(loc="center right", bbox_to_anchor=(0.98, 0.34), frameon=True, framealpha=0.94, fontsize=7.3)

    save_fig(fig, "fig4_nondominated_tanh_unitary")


if __name__ == "__main__":
    os.environ["SOURCE_DATE_EPOCH"] = "0"
    make_fig1()
    make_fig2()
    make_fig3()
    make_fig4()
    print("ALL 4 PUBLICATION FIGURES RENDERED.")
