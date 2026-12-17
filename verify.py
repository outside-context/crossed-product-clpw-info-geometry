#!/usr/bin/env python3
"""
Standalone numerical verification suite for:
  "Exact Spectral Transfer Kernels and an Intrinsic Entropy-Precision Frontier
   in Modular Crossed-Product Observer Algebras"

Dependencies: Python 3.10+, numpy, scipy.
Design invariants:
  - ZERO bare `assert` statements; every check raises `VerificationError` and
    remains fully active under `python3 -B -O`.
  - Deterministic seeds and explicit tolerances across all seven focused verification suites.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy import integrate, linalg, optimize, special


class VerificationError(RuntimeError):
    """Raised whenever a mathematical or numerical invariant fails."""


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(f"CHECK FAILED: {msg}")


# =============================================================================
# Core Kernels and Scalar Primitives
# =============================================================================
def log_mean(a: float, b: float) -> float:
    """Logarithmic mean L(a, b) = (a - b) / (ln a - ln b) for a, b > 0."""
    if a <= 0.0 or b <= 0.0:
        return 0.0
    if abs(a - b) <= 1e-12 * max(a, b):
        u = (a - b) / (a + b)
        return 0.5 * (a + b) * (1.0 - (u * u) / 3.0 - (u**4) / 5.0)
    return (a - b) / (math.log(a) - math.log(b))


def K_eq(s: float) -> float:
    return min(1.0, math.exp(-s))


def K_sld(s: float) -> float:
    return 2.0 / (1.0 + math.exp(s))


def K_bkm(s: float) -> float:
    if abs(s) < 1e-12:
        return 1.0 - 0.5 * s + (s * s) / 12.0
    return s / math.expm1(s)


def K_rld(s: float) -> float:
    return 0.5 * (1.0 + math.exp(-s))


def K_eq_opt(s: float) -> float:
    return max(1.0, math.exp(-s))


def c_omega(omega: float) -> float:
    omega = abs(omega)
    if omega < 1e-7:
        return (omega**2) / 6.0 - (omega**4) / 180.0
    return omega * (math.sinh(omega) - omega) / (4.0 * math.sinh(0.5 * omega) ** 2)


def phi_kl(E: float) -> float:
    """Exponential-projection KL cost phi(E) = E - 1 - ln(E) >= 0."""
    check(E > 0.0, f"phi_kl requires E > 0, got {E}")
    return E - 1.0 - math.log(E)


def E_star_bound(delta: float) -> float:
    """Elementary three-term Lambert-W_{-1} upper bound E_*(Delta) = 1 + Delta + ln(1 + Delta + sqrt(2*Delta))."""
    check(delta >= 0.0, f"E_star_bound requires delta >= 0, got {delta}")
    return 1.0 + delta + math.log(1.0 + delta + math.sqrt(2.0 * delta))


def E_max_exact(delta: float) -> float:
    """Exact Lambert-W_{-1} energy ceiling solving E - 1 - ln(E) = delta (E >= 1) without float64 underflow."""
    check(delta >= 0.0, f"E_max_exact requires delta >= 0, got {delta}")
    if delta == 0.0:
        return 1.0
    hi = 2.0 * (delta + 2.0)
    return float(optimize.brentq(lambda E: E - 1.0 - math.log(E) - delta, 1.0, hi, xtol=1e-15, rtol=1e-15))


def R2_fs(x: float) -> float:
    """Faulkner-Speranza (arXiv:2405.00847, eq. (5.27)) scalar function R_2(x) = (x ln x + 1 - x)/(1 - x)^2."""
    check(x > 0.0, f"R2_fs requires x > 0, got {x}")
    if abs(x - 1.0) < 1e-7:
        dx = x - 1.0
        return 0.5 - dx / 6.0 + (dx**2) / 12.0
    return (x * math.log(x) + 1.0 - x) / ((1.0 - x) ** 2)


def binary_kl(p: float, q: float) -> float:
    check(0.0 < p < 1.0 and 0.0 < q < 1.0, f"binary_kl requires p,q in (0,1), got {p},{q}")
    return p * math.log(p / q) + (1.0 - p) * math.log((1.0 - p) / (1.0 - q))


def K_P_integral(P_fn, s: float, xmin: float = 0.0, xmax: float = math.inf) -> float:
    """Factorized transfer kernel K_P(s) = int P(u) P(u+s) / L(P(u), e^s P(u+s)) du."""
    if abs(s) < 1e-14:
        return 1.0
    es = math.exp(s)
    lo = max(xmin, xmin - s)
    hi = min(xmax, xmax - s) if math.isfinite(xmax) else math.inf
    if lo >= hi:
        return 0.0

    def integrand(u: float) -> float:
        p1 = P_fn(u)
        p2 = P_fn(u + s)
        if p1 <= 0.0 or p2 <= 0.0:
            return 0.0
        return (p1 * p2) / log_mean(p1, es * p2)

    if math.isfinite(lo) and math.isfinite(hi):
        val, _ = integrate.quad(integrand, lo, hi, epsabs=1e-13, epsrel=1e-12, limit=400)
        return float(val)
    if not math.isfinite(lo) and not math.isfinite(hi):
        v1, _ = integrate.quad(integrand, -math.inf, 0.0, epsabs=1e-13, epsrel=1e-12, limit=400)
        v2, _ = integrate.quad(integrand, 0.0, math.inf, epsabs=1e-13, epsrel=1e-12, limit=400)
        return float(v1 + v2)
    split = lo + 25.0
    v1, _ = integrate.quad(integrand, lo, split, epsabs=1e-13, epsrel=1e-12, limit=400)
    v2, _ = integrate.quad(integrand, split, math.inf, epsabs=1e-13, epsrel=1e-12, limit=400)
    return float(v1 + v2)


def K_P_opt_integral(P_fn, s: float, xmin: float = 0.0, xmax: float = math.inf) -> float:
    """Optimal recovery kernel K_P^opt(s) = (int L(P(v), e^s P(v+s)) dv)^{-1}."""
    if abs(s) < 1e-14:
        return 1.0
    es = math.exp(s)
    lo = max(xmin, xmin - s)
    hi = min(xmax, xmax - s) if math.isfinite(xmax) else math.inf
    if lo >= hi:
        return math.inf

    def integrand(v: float) -> float:
        p1 = P_fn(v)
        p2 = P_fn(v + s)
        if p1 <= 0.0 or p2 <= 0.0:
            return 0.0
        return log_mean(p1, es * p2)

    if math.isfinite(hi):
        val, _ = integrate.quad(integrand, lo, hi, epsabs=1e-13, epsrel=1e-12, limit=400)
    else:
        split = lo + 25.0
        v1, _ = integrate.quad(integrand, lo, split, epsabs=1e-13, epsrel=1e-12, limit=400)
        v2, _ = integrate.quad(integrand, split, math.inf, epsabs=1e-13, epsrel=1e-12, limit=400)
        val = v1 + v2
    check(val > 0.0, f"Degenerate dual overlap integral at s={s}")
    return float(1.0 / val)


def rel_entropy_unnorm(rho: np.ndarray, sig: np.ndarray) -> float:
    """Extended Umegaki relative entropy D_un(rho || sig) = Tr(rho(log rho - log sig) - (rho - sig))."""
    er, vr = linalg.eigh(rho)
    es, vs = linalg.eigh(sig)
    check(float(np.min(es)) > 0.0, f"Reference matrix not positive definite: min eig={np.min(es)}")
    check(float(np.min(er)) > -1e-12, f"State matrix has negative eigenvalue: min eig={np.min(er)}")
    er_clip = np.where(er > 1e-300, er, 1.0)
    log_rho = (vr * np.where(er > 1e-300, np.log(er_clip), 0.0)) @ vr.conj().T
    log_sig = (vs * np.log(es)) @ vs.conj().T
    return float(np.real(np.trace(rho @ (log_rho - log_sig)) - np.trace(rho - sig)))


def bkm_inner_matrix(eta1: np.ndarray, eta2: np.ndarray, sig: np.ndarray) -> float:
    """Exact matrix BKM inner product <eta1, eta2>_{BKM, sig} = Tr(eta1^* L_sig^{-1}(eta2))."""
    es, vs = linalg.eigh(sig)
    check(float(np.min(es)) > 0.0, "bkm_inner_matrix requires strictly positive sig")
    e1 = vs.conj().T @ eta1 @ vs
    e2 = vs.conj().T @ eta2 @ vs
    n = len(es)
    res = 0.0 + 0.0j
    for i in range(n):
        for j in range(n):
            res += np.conj(e1[i, j]) * e2[i, j] / log_mean(float(es[i]), float(es[j]))
    return float(np.real(res))


def symmetric_fd_upper_bound(c_norm: float, h: float) -> float:
    """Exact upper bound c^2 h^2 / (2(1 - c^2 h^2)) for (H_FD - H_theory) / H_theory."""
    ch2 = (c_norm * h) ** 2
    check(ch2 < 1.0, f"c*h must be < 1, got {c_norm * h}")
    return ch2 / (2.0 * (1.0 - ch2))


# =============================================================================
# SUITE 1: Equilibrium Kernel Ordering & Exact Discrete Charge-Fiber Frechet
# =============================================================================
def verify_equilibrium_ordering_and_frechet() -> dict:
    test_freqs = [-5.0, -1.2, -0.05, 0.05, 1.2, 5.0]
    min_level_gap = math.inf
    max_duality_err = 0.0
    max_ratio_err = 0.0
    for s in test_freqs:
        vals = [K_eq(s), K_sld(s), K_bkm(s), K_rld(s), K_eq_opt(s)]
        check(
            0.0 < vals[0] < vals[1] < vals[2] < vals[3] < vals[4],
            f"Equilibrium kernel ordering violated at s={s}",
        )
        min_level_gap = min(min_level_gap, min(vals[i + 1] - vals[i] for i in range(4)))
        d_err = abs(K_eq(s) * K_eq_opt(s) - math.exp(-s))
        max_duality_err = max(max_duality_err, d_err)
        check(d_err < 1e-14, f"Duality product failed at s={s}")
        exact_ratio = (1.0 - math.exp(-abs(s))) / abs(s)
        r_err = abs(K_eq(s) / K_bkm(s) - exact_ratio)
        max_ratio_err = max(max_ratio_err, r_err)
        check(r_err < 1e-14, f"Suppression ratio failed at s={s}")

    # Exact discrete charge-fiber Frechet 2nd derivative (pure and phase-randomized Gibbs)
    dK = 1.0
    Z_M = 1.0 + math.exp(-dK)
    p0, p1 = 1.0 / Z_M, math.exp(-dK) / Z_M
    dq = 0.05
    shift = int(round(dK / dq))
    N_q = 901
    P_gibbs = np.exp(-dq * np.arange(N_q))
    P_gibbs /= np.sum(P_gibbs)

    def frechet_hessian(coh_factor: float) -> float:
        total = 0.0
        for B in range(shift, N_q):
            p_hi, p_lo = float(P_gibbs[B]), float(P_gibbs[B - shift])
            total += 2.0 * (coh_factor**2) * (p_hi * p_lo) / log_mean(p0 * p_hi, p1 * p_lo)
        return total

    H_pure = frechet_hessian(1.0)
    H_exact = 2.0 / max(p0, p1)
    rel_err = abs(H_pure - H_exact) / H_exact
    check(rel_err < 1e-13, f"Pure Gibbs Frechet rel err = {rel_err}")

    sigma_t = 2.0
    coh = math.exp(-0.5 * (sigma_t * dK) ** 2)
    H_deph = frechet_hessian(coh)
    check(abs(H_deph - (coh**2) * H_exact) / H_exact < 1e-13, "Phase-randomized Gibbs scaling failed")

    return {
        "test_freqs": test_freqs,
        "min_ordering_gap": min_level_gap,
        "duality_prod_max_err": max_duality_err,
        "suppression_ratio_max_err": max_ratio_err,
        "H_pure_frechet": H_pure,
        "H_exact": H_exact,
        "frechet_rel_err": rel_err,
    }


# =============================================================================
# SUITE 2: Lattice Free-Scalar Rindler Spectral Checks (Fixed-Cutoff & Gap-Closing)
# =============================================================================
def lattice_rindler_data(L: int, mass: float = 0.25):
    N = 2 * L
    diag = np.full(N, mass**2 + 2.0)
    diag[0] = mass**2 + 1.0
    diag[-1] = mass**2 + 1.0
    off = np.full(N - 1, -1.0)
    K_mat = np.diag(diag) + np.diag(off, 1) + np.diag(off, -1)
    evals, evecs = linalg.eigh(K_mat)
    w = np.sqrt(evals)
    X_full = 0.5 * (evecs * (1.0 / w)) @ evecs.T
    P_full = 0.5 * (evecs * w) @ evecs.T
    X_A, P_A = X_full[L:, L:], P_full[L:, L:]
    ex, vx = linalg.eigh(X_A)
    X_half = (vx * np.sqrt(ex)) @ vx.T
    nu2, U = linalg.eigh(X_half @ P_A @ X_half)
    nu = np.sqrt(np.maximum(nu2, 0.25 + 1e-15))
    eps_k = np.log((nu + 0.5) / (nu - 0.5))
    idx = np.argsort(eps_k)
    eps_k, nu, U = eps_k[idx], nu[idx], U[:, idx]
    S_mat = X_half @ U * (1.0 / np.sqrt(nu))[None, :]
    return eps_k, nu, S_mat


def verify_lattice_rindler_spectral() -> dict:
    b_sin, L_sin = 2.0, 10.0
    P_sin2 = lambda x: (2.0 / L_sin) * math.sin(math.pi * (x - b_sin) / L_sin) ** 2 if b_sin <= x <= b_sin + L_sin else 0.0
    lam_exp = 0.25
    P_exp = lambda x: lam_exp * math.exp(-lam_exp * x) if x >= 0.0 else 0.0

    results = []
    max_kms_err = 0.0
    for L in [8, 16, 32, 64]:
        eps_k, _, S_mat = lattice_rindler_data(L, mass=0.25)
        f_vec = np.zeros(L)
        f_vec[0], f_vec[1], f_vec[2], f_vec[3] = 1.0, -0.5, 0.25, -0.125
        alpha = (S_mat.T @ f_vec) / math.sqrt(2.0)
        n_k = 1.0 / np.expm1(eps_k)
        s_pts = np.concatenate([eps_k, -eps_k])
        w_pts = np.concatenate([alpha**2 * (1.0 + n_k), alpha**2 * n_k])

        norm_sq = float(np.sum(w_pts))
        kms_err = abs(float(np.sum(np.exp(-s_pts) * w_pts)) - norm_sq) / norm_sq
        max_kms_err = max(max_kms_err, kms_err)
        check(kms_err < 1e-13, f"L={L}: KMS error {kms_err}")

        h_eq = float(np.sum([w * K_eq(float(s)) for s, w in zip(s_pts, w_pts)]))
        h_sld = float(np.sum([w * K_sld(float(s)) for s, w in zip(s_pts, w_pts)]))
        h_bkm = float(np.sum([w * K_bkm(float(s)) for s, w in zip(s_pts, w_pts)]))
        h_rld = float(np.sum([w * K_rld(float(s)) for s, w in zip(s_pts, w_pts)]))
        h_eq_opt = float(np.sum([w * K_eq_opt(float(s)) for s, w in zip(s_pts, w_pts)]))
        check(h_eq < h_sld < h_bkm < h_rld < h_eq_opt, f"L={L}: kernel ordering violated")

        w_pos = alpha**2 * (1.0 + n_k)
        k_sin2_pos = np.array([K_P_integral(P_sin2, float(e), b_sin, b_sin + L_sin) for e in eps_k])
        k_exp_pos = np.array([K_P_integral(P_exp, float(e), 0.0, math.inf) for e in eps_k])
        h_sin2 = float(np.sum(2.0 * w_pos * k_sin2_pos))
        h_exp = float(np.sum(2.0 * w_pos * k_exp_pos))
        check(h_sin2 < h_bkm and h_exp < h_bkm, f"L={L}: strict BKM contraction violated")

        bkm_w = np.array([w * K_bkm(float(s)) for s, w in zip(s_pts, w_pts)])
        C_y = float(np.sum([bw * c_omega(float(s)) for bw, s in zip(bkm_w, s_pts)]) / h_bkm)
        M2_y = float(np.sum(bkm_w * (s_pts**2)) / h_bkm)
        eps_sin2 = 1.0 - h_sin2 / h_bkm
        mu_sin2 = b_sin + 0.5 * L_sin
        lb_sin2 = float(np.sum([bw * c_omega(float(s)) / (mu_sin2 + 0.5 * abs(float(s))) ** 2 for bw, s in zip(bkm_w, s_pts)]) / h_bkm)
        ub_sin2 = (math.pi**2 / (L_sin**2)) * M2_y
        check(lb_sin2 <= eps_sin2 <= ub_sin2, f"L={L}: sin^2 deficit sandwich violated")

        results.append({
            "L": L, "eps_min": float(eps_k[0]), "kms_err": kms_err,
            "H_eq": h_eq, "g_SLD": h_sld, "g_BKM": h_bkm, "g_RLD": h_rld, "H_eq_opt": h_eq_opt,
            "H_eq_over_BKM": h_eq / h_bkm, "C_y": C_y, "M2_y": M2_y,
            "eps_sin2": eps_sin2, "lb_sin2": lb_sin2, "ub_sin2": ub_sin2,
        })

    check(abs(results[3]["H_eq_over_BKM"] - results[2]["H_eq_over_BKM"]) < 1e-6, "L=32->64 did not converge")

    mass_scan = []
    for m_val in [0.25, 0.05, 0.01, 0.002]:
        eps_k, _, S_mat = lattice_rindler_data(64, mass=m_val)
        f_vec = np.zeros(64)
        f_vec[0], f_vec[1], f_vec[2], f_vec[3] = 1.0, -0.5, 0.25, -0.125
        alpha = (S_mat.T @ f_vec) / math.sqrt(2.0)
        n_k = 1.0 / np.expm1(eps_k)
        s_pts = np.concatenate([eps_k, -eps_k])
        w_pts = np.concatenate([alpha**2 * (1.0 + n_k), alpha**2 * n_k])
        norm_sq = float(np.sum(w_pts))
        kms_err_m = abs(float(np.sum(np.exp(-s_pts) * w_pts)) - norm_sq) / norm_sq
        max_kms_err = max(max_kms_err, kms_err_m)
        check(kms_err_m < 1e-13, f"m={m_val}: KMS error {kms_err_m}")
        h_eq = float(np.sum([w * K_eq(float(s)) for s, w in zip(s_pts, w_pts)]))
        h_sld = float(np.sum([w * K_sld(float(s)) for s, w in zip(s_pts, w_pts)]))
        h_bkm = float(np.sum([w * K_bkm(float(s)) for s, w in zip(s_pts, w_pts)]))
        h_rld = float(np.sum([w * K_rld(float(s)) for s, w in zip(s_pts, w_pts)]))
        h_eq_opt = float(np.sum([w * K_eq_opt(float(s)) for s, w in zip(s_pts, w_pts)]))
        check(h_eq < h_sld < h_bkm < h_rld < h_eq_opt, f"m={m_val}: kernel ordering violated")
        min_gap_m = min(h_sld - h_eq, h_bkm - h_sld, h_rld - h_bkm, h_eq_opt - h_rld)
        mass_scan.append({
            "mass": m_val, "eps_min": float(eps_k[0]), "kms_err": kms_err_m,
            "ordering_min_gap": min_gap_m, "H_eq_over_BKM": h_eq / h_bkm,
        })

    check(mass_scan[-1]["eps_min"] < 0.75 < mass_scan[0]["eps_min"], "Gap-closing scan failed")
    return {"kms_max_err": max_kms_err, "fixed_mass_L": results, "gap_closing_mass": mass_scan}


# =============================================================================
# SUITE 3: Direct Fiber Hessian, Symmetric-FD Invariant, (4/3)c^3|eps|^3 & S_tau
# =============================================================================
def verify_fiber_taylor_and_tracial_identity() -> list[dict]:
    k = np.array([0.0, 0.7, 1.9])
    pi = np.exp(-k)
    pi /= np.sum(pi)
    Z_M = float(np.sum(np.exp(-k)))
    y = np.array([[0.0, 0.6, 0.35], [0.6, 0.0, -0.45], [0.35, -0.45, 0.0]], dtype=float)
    c_norm = float(linalg.norm(y, 2))
    g_half = np.diag(np.sqrt(pi))
    delta = g_half @ y @ g_half
    gamma = np.diag(pi)

    s_list, w_list = [], []
    for j in range(3):
        for l_idx in range(3):
            if abs(y[j, l_idx]) > 0.0:
                s_list.append(float(k[j] - k[l_idx]))
                w_list.append(float(abs(y[j, l_idx]) ** 2 * pi[l_idx]))

    def fiber_rel_and_tracial(P_fn, r_fn, eps: float, bmax: float) -> tuple[float, float]:
        def integrands(b: float) -> tuple[float, float]:
            active = [j for j in range(3) if b >= k[j] and P_fn(b - k[j]) > 0.0]
            if not active:
                return 0.0, 0.0
            m = len(active)
            R0 = np.zeros((m, m))
            Re = np.zeros((m, m))
            for ai, j in enumerate(active):
                pj = P_fn(b - k[j])
                R0[ai, ai] = pi[j] * pj
                for al, l_idx in enumerate(active):
                    pl = P_fn(b - k[l_idx])
                    coh = 1.0 if j == l_idx else r_fn(b - k[j], b - k[l_idx])
                    Re[ai, al] = (gamma[j, l_idx] + eps * delta[j, l_idx]) * coh * math.sqrt(pj * pl)
            evals_e = np.maximum(linalg.eigvalsh(Re), 1e-300)
            tr_re_log_re = float(np.sum(evals_e * np.log(evals_e)))
            tr_re_log_r0 = float(np.sum(np.diag(Re) * np.log(np.diag(R0))))
            return tr_re_log_re - tr_re_log_r0, -(tr_re_log_re + (b - math.log(Z_M)) * float(np.trace(Re)))

        if math.isfinite(bmax):
            pts = [p for p in sorted(set([0.0, 0.7, 1.9, 2.0, 2.7, 3.9, 12.0, 12.7, 13.9])) if p < bmax]
            r_val, _ = integrate.quad(lambda b: integrands(b)[0], 0.0, bmax, points=pts, epsabs=1e-14, epsrel=1e-12, limit=400)
            t_val, _ = integrate.quad(lambda b: integrands(b)[1], 0.0, bmax, points=pts, epsabs=1e-14, epsrel=1e-12, limit=400)
            return float(r_val), float(t_val)
        pts_lo = [0.0, 0.7, 1.9]
        r_lo, _ = integrate.quad(lambda b: integrands(b)[0], 0.0, 20.0, points=pts_lo, epsabs=1e-14, epsrel=1e-12, limit=400)
        r_hi, _ = integrate.quad(lambda b: integrands(b)[0], 20.0, math.inf, epsabs=1e-14, epsrel=1e-12, limit=400)
        t_lo, _ = integrate.quad(lambda b: integrands(b)[1], 0.0, 20.0, points=pts_lo, epsabs=1e-14, epsrel=1e-12, limit=400)
        t_hi, _ = integrate.quad(lambda b: integrands(b)[1], 20.0, math.inf, epsabs=1e-14, epsrel=1e-12, limit=400)
        return float(r_lo + r_hi), float(t_lo + t_hi)

    clocks = [
        ("Exp(0.25) [unbounded]", lambda x: 0.25 * math.exp(-0.25 * x) if x >= 0.0 else 0.0, lambda x1, x2: 1.0, 0.0, math.inf, math.inf),
        ("Pareto 2/(1+x)^3 [unbounded]", lambda x: 2.0 / (1.0 + x) ** 3 if x >= 0.0 else 0.0, lambda x1, x2: 1.0, 0.0, math.inf, math.inf),
        ("Compact sin^2([2,12]) [non-inv]", lambda x: 0.2 * math.sin(math.pi * (x - 2.0) / 10.0) ** 2 if 2.0 <= x <= 12.0 else 0.0, lambda x1, x2: 1.0, 2.0, 12.0, 16.0),
        ("Mixed phase-rand sin^2 (sig=0.5)", lambda x: 0.2 * math.sin(math.pi * (x - 2.0) / 10.0) ** 2 if 2.0 <= x <= 12.0 else 0.0, lambda x1, x2: math.exp(-0.5 * (0.5**2) * (x1 - x2) ** 2), 2.0, 12.0, 16.0),
    ]

    eps_fd = 1e-3
    fd_ub = symmetric_fd_upper_bound(c_norm, eps_fd)
    out = []
    for name, P_fn, r_fn, xmin, xmax, bmax in clocks:
        H_theory = sum(w_v * (r_fn(s_v, 0.0) ** 2) * K_P_integral(P_fn, s_v, xmin, xmax) for s_v, w_v in zip(s_list, w_list))
        S_plus, _ = fiber_rel_and_tracial(P_fn, r_fn, eps_fd, bmax)
        S_minus, _ = fiber_rel_and_tracial(P_fn, r_fn, -eps_fd, bmax)
        H_fd = (S_plus + S_minus) / (eps_fd**2)
        signed_rel = (H_fd - H_theory) / H_theory
        check(
            0.0 < signed_rel <= fd_ub + 1e-11,
            f"{name}: signed FD rel diff {signed_rel:+.3e} outside (0, {fd_ub:.3e}]",
        )
        max_ratio = 0.0
        for eps_t in [0.05, 0.10, 0.20]:
            check(eps_t <= 1.0 / (2.0 * c_norm), "eps_t > 1/(2c)")
            S_t, _ = fiber_rel_and_tracial(P_fn, r_fn, eps_t, bmax)
            rem = abs(S_t - 0.5 * (eps_t**2) * H_theory)
            bound = (4.0 / 3.0) * (c_norm**3) * (eps_t**3)
            check(rem <= bound, f"{name}: cubic remainder {rem} > {bound}")
            max_ratio = max(max_ratio, rem / bound)

        _, Stau_0 = fiber_rel_and_tracial(P_fn, r_fn, 0.0, bmax)
        S_02, Stau_02 = fiber_rel_and_tracial(P_fn, r_fn, 0.20, bmax)
        all_orders_err = abs((Stau_02 - Stau_0) + S_02)
        check(all_orders_err < 1e-10, f"{name}: all-orders S_tau error {all_orders_err}")
        out.append({
            "clock": name, "H_theory": H_theory, "H_fd": H_fd,
            "signed_rel_diff": signed_rel, "fd_ub_exact": fd_ub,
            "max_ratio_to_4_3_c3_eps3": max_ratio, "all_orders_Stau_err": all_orders_err,
        })
    return out


# =============================================================================
# SUITE 4: Correlated 3x3 Block Hessian & All-Orders Alternating-Dressing Cloaking
# =============================================================================
def verify_correlated_3x3_hessian_and_cloaking() -> dict:
    k = np.array([0.0, 0.7, 1.9])
    p = np.exp(-k); p /= np.sum(p); k = -np.log(p)
    d = len(k)
    a_clk, b_clk = 1.0, 9.0
    L_clk = b_clk - a_clk
    P_fn = lambda x: (2.0 / L_clk) * math.sin(math.pi * (x - a_clk) / L_clk) ** 2 if a_clk < x < b_clk else 0.0
    f_fn = lambda x: math.sqrt(P_fn(x))

    y = np.array([[0.0, 0.5 + 0.2j, -0.3j], [0.5 - 0.2j, 0.0, 0.4], [0.3j, 0.4, 0.0]], dtype=complex)
    w = np.array([[0.0, 0.3 - 0.4j, 0.25 + 0.1j], [0.3 + 0.4j, 0.0, -0.35j], [0.25 - 0.1j, 0.35j, 0.0]], dtype=complex)
    mean_tanh, _ = integrate.quad(lambda x: P_fn(x) * math.tanh(0.4 * (x - 5.0)), a_clk, b_clk, epsabs=1e-14, epsrel=1e-12)
    phi_fn = lambda x: (math.tanh(0.4 * (x - 5.0)) - mean_tanh) + 1j * (0.6 * math.cos(0.4 * x))
    h_fn = lambda x: float(np.real(phi_fn(x)))
    breaks = sorted({k_i + edge for k_i in k for edge in (a_clk, b_clk)})

    def fiber_state_S(eps1: float, eps2: float, eps3: float, b: float) -> tuple[float, float]:
        xs = b - k
        idx = np.where((xs > a_clk + 1e-14) & (xs < b_clk - 1e-14))[0]
        if len(idx) == 0:
            return 0.0, 0.0
        x_act, k_act = xs[idx], k[idx]
        Af = np.array([math.exp(-0.5 * ki) * f_fn(x) for ki, x in zip(k_act, x_act)], dtype=complex)
        sig = np.diag(np.abs(Af) ** 2)
        y_sub, w_sub = y[np.ix_(idx, idx)], w[np.ix_(idx, idx)]
        phi_vec = np.array([phi_fn(x) for x in x_act], dtype=complex)
        h_vec = np.array([h_fn(x) for x in x_act], dtype=float)
        B = 0.5 * eps1 * y_sub + 0.5 * eps2 * (phi_vec[:, None] * w_sub) + 0.5 * eps3 * np.diag(h_vec)
        V = Af[:, None] * (np.eye(len(idx), dtype=complex) + B)
        rho = V @ V.conj().T
        return float(np.real(np.trace(rho))), rel_entropy_unnorm(rho, sig)

    def global_S(eps1: float, eps2: float, eps3: float) -> float:
        Z, Dun = 0.0, 0.0
        for lo, hi in zip(breaks[:-1], breaks[1:]):
            if hi - lo < 1e-14:
                continue
            z1, _ = integrate.quad(lambda bb: fiber_state_S(eps1, eps2, eps3, bb)[0], lo, hi, epsabs=1e-13, epsrel=1e-11)
            d1, _ = integrate.quad(lambda bb: fiber_state_S(eps1, eps2, eps3, bb)[1], lo, hi, epsabs=1e-13, epsrel=1e-11)
            Z += z1; Dun += d1
        return (Dun + Z - 1.0) / Z - math.log(Z)

    h_fd = 1e-3
    H_MM_fd = (global_S(h_fd, 0.0, 0.0) + global_S(-h_fd, 0.0, 0.0)) / (h_fd**2)
    H_EE_fd = (global_S(0.0, h_fd, 0.0) + global_S(0.0, -h_fd, 0.0)) / (h_fd**2)
    H_CC_fd = (global_S(0.0, 0.0, h_fd) + global_S(0.0, 0.0, -h_fd)) / (h_fd**2)
    H_ME_fd = (global_S(h_fd, h_fd, 0.0) - global_S(h_fd, -h_fd, 0.0) - global_S(-h_fd, h_fd, 0.0) + global_S(-h_fd, -h_fd, 0.0)) / (4.0 * h_fd**2)
    H_MC_fd = (global_S(h_fd, 0.0, h_fd) - global_S(h_fd, 0.0, -h_fd) - global_S(-h_fd, 0.0, h_fd) + global_S(-h_fd, 0.0, -h_fd)) / (4.0 * h_fd**2)
    H_EC_fd = (global_S(0.0, h_fd, h_fd) - global_S(0.0, h_fd, -h_fd) - global_S(0.0, -h_fd, h_fd) + global_S(0.0, -h_fd, -h_fd)) / (4.0 * h_fd**2)

    def K_ME_s(s: float) -> complex:
        lo, hi = max(a_clk, a_clk - s), min(b_clk, b_clk - s)
        if hi <= lo:
            return 0.0j
        vr, _ = integrate.quad(lambda u: float(np.real(0.5 * (phi_fn(u) + np.conj(phi_fn(u + s))))) * P_fn(u) * P_fn(u + s) / log_mean(P_fn(u), math.exp(s) * P_fn(u + s)), lo, hi, epsabs=1e-13, epsrel=1e-11)
        vi, _ = integrate.quad(lambda u: float(np.imag(0.5 * (phi_fn(u) + np.conj(phi_fn(u + s))))) * P_fn(u) * P_fn(u + s) / log_mean(P_fn(u), math.exp(s) * P_fn(u + s)), lo, hi, epsabs=1e-13, epsrel=1e-11)
        return vr + 1j * vi

    def K_EE_s(s: float) -> float:
        lo, hi = max(a_clk, a_clk - s), min(b_clk, b_clk - s)
        if hi <= lo:
            return 0.0
        v, _ = integrate.quad(lambda u: 0.25 * abs(phi_fn(u) + np.conj(phi_fn(u + s))) ** 2 * P_fn(u) * P_fn(u + s) / log_mean(P_fn(u), math.exp(s) * P_fn(u + s)), lo, hi, epsabs=1e-13, epsrel=1e-11)
        return v

    H_MM_th = sum(abs(y[i, j]) ** 2 * p[j] * K_P_integral(P_fn, k[i] - k[j], a_clk, b_clk) for i in range(d) for j in range(d))
    H_ME_th = float(np.real(sum(np.conj(y[i, j]) * w[i, j] * p[j] * K_ME_s(k[i] - k[j]) for i in range(d) for j in range(d))))
    H_EE_th = sum(abs(w[i, j]) ** 2 * p[j] * K_EE_s(k[i] - k[j]) for i in range(d) for j in range(d))
    H_CC_th, _ = integrate.quad(lambda x: P_fn(x) * h_fn(x) ** 2, a_clk, b_clk, epsabs=1e-13, epsrel=1e-11)

    check(abs(H_MM_fd - H_MM_th) < 1e-6, f"H_MM mismatch: {H_MM_fd} vs {H_MM_th}")
    check(abs(H_ME_fd - H_ME_th) < 1e-6, f"H_ME mismatch: {H_ME_fd} vs {H_ME_th}")
    check(abs(H_EE_fd - H_EE_th) < 1e-6, f"H_EE mismatch: {H_EE_fd} vs {H_EE_th}")
    check(abs(H_CC_fd - H_CC_th) < 1e-6, f"H_CC mismatch: {H_CC_fd} vs {H_CC_th}")
    check(abs(H_MC_fd) < 1e-6 and abs(H_EC_fd) < 1e-6, f"Clock decoupling failed: H_MC={H_MC_fd}, H_EC={H_EC_fd}")
    check(abs(H_ME_th) > 1e-4, "H_ME unexpectedly zero")
    H_schur = H_MM_th - (H_ME_th**2) / H_EE_th
    check(H_schur < H_MM_th, "Schur complement not strictly below H_MM")

    # All-orders alternating-dressing commutant invariance at s0 = 1.2
    s0 = 1.2
    coth_val = 1.0 / math.tanh(0.5 * s0)
    r_cloak = lambda x: coth_val * (1.0 if int(math.floor(x / s0)) % 2 == 0 else -1.0)
    e_r = sum((1.0 if n % 2 == 0 else -1.0) * coth_val * (math.exp(-n * s0) - math.exp(-(n + 1) * s0)) for n in range(200))
    check(abs(e_r - 1.0) < 1e-14, f"Commutant invariance E[r] != 1: {e_r}")

    p2 = np.array([1.0, math.exp(-s0)]); p2 /= np.sum(p2); k2 = -np.log(p2)
    y2 = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    max_op_norm = 0.0
    for b_val in np.linspace(k2[1] + 0.05, k2[1] + 8.0, 200):
        x0, x1 = b_val - k2[0], b_val - k2[1]
        Af = np.array([math.exp(-0.5 * (k2[0] + x0)), math.exp(-0.5 * (k2[1] + x1))])
        rv = np.array([r_cloak(x0), r_cloak(x1)])
        eta_M = (Af[:, None] * y2) * Af[None, :]
        eta_yr = 0.5 * (rv[:, None] * eta_M + eta_M * rv[None, :])
        max_op_norm = max(max_op_norm, float(linalg.norm(eta_yr)))
    check(max_op_norm < 1e-15, f"Commutant-invariant tangent norm nonzero: {max_op_norm}")

    return {
        "H_MM_th": H_MM_th, "H_ME_th": H_ME_th, "H_EE_th": H_EE_th, "H_CC_th": H_CC_th,
        "err_MM": abs(H_MM_fd - H_MM_th), "err_ME": abs(H_ME_fd - H_ME_th),
        "err_EE": abs(H_EE_fd - H_EE_th), "err_CC": abs(H_CC_fd - H_CC_th),
        "H_MC_fd": H_MC_fd, "H_EC_fd": H_EC_fd, "H_Schur": H_schur,
        "cloak_E_r": e_r, "cloak_max_norm": max_op_norm,
    }


# =============================================================================
# SUITE 5: Optimal Observed Recovery Kernel, Araki-Gibbs FD, & 200 Entangled Tangents
# =============================================================================
def verify_optimal_recovery_and_bandwidth() -> dict:
    s0 = 1.2
    clocks = {
        "Exp(1.0)": (lambda x: math.exp(-x) if x >= 0 else 0.0, 1.0, (0.0, math.inf)),
        "Exp(0.35)": (lambda x: 0.35 * math.exp(-0.35 * x) if x >= 0 else 0.0, 1.0 / 0.35, (0.0, math.inf)),
        "sin^2([1,9])": (lambda x: 0.25 * math.sin(math.pi * (x - 1.0) / 8.0) ** 2 if 1.0 <= x <= 9.0 else 0.0, 5.0, (1.0, 9.0)),
        "Pareto": (lambda x: 2.0 / (1.0 + x) ** 3 if x >= 0 else 0.0, 1.0, (0.0, math.inf)),
    }
    clock_summary = {}
    for name, (P_fn, E_C, (a_dom, b_dom)) in clocks.items():
        k_p = K_P_integral(P_fn, s0, a_dom, b_dom)
        k_opt = K_P_opt_integral(P_fn, s0, a_dom, b_dom)
        delta_opt = 1.0 - K_bkm(s0) / k_opt
        lb = (abs(s0) * math.tanh(abs(s0) / 4.0)) / (4.0 * (E_C + 0.5 * abs(s0)) ** 2)
        check(k_p < K_bkm(s0) < k_opt, f"{name}: K_P < K_BKM < K_opt violated")
        check(delta_opt >= lb, f"{name}: Delta_opt {delta_opt} < LB {lb}")
        clock_summary[name] = {"K_P": k_p, "K_opt": k_opt, "Delta_opt": delta_opt, "LB": lb, "margin": delta_opt / lb}

    # Direct fiber Araki-Gibbs exponential perturbation on unbounded Exp(0.35)
    k3 = np.array([0.0, 0.7, 1.9])
    p3 = np.exp(-k3); p3 /= np.sum(p3); k3 = -np.log(p3)
    a_op = np.array([[0.0, 0.4 + 0.1j, -0.2j], [0.4 - 0.1j, 0.0, 0.5], [0.2j, 0.5, 0.0]], dtype=complex)
    P_exp = lambda x: 0.35 * math.exp(-0.35 * x) if x >= 0 else 0.0

    def araki_fiber(eps: float, b: float) -> tuple[float, float]:
        xs = b - k3
        idx = np.where(xs > 0.0)[0]
        if len(idx) == 0:
            return 0.0, 0.0
        c_b = 0.35 * math.exp(-0.35 * b)
        if c_b <= 1e-250:
            return 0.0, 0.0
        k_act = k3[idx]
        sig_u = np.diag(np.exp(-0.65 * k_act))
        rho_u = linalg.expm(np.diag(-0.65 * k_act) + eps * a_op[np.ix_(idx, idx)])
        return c_b * float(np.real(np.trace(rho_u))), c_b * rel_entropy_unnorm(rho_u, sig_u)

    def araki_S(eps: float) -> float:
        breaks = sorted(k3.tolist()) + [25.0]
        Z, Dun = 0.0, 0.0
        for lo, hi in zip(breaks[:-1], breaks[1:]):
            z1, _ = integrate.quad(lambda bb: araki_fiber(eps, bb)[0], lo, hi, epsabs=1e-13, epsrel=1e-11)
            d1, _ = integrate.quad(lambda bb: araki_fiber(eps, bb)[1], lo, hi, epsabs=1e-13, epsrel=1e-11)
            Z += z1; Dun += d1
        z_t, _ = integrate.quad(lambda bb: araki_fiber(eps, bb)[0], 25.0, math.inf, epsabs=1e-13, epsrel=1e-11)
        d_t, _ = integrate.quad(lambda bb: araki_fiber(eps, bb)[1], 25.0, math.inf, epsabs=1e-13, epsrel=1e-11)
        Z += z_t; Dun += d_t
        return (Dun + Z - 1.0) / Z - math.log(Z)

    h_fd = 1e-3
    H_araki_fd = (araki_S(h_fd) + araki_S(-h_fd)) / (h_fd**2)
    H_araki_th = sum(
        abs(a_op[i, j]) ** 2 * p3[j] * math.exp(-(k3[i] - k3[j])) / K_P_opt_integral(P_exp, k3[i] - k3[j], 0.0, math.inf)
        for i in range(3) for j in range(3) if abs(a_op[i, j]) > 0.0
    )
    araki_rel_err = abs(H_araki_fd - H_araki_th) / H_araki_th
    check(araki_rel_err < 1e-6, f"Araki-Gibbs FD rel err {araki_rel_err}")

    # Adversarial 200-trial random entangled tangents on discrete clock lattice
    M_clk = 30
    s_lat = 0.5
    grid = np.arange(M_clk, dtype=float)
    P_lat = (grid + 1.0) ** 2 * np.exp(-0.35 * grid)
    P_lat /= np.sum(P_lat)
    p_m = np.array([1.0, math.exp(-s_lat)]); p_m /= np.sum(p_m)
    L_vec = np.array([log_mean(float(P_lat[n]), math.exp(s_lat) * float(P_lat[n + 1])) for n in range(M_clk - 1)])
    int_L_lat = float(np.sum(L_vec))
    H_opt_lat = 2.0 * p_m[0] / int_L_lat
    g_BKM_lat = 2.0 * p_m[0] * K_bkm(s_lat)
    H_prod_lat = 2.0 * p_m[0] * float(np.sum((P_lat[:-1] * P_lat[1:]) / L_vec))
    check(H_prod_lat < g_BKM_lat < H_opt_lat, "Lattice H_prod < g_BKM < H_opt violated")

    M_opt = L_vec / int_L_lat
    H_achieved = 2.0 * p_m[0] * float(np.sum((M_opt**2) / L_vec))
    check(abs(H_achieved - H_opt_lat) < 1e-13, "Optimal recovery did not saturate H_opt")

    rng = np.random.default_rng(20261215)
    min_rand = math.inf
    for _ in range(200):
        raw = rng.normal(size=M_clk - 1) + 1j * rng.normal(size=M_clk - 1)
        dM = 0.05 * M_opt * raw
        dM -= np.sum(dM) * M_opt
        M_rand = M_opt + dM
        check(abs(np.sum(M_rand) - 1.0) < 1e-13, "Dressed response constraint drifted")
        H_rand = 2.0 * p_m[0] * float(np.sum((np.abs(M_rand) ** 2) / L_vec))
        check(H_rand >= H_opt_lat - 1e-13, f"Entangled tangent beat H_opt: {H_rand} < {H_opt_lat}")
        min_rand = min(min_rand, H_rand)
    check(min_rand < 1.02 * H_opt_lat, "Random trials did not tightly probe near H_opt")

    return {
        "clocks": clock_summary,
        "araki_fd": H_araki_fd, "araki_th": H_araki_th, "araki_rel_err": araki_rel_err,
        "lattice_random_seed": 20261215,
        "lattice_H_prod": H_prod_lat, "lattice_g_BKM": g_BKM_lat, "lattice_H_opt": H_opt_lat,
        "lattice_opt_err": abs(H_achieved - H_opt_lat), "lattice_min_200_random": min_rand,
    }


# =============================================================================
# SUITE 6: Intrinsic CLPW Generalized-Entropy-Deficit Frontier & Gamma-3 / Airy
# =============================================================================
def verify_clpw_entropy_deficit_frontier() -> dict:
    # 1. Exact harmonic-divergence weight identity
    max_def_err = 0.0
    for om in (0.1, 1.0, 3.0, 6.0):
        aa, cc = math.exp(om) / (1.0 + math.exp(om)), 1.0 / (1.0 + math.exp(om))
        wb = 1.0 / log_mean(aa, cc)
        val, _ = integrate.quad(lambda t: t * (1.0 - t) / (wb * (aa * (1.0 - t) + cc * t)), 0.0, 1.0, epsabs=1e-14, epsrel=1e-12)
        err = abs(val - c_omega(om) / (om * om))
        max_def_err = max(max_def_err, err)
        check(err < 1e-13, f"Harmonic deficit identity failed at omega={om}: {err}")

    # 1b. Exact Faulkner-Speranza (arXiv:2405.00847 eq. 5.27-5.28) kernel-level identity:
    # Under BKM duality K_BKM(s) d mu_y(s) = K_BKM^vee(s) d mu_h(s) (where K_BKM^vee(s) = (1 - e^{-s})/s),
    # the KMS-symmetrized Faulkner-Speranza kernel (1/2 - Delta R_2(Delta)) equals (1/2) * c(|s|) * K_BKM^vee(s) identically.
    max_fs_kernel_err = 0.0
    for s_fs in (-5.0, -2.0, -1.0, -0.5, -0.05, 0.05, 0.5, 1.0, 2.0, 5.0):
        f_plus = 0.5 - math.exp(-s_fs) * R2_fs(math.exp(-s_fs))
        f_minus = 0.5 - math.exp(s_fs) * R2_fs(math.exp(s_fs))
        fs_sym = 0.5 * (f_plus + math.exp(-s_fs) * f_minus)
        k_bkm_vee = (1.0 - math.exp(-s_fs)) / s_fs
        ours_half = 0.5 * c_omega(s_fs) * k_bkm_vee
        fs_err = abs(fs_sym - ours_half)
        max_fs_kernel_err = max(max_fs_kernel_err, fs_err)
        check(fs_err < 1e-13, f"Faulkner-Speranza kernel identity failed at s={s_fs}: {fs_err}")

    # 2. Exact Lambert-W_{-1} and elementary three-term E_*(Delta) bound across dense grid Delta in [0, 1e4]
    max_lambert_excess = 0.0
    max_lambert_at_delta = 0.0
    delta_grid = np.concatenate(([0.0], np.geomspace(1e-5, 1e4, 2000)))
    for d_val in delta_grid:
        d_f = float(d_val)
        e_ex = E_max_exact(d_f)
        e_st = E_star_bound(d_f)
        check(e_st >= e_ex - 1e-12, f"E_star < E_max at Delta={d_f}: {e_st} < {e_ex}")
        check(phi_kl(e_st) >= d_f - 1e-12, f"phi(E_star) < Delta at Delta={d_f}")
        gap = e_st - e_ex
        if gap > max_lambert_excess:
            max_lambert_excess = gap
            max_lambert_at_delta = d_f
    check(0.128 < max_lambert_excess < 0.129, f"Unexpected global max(E_* - E_max): {max_lambert_excess}")

    # 3. Near-empty-de Sitter exact two-step perturbation pinning and sharp first-order slope
    s_ds = 1.0
    q_ds = math.exp(-s_ds)
    slope_th = math.sqrt((math.exp(s_ds) - 1.0) / 2.0)
    near_ds_rows = []
    for delta in [1e-4, 1e-3, 1e-2, 0.05]:
        c0 = 1.0 - delta * q_ds
        c1 = 1.0 + delta * (1.0 - q_ds)
        p_tail = q_ds * c1
        ds_val = binary_kl(p_tail, q_ds)
        L01 = log_mean(c0, c1)
        ratio_KP = (1.0 - q_ds) * (c0 * c1 / L01) + q_ds * c1
        ratio_Kt = (1.0 - q_ds) * L01 + q_ds * c1
        tail_bound = 0.5 * (1.0 + math.exp(s_ds) * p_tail)
        pinsker_bound = 1.0 + math.exp(s_ds) * math.sqrt(ds_val / 8.0)
        check(ratio_KP <= ratio_Kt <= tail_bound + 1e-14, f"Near-dS tail pinning violated at delta={delta}")
        check(tail_bound <= pinsker_bound + 1e-14, f"Near-dS Pinsker pinning violated at delta={delta}")
        near_ds_rows.append({
            "delta": delta, "Delta_S": ds_val,
            "emp_slope_KP": (ratio_KP - 1.0) / math.sqrt(ds_val),
            "emp_slope_Kt": (ratio_Kt - 1.0) / math.sqrt(ds_val),
        })
    slope_err = abs(near_ds_rows[0]["emp_slope_Kt"] - slope_th) / slope_th
    check(slope_err < 1e-4, f"Near-dS sharp slope mismatch: {slope_err}")

    # 4. Pythagorean identity & CLPW frontier across Exp, Gamma-3, compact sin^2, and Airy ground state
    euler_gamma = 0.5772156649015329
    c1 = c_omega(1.0)
    b1 = 0.25 * math.tanh(0.25)
    kbkm1 = K_bkm(1.0)
    a1 = float(special.ai_zeros(1)[0][0])  # -2.338107410459767
    ai_p_a1 = float(special.airy(a1)[1])
    E_Ai1 = 2.0 * abs(a1) / 3.0
    airy_unc_prod = (16.0 / 27.0) * (abs(a1) ** 3)
    check(abs(airy_unc_prod - 7.57442367) < 1e-6, f"Airy uncertainty product unexpected: {airy_unc_prod}")

    # Numerical differential entropy of unit Airy ground state P_1(u) = (Ai(u+a1)/Ai'(a1))^2
    u_ai = np.linspace(0.0, 28.0, 30000)
    p_ai1 = (special.airy(u_ai + a1)[0] / ai_p_a1) ** 2
    norm_ai = float(np.trapezoid(p_ai1, u_ai))
    mean_ai = float(np.trapezoid(u_ai * p_ai1, u_ai))
    check(abs(norm_ai - 1.0) < 1e-10 and abs(mean_ai - E_Ai1) < 1e-8, "Airy ground state normalization failed")
    H_Ai1 = float(-np.trapezoid(np.where(p_ai1 > 1e-300, p_ai1 * np.log(np.where(p_ai1 > 1e-300, p_ai1, 1.0)), 0.0), u_ai))
    c_Ai = (1.0 + math.log(E_Ai1)) - H_Ai1 - 1.0  # Delta S = E_C - ln(E_C) + c_Ai

    # Check exact closed-form Delta S and universal CLPW frontier at E_C = 10 and E_C = 30
    frontier_rows = {}
    for EC_val in [10.0, 30.0]:
        T_g3 = EC_val / 3.0
        L_sin = 2.0 * EC_val
        sc_ai = EC_val / E_Ai1
        families = [
            ("Exp", lambda x, l=1.0 / EC_val: l * math.exp(-l * x) if x >= 0 else 0.0, 0.0, math.inf, phi_kl(EC_val)),
            ("Gamma3", lambda x, T=T_g3: 0.5 * ((x / T) ** 2) * math.exp(-x / T) / T if x > 0 else 0.0, 0.0, math.inf, EC_val - math.log(EC_val) + math.log(1.5) - 2.0 * euler_gamma),
            ("sin2", lambda x, L=L_sin: (2.0 / L) * math.sin(math.pi * x / L) ** 2 if 0.0 < x < L else 0.0, 0.0, L_sin, EC_val - math.log(EC_val) + (1.0 - 2.0 * math.log(2.0))),
            ("Airy", lambda x, sc=sc_ai: ((float(special.airy(x / sc + a1)[0]) / ai_p_a1) ** 2) / sc if x > 0 else 0.0, 0.0, 10.0 * EC_val, EC_val - math.log(EC_val) + c_Ai),
        ]
        row = {}
        for name, pdf, lo_x, hi_x, ds_exact in families:
            check(ds_exact >= phi_kl(EC_val) - 1e-12, f"Pythagorean bound violated for {name} at E_C={EC_val}")
            # Verify sin^2 exact KL formula against direct numerical quadrature
            if name == "sin2":
                ds_num, _ = integrate.quad(lambda x: pdf(x) * (math.log(pdf(x)) + x) if pdf(x) > 0 else 0.0, 0.0, L_sin, epsabs=1e-12, epsrel=1e-11, limit=300)
                check(abs(ds_num - ds_exact) < 1e-10, f"sin^2 Delta S quadrature mismatch: {ds_num} vs {ds_exact}")
            eps_p = 1.0 - K_P_integral(pdf, 1.0, lo_x, hi_x) / kbkm1
            k_opt = K_P_opt_integral(pdf, 1.0, lo_x, hi_x)
            d_opt = 1.0 - kbkm1 / k_opt
            e_st = E_star_bound(ds_exact)
            lb_eps_clpw = c1 / ((e_st + 0.5) ** 2)
            lb_dopt_clpw = b1 / ((e_st + 0.5) ** 2)
            check(eps_p >= lb_eps_clpw - 1e-12, f"CLPW factorized frontier violated for {name} at E_C={EC_val}")
            check(d_opt >= lb_dopt_clpw - 1e-12, f"CLPW optimal frontier violated for {name} at E_C={EC_val}")
            # Also check target-precision log-shift lower bound
            ds_lb_eps = phi_kl(math.sqrt(c1 / eps_p) - 0.5)
            ds_lb_dopt = phi_kl(math.sqrt(b1 / d_opt) - 0.5)
            check(ds_exact >= ds_lb_eps - 1e-12, f"CLPW log-shift factorized LB violated for {name}")
            check(ds_exact >= ds_lb_dopt - 1e-12, f"CLPW log-shift optimal LB violated for {name}")
            row[name] = {
                "Delta_S": ds_exact, "eps": eps_p, "Delta_opt": d_opt,
                "CLPW_LB_eps": lb_eps_clpw, "CLPW_LB_dopt": lb_dopt_clpw,
            }
        # Confirm Airy beats Gamma-3 which beats sin^2 at E_C = 30
        if EC_val == 30.0:
            check(row["Airy"]["eps"] < row["Gamma3"]["eps"] < row["sin2"]["eps"], "Expected Airy < Gamma3 < sin2 factorized ordering at E_C=30")
            check(row["Airy"]["Delta_opt"] < row["Gamma3"]["Delta_opt"] < row["sin2"]["Delta_opt"], "Expected Airy < Gamma3 < sin2 optimal ordering at E_C=30")
        frontier_rows[f"EC={int(EC_val)}"] = row

    # 5. Unconditional Gamma-3 clock check (T = 2..16, s0 = 1.5)
    s0 = 1.5
    gamma3_rows = {}
    for T in [2.0, 4.0, 8.0, 16.0]:
        P_T = lambda x, Tv=T: 0.5 * ((x / Tv) ** 2) * math.exp(-x / Tv) / Tv if x > 0.0 else 0.0
        k_opt = K_P_opt_integral(P_T, s0, 0.0, math.inf)
        k_bkm_sc = K_bkm((1.0 - 1.0 / T) * s0)
        k_bkm_s0 = K_bkm(s0)
        delta_opt = 1.0 - k_bkm_s0 / k_opt
        check(k_opt <= k_bkm_sc + 1e-12, f"Gamma-3 K_opt <= K_BKM((1-1/T)s) failed at T={T}")
        check(k_bkm_sc <= math.exp(s0 / T) * k_bkm_s0 + 1e-12, f"Gamma-3 K_BKM scaling failed at T={T}")
        check(delta_opt <= (s0**2) / (4.0 * T**2) + 1e-12, f"Gamma-3 H^1 UB failed at T={T}")
        ds_g3 = 3.0 * T - math.log(3.0 * T) + math.log(1.5) - 2.0 * euler_gamma
        gamma3_rows[f"T={int(T)}"] = {
            "Delta_S": ds_g3, "K_opt": k_opt, "Delta_opt": delta_opt, "T2_Delta": (T**2) * delta_opt,
        }

    # 5b. Sharp unrestricted leading constant check via Airy-Gamma mixture p_eta = (1-eta) p_Ai + eta p_Gamma
    # At s = 1, verify L^2 * eps_{p_eta, L}(1) -> J(p_eta) * c(1) -> J_* * c(1) and
    # L^2 * Delta^opt_{p_eta, L}(1) -> J(p_eta) * ((coth(1/2) - 2)/2) -> J_* * ((coth(1/2) - 2)/2).
    b_opt_s1 = 0.5 * (1.0 / math.tanh(0.5) - 2.0)  # (|s| coth(|s|/2) - 2)/2 at s = 1
    eta_mix = 0.02
    L_mix = 60.0
    sc_ai_mix = L_mix / E_Ai1
    T_g3_mix = L_mix / 3.0
    P_mix = lambda x: (
        (1.0 - eta_mix) * (((float(special.airy(x / sc_ai_mix + a1)[0]) / ai_p_a1) ** 2) / sc_ai_mix if 0.0 < x < 12.0 * L_mix else 0.0)
        + eta_mix * (0.5 * ((x / T_g3_mix) ** 2) * math.exp(-x / T_g3_mix) / T_g3_mix if x > 0.0 else 0.0)
    )
    eps_mix = 1.0 - K_P_integral(P_mix, 1.0, 0.0, math.inf) / kbkm1
    dopt_mix = 1.0 - kbkm1 / K_P_opt_integral(P_mix, 1.0, 0.0, math.inf)
    sharp_fac_target = airy_unc_prod * c1
    sharp_opt_target = airy_unc_prod * b_opt_s1
    # L^2 * departure must be >= sharp_target (up to O(L^{-2}) finite-L offset) and within 3% of J_* target!
    mix_fac_coeff = (L_mix ** 2) * eps_mix
    mix_opt_coeff = (L_mix ** 2) * dopt_mix
    check(0.97 * sharp_fac_target <= mix_fac_coeff <= 1.03 * sharp_fac_target,
          f"Airy-Gamma mixture factorized leading coeff off: {mix_fac_coeff} vs {sharp_fac_target}")
    check(0.97 * sharp_opt_target <= mix_opt_coeff <= 1.03 * sharp_opt_target,
          f"Airy-Gamma mixture optimal-lifting leading coeff off: {mix_opt_coeff} vs {sharp_opt_target}")

    # 6. Conditional 4D causal-diamond remark sanity check (Salecker-Wigner / Ng-van Dam)
    S_hor = math.pi * (1e10**2)
    lb_4d_entangled = (b1 / (S_hor**2)) ** (1.0 / 3.0)
    lb_4d_factorized = (c1 / (S_hor**2)) ** (1.0 / 3.0)
    ub_4d_sin2 = ((math.pi**2) / (4.0 * S_hor**2)) ** (1.0 / 3.0)
    check(8.0e-15 < lb_4d_entangled < lb_4d_factorized < ub_4d_sin2 < 3.0e-14, "Conditional 4D remark band unexpected")

    return {
        "max_deficit_id_err": max_def_err,
        "max_fs_kernel_err": max_fs_kernel_err,
        "max_lambert_E_star_excess": max_lambert_excess,
        "max_lambert_E_star_at_Delta": max_lambert_at_delta,
        "near_ds_slope_theory": slope_th,
        "near_ds_slope_rel_err": slope_err,
        "near_ds_rows": near_ds_rows,
        "airy_a1": a1,
        "airy_uncertainty_product": airy_unc_prod,
        "airy_KL_excess_over_exp": c_Ai + 1.0,
        "sharp_mixture_s1": {
            "eta": eta_mix, "L": L_mix,
            "fac_coeff": mix_fac_coeff, "fac_sharp_Jstar_c1": sharp_fac_target,
            "opt_coeff": mix_opt_coeff, "opt_sharp_Jstar_b1": sharp_opt_target,
        },
        "frontier_rows": frontier_rows,
        "gamma3": gamma3_rows,
        "remark_4d_band": [lb_4d_entangled, lb_4d_factorized, ub_4d_sin2],
    }


def block_triple_partition_Z() -> float:
    """Float64 evaluation of Z = 4/3 + sum_{j>=1} 4^{-j} e^{-2^j} (omitted tail j>=10 is < 10^{-445})."""
    return (4.0 / 3.0) + sum((2.0 ** (-2 * j)) * math.exp(-(2.0 ** j)) for j in range(1, 10))


# =============================================================================
# SUITE 7: Unbounded Affiliated Operator, Ordinary tanh Limit, & Unitary Obstruction
# =============================================================================
def verify_unbounded_tanh_and_unitary_sign() -> dict:
    N = 40
    beta = 0.6
    p = np.exp(-beta * np.arange(N)); p /= np.sum(p); k = -np.log(p)
    a_ann = np.diag(np.sqrt(np.arange(1, N)), k=1)
    X = (a_ann + a_ann.T) / math.sqrt(2.0)
    Y = X @ X
    Y = Y - float(np.sum(p * np.diag(Y))) * np.eye(N)

    g_BKM_Y = sum(abs(Y[i, j]) ** 2 * p[j] * K_bkm(k[i] - k[j]) for i in range(N) for j in range(N) if abs(Y[i, j]) > 1e-15)
    rho0 = np.diag(p)
    sqrt_rho0 = np.diag(np.sqrt(p))
    evals_Y, evecs_Y = linalg.eigh(Y)

    def tanh_S(eps_val: float) -> tuple[float, float]:
        chi = (evecs_Y * np.tanh(eps_val * evals_Y)) @ evecs_Y.T
        Z_nh = 1.0 + float(np.sum(p * np.diag(chi)))
        rho_nh = (sqrt_rho0 @ (np.eye(N) + chi) @ sqrt_rho0) / Z_nh
        return rel_entropy_unnorm(rho_nh, rho0), bkm_inner_matrix(rho_nh - rho0, rho_nh - rho0, rho0)

    eps_t = 1e-4
    S_p, chi2_p = tanh_S(eps_t)
    S_m, _ = tanh_S(-eps_t)
    check(S_p <= chi2_p + 1e-14, "Noncommutative chi^2-BKM bound violated")
    H_tanh_onesided = 2.0 * S_p / (eps_t**2)
    H_tanh_sym = (S_p + S_m) / (eps_t**2)
    tanh_onesided_err = abs(H_tanh_onesided - g_BKM_Y) / g_BKM_Y
    tanh_sym_err = abs(H_tanh_sym - g_BKM_Y) / g_BKM_Y
    check(tanh_onesided_err < 5e-4, f"One-sided tanh rel err too large: {tanh_onesided_err}")
    check(tanh_sym_err < 1e-5, f"Symmetric tanh rel err too large: {tanh_sym_err}")

    # Unitary excitation U(eps) = exp(i eps X) Hessian
    eps_u = 1e-3
    U_eps = linalg.expm(1j * eps_u * X)
    H_u_fd = 2.0 * rel_entropy_unnorm(U_eps @ rho0 @ U_eps.conj().T, rho0) / (eps_u**2)
    g_BKM_u = sum(
        (4.0 * math.sinh(0.5 * (k[i] - k[j])) ** 2) * (abs(X[i, j]) ** 2 * p[j]) * K_bkm(k[i] - k[j])
        for i in range(N) for j in range(N) if abs(X[i, j]) > 1e-15
    )
    unitary_rel_err = abs(H_u_fd - g_BKM_u) / g_BKM_u
    check(unitary_rel_err < 1e-5, f"Unitary excitation Hessian mismatch: {unitary_rel_err}")

    # Exact 3-level cyclic-permutation unitary sign asymmetry
    p3 = np.array([0.5, 1.0 / 3.0, 1.0 / 6.0])
    r3 = np.diag(p3)
    U3 = np.array([[0.0, 0.0, 1.0], [1.0, 0.0, 0.0], [0.0, 1.0, 0.0]], dtype=complex)
    S_plus = rel_entropy_unnorm(U3 @ r3 @ U3.conj().T, r3)
    S_minus = rel_entropy_unnorm(U3.conj().T @ r3 @ U3, r3)
    exp_K_U = float(np.real(np.trace(U3 @ r3 @ U3.conj().T @ (-np.diag(np.log(p3)))) - np.trace(r3 @ (-np.diag(np.log(p3))))))
    cyclic_sign_id_err = abs(S_plus - exp_K_U)
    cyclic_sign_diff_err = abs((S_plus - S_minus) - (1.0 / 6.0) * math.log(3.0 / 4.0))
    check(cyclic_sign_id_err < 1e-14, "Unitary sign identity failed")
    check(cyclic_sign_diff_err < 1e-14, "Unitary sign asymmetry diff failed")

    # Block-triple obstruction partial sums
    eps_bt = 0.05
    Y_blk = np.array([[0.0, 1.0, 0.0], [1.0, 0.0, 1.0], [0.0, 1.0, 0.0]], dtype=complex)
    U_blk = linalg.expm(1j * eps_bt * Y_blk)
    T_sq = np.abs(U_blk) ** 2
    Z_bt = block_triple_partition_Z()
    log_Z_bt = math.log(Z_bt)
    prob_sum_60 = 0.0
    for j in range(1, 61):
        pc_j = math.exp(-(2.0 ** j)) if j <= 9 else 0.0
        prob_sum_60 += (2.0 ** (-j) + (2.0 ** (-2 * j)) * (1.0 + pc_j)) / Z_bt
    check(abs(prob_sum_60 - 1.0) < 1e-15, f"Block-triple state not normalized: sum={prob_sum_60}")

    mod_energy_sum = 0.0
    kl_lower_bound = 0.0
    kl_20 = 0.0
    kl_34 = 0.0
    for j in range(1, 51):
        pa = (2.0 ** (-j)) / Z_bt
        pb = (2.0 ** (-2 * j)) / Z_bt
        log_pa = -j * math.log(2.0) - log_Z_bt
        log_pb = -2.0 * j * math.log(2.0) - log_Z_bt
        log_pc = -2.0 * j * math.log(2.0) - (2.0 ** j) - log_Z_bt
        pc_safe = math.exp(log_pc) if log_pc > -700.0 else 0.0
        sab, sbc = log_pa - log_pb, log_pb - log_pc
        if j <= 34:
            mod_energy_sum += 2.0 * ((pa - pb) * sab + (pb - pc_safe) * sbc)
        p_vec = np.array([pa, pb, pc_safe])
        p_new = T_sq @ p_vec
        log_p_old = np.array([log_pa, log_pb, log_pc])
        kl_block = float(np.sum(p_new * (np.log(p_new) - log_p_old)))
        check(kl_block >= -1e-15, f"Block {j} KL negative: {kl_block}")
        kl_lower_bound += kl_block
        if j == 20:
            kl_20 = kl_lower_bound
        if j == 34:
            kl_34 = kl_lower_bound
    kl_50 = kl_lower_bound
    slope_asymp = (math.sin(eps_bt / math.sqrt(2.0)) ** 4) / (Z_bt * (eps_bt**4))
    tail_slope_20_34 = (kl_34 - kl_20) / (14.0 * (eps_bt**4))
    tail_slope_34_50 = (kl_50 - kl_34) / (16.0 * (eps_bt**4))
    check(2.90 < mod_energy_sum < 2.95, f"Normalized block-triple modular energy unexpected: {mod_energy_sum}")
    check(abs(tail_slope_20_34 - slope_asymp) / slope_asymp < 0.05, "Block-triple tail slope (20..34) mismatch")
    check(abs(tail_slope_34_50 - slope_asymp) / slope_asymp < 0.02, "Block-triple tail slope (34..50) mismatch")

    return {
        "g_BKM_Y": g_BKM_Y,
        "tanh_onesided_err": tanh_onesided_err,
        "tanh_sym_err": tanh_sym_err,
        "chi2_bkm_ratio": S_p / chi2_p,
        "unitary_rel_err": unitary_rel_err,
        "unitary_sign_asymmetry": S_plus - S_minus,
        "cyclic_sign_id_err": cyclic_sign_id_err,
        "cyclic_sign_diff_err": cyclic_sign_diff_err,
        "block_triple_Z": Z_bt,
        "block_triple_prob_sum_60": prob_sum_60,
        "block_triple_mod_energy_34": mod_energy_sum,
        "block_triple_kl_20": kl_20,
        "block_triple_kl_34": kl_34,
        "block_triple_kl_50": kl_50,
        "block_triple_tail_slope_20_34": tail_slope_20_34,
        "block_triple_tail_slope_34_50": tail_slope_34_50,
        "block_triple_asymptotic_slope": slope_asymp,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Standalone verification suite for crossed-product CLPW information geometry.")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional JSON output path.")
    args = parser.parse_args(argv)

    import scipy as _scipy
    summary = {
        "provenance": {
            "python_version": ".".join(map(str, sys.version_info[:3])),
            "numpy_version": np.__version__,
            "scipy_version": _scipy.__version__,
        },
        "suite1_equilibrium_frechet": verify_equilibrium_ordering_and_frechet(),
        "suite2_lattice_rindler": verify_lattice_rindler_spectral(),
        "suite3_fiber_taylor": verify_fiber_taylor_and_tracial_identity(),
        "suite4_correlated_3x3": verify_correlated_3x3_hessian_and_cloaking(),
        "suite5_optimal_recovery": verify_optimal_recovery_and_bandwidth(),
        "suite6_clpw_entropy_frontier": verify_clpw_entropy_deficit_frontier(),
        "suite7_unbounded_unitary": verify_unbounded_tanh_and_unitary_sign(),
    }

    if args.json_out is not None:
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print("ALL 7 VERIFICATION SUITES PASSED (zero bare asserts, -O safe):")
    print(f"  1. Equilibrium Ordering & Frechet: rel_err={summary['suite1_equilibrium_frechet']['frechet_rel_err']:.2e}")
    r64 = summary["suite2_lattice_rindler"]["fixed_mass_L"][-1]
    print(f"  2. Lattice Rindler (L=64): H_eq/g_BKM={r64['H_eq_over_BKM']:.5f}, M2(y)={r64['M2_y']:.5f}")
    tay = summary["suite3_fiber_taylor"]
    print(f"  3. Direct Fiber Taylor (4 clocks): max rem/(4/3 c^3 eps^3)={max(t['max_ratio_to_4_3_c3_eps3'] for t in tay):.4f}, max S_tau err={max(t['all_orders_Stau_err'] for t in tay):.2e}")
    c4 = summary["suite4_correlated_3x3"]
    print(f"  4. Correlated 3x3 Hessian & Commutant Invariance: err_ME={c4['err_ME']:.2e}, H_Schur={c4['H_Schur']:.5f} < H_MM={c4['H_MM_th']:.5f}, inv_norm={c4['cloak_max_norm']:.1e}")
    opt = summary["suite5_optimal_recovery"]
    print(f"  5. Optimal Recovery & 200 Entangled Trials: araki_rel_err={opt['araki_rel_err']:.2e}, min_200={opt['lattice_min_200_random']:.5f} >= H_opt={opt['lattice_H_opt']:.5f} > g_BKM={opt['lattice_g_BKM']:.5f}")
    c6 = summary["suite6_clpw_entropy_frontier"]
    print(f"  6. Intrinsic CLPW Entropy-Deficit Frontier: near_dS_slope_err={c6['near_ds_slope_rel_err']:.2e}, Airy prod={c6['airy_uncertainty_product']:.5f}, Gamma-3 T=16 T^2*Delta={c6['gamma3']['T=16']['T2_Delta']:.4f}")
    u7 = summary["suite7_unbounded_unitary"]
    print(f"  7. Unbounded tanh & Unitary Sign: tanh_sym_err={u7['tanh_sym_err']:.2e}, unitary_err={u7['unitary_rel_err']:.2e}, sign_asym={u7['unitary_sign_asymmetry']:.9f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
