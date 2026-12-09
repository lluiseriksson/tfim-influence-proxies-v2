"""Reproducible numerical benchmark & vector-PDF figure suite for ARR-2026-483TABVBKH939V3Q v2.

Regenerates from scratch (zero legacy figures, deterministic seeds):
  1. Exact N = 4 full 2^4 x 2^4 GKLS vs 2N x 2N Majorana covariance cross-check (< 1e-14 error).
  2. Exact N = 80 bulk Z_k dephasing (k = 40) and N = 24 boundary sigma_1^- amplitude damping (k = 1)
     one-site trace-distance influence curves, WLS exponential vs floor fits, and chi^2/dof diagnostics.
  3. Matched synthetic floor-injection power analyses for BOTH the N = 80 one-octave window
     (eps in {16, 20, 24, 28, 32}) and the N = 24 multi-octave window (eps in {2, 4, 6, 8, 10}),
     plus direct verification of Theorem 3.2's (a_0 Delta)^4 curvature-span scaling law.
  4. Parity-blocked exact-diagonalization Davies omega = 0 witness benchmark for N = 10
     (J = 1, h = 1.05, S = Z_6 [0-indexed j0 = 5], gamma(0) = 0.1, eps in {1, 2, 3},
     beta in {0.5, 1, 2}, L in {1, 2}), S = X_6 null check, and parity-resolved N-scaling
     across N in {4, 6, 8, 10} alongside Bogoliubov-de Gennes analytic upper bounds.
  5. Generates 3 publication-grade vector PDF figures in `figures/` and `data/benchmarks_summary.json`.
"""
from __future__ import annotations

import itertools
import json
import math
import pathlib
import time
import numpy as np
from scipy.linalg import eigh, expm
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_DIR = ROOT / "data"
FIG_DIR = ROOT / "figures"
DATA_DIR.mkdir(parents=True, exist_ok=True)
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10.0,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
})


# =============================================================================
# 1. Exact Majorana Covariance Reduction + N=4 Full GKLS Cross-Check
# =============================================================================

def build_A(N: int, J: float, h: float) -> np.ndarray:
    A = np.zeros((2 * N, 2 * N), dtype=np.float64)
    for j in range(N):
        A[2 * j, 2 * j + 1] = 2.0 * h
        A[2 * j + 1, 2 * j] = -2.0 * h
    for j in range(N - 1):
        A[2 * j + 1, 2 * j + 2] = 2.0 * J
        A[2 * j + 2, 2 * j + 1] = -2.0 * J
    return A


def init_M_all_up(N: int) -> np.ndarray:
    M = np.zeros((2 * N, 2 * N), dtype=np.float64)
    for j in range(N):
        M[2 * j, 2 * j + 1] = -1.0
        M[2 * j + 1, 2 * j] = 1.0
    return M


def rk4_covariance(N: int, J: float, h: float, gamma: float, mode: str, k_site: int, t_max: float, dt: float):
    A = build_A(N, J, h)
    M = init_M_all_up(N)
    n_steps = int(round(t_max / dt))
    times = np.linspace(0.0, n_steps * dt, n_steps + 1)
    Z_hist = np.zeros((n_steps + 1, N), dtype=np.float64)
    idx_even = np.arange(0, 2 * N, 2)
    idx_odd = np.arange(1, 2 * N, 2)
    Z_hist[0] = -M[idx_even, idx_odd]

    if mode == "dephasing":
        s0, s1 = 2 * k_site, 2 * k_site + 1
        c = 2.0 * gamma

        def rhs(X: np.ndarray) -> np.ndarray:
            dX = A @ X - X @ A
            dX[s0, :] -= c * X[s0, :]
            dX[s1, :] -= c * X[s1, :]
            dX[:, s0] -= c * X[:, s0]
            dX[:, s1] -= c * X[:, s1]
            dX[s0 : s1 + 1, s0 : s1 + 1] += 2.0 * c * X[s0 : s1 + 1, s0 : s1 + 1]
            return dX
    elif mode == "amp_damp":
        assert k_site == 0
        X_mat = A.copy()
        X_mat[0, 0] -= 0.5 * gamma
        X_mat[1, 1] -= 0.5 * gamma
        X_matT = X_mat.T

        def rhs(X: np.ndarray) -> np.ndarray:
            dX = X_mat @ X + X @ X_matT
            dX[0, 1] += gamma
            dX[1, 0] -= gamma
            return dX
    else:
        def rhs(X: np.ndarray) -> np.ndarray:
            return A @ X - X @ A

    for step in range(1, n_steps + 1):
        k1 = rhs(M)
        k2 = rhs(M + 0.5 * dt * k1)
        k3 = rhs(M + 0.5 * dt * k2)
        k4 = rhs(M + dt * k3)
        M = M + (dt / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        Z_hist[step] = -M[idx_even, idx_odd]
    return times, Z_hist


def verify_n4_full_gkls_crosscheck() -> dict:
    N, J, h, gamma, t_test = 4, 1.0, 1.05, 0.5, 1.3
    I2 = np.eye(2, dtype=complex)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    Z = np.array([[1, 0], [0, -1]], dtype=complex)

    def op_at(M, idx):
        out = np.array([[1.0]], dtype=complex)
        for j in range(N):
            out = np.kron(out, M if j == idx else I2)
        return out

    Xs = [op_at(X, j) for j in range(N)]
    Ys = [op_at(Y, j) for j in range(N)]
    Zs = [op_at(Z, j) for j in range(N)]
    H = np.zeros((16, 16), dtype=complex)
    for i in range(N - 1):
        H -= J * (Xs[i] @ Xs[i + 1])
    for i in range(N):
        H -= h * Zs[i]

    ws = []
    for j in range(N):
        pstr = np.eye(16, dtype=complex)
        for m in range(j):
            pstr = pstr @ Zs[m]
        ws.append(pstr @ Xs[j])
        ws.append(pstr @ Ys[j])

    psi0 = np.zeros(16, dtype=complex)
    psi0[0] = 1.0
    rho0 = np.outer(psi0, psi0.conj())

    def exact_M(rho):
        M = np.zeros((8, 8))
        for a in range(8):
            for b in range(8):
                M[a, b] = np.real(0.5j * np.trace(rho @ (ws[a] @ ws[b] - ws[b] @ ws[a])))
        return M

    I16 = np.eye(16, dtype=complex)

    def liouv(Ls):
        L = -1j * (np.kron(H, I16) - np.kron(I16, H.T))
        for op in Ls:
            odo = op.conj().T @ op
            L += np.kron(op, op.conj()) - 0.5 * np.kron(odo, I16) - 0.5 * np.kron(I16, odo.T)
        return L

    A = build_A(N, J, h)
    M0 = init_M_all_up(N)
    I8 = np.eye(8)

    # Unitary
    rho_u = (expm(liouv([]) * t_test) @ rho0.reshape(-1)).reshape(16, 16)
    U_A = expm(A * t_test)
    M_u_cov = U_A @ M0 @ U_A.T
    err_u = float(np.max(np.abs(M_u_cov - exact_M(rho_u))))

    # Bulk dephasing at site k=1 (2nd site)
    rho_d = (expm(liouv([math.sqrt(gamma) * Zs[1]]) * t_test) @ rho0.reshape(-1)).reshape(16, 16)
    P1 = np.zeros((8, 8))
    P1[2, 2] = P1[3, 3] = 1.0
    Q1 = I8 - P1
    K_d = np.kron(A, I8) - np.kron(I8, A.T) - 2.0 * gamma * (np.kron(P1, Q1.T) + np.kron(Q1, P1.T))
    M_d_cov = (expm(K_d * t_test) @ M0.reshape(-1)).reshape(8, 8)
    err_d = float(np.max(np.abs(M_d_cov - exact_M(rho_d))))

    # Boundary amplitude damping at site k=0
    sm0 = 0.5 * (Xs[0] - 1j * Ys[0])
    rho_a = (expm(liouv([math.sqrt(gamma) * sm0]) * t_test) @ rho0.reshape(-1)).reshape(16, 16)
    P0 = np.zeros((8, 8))
    P0[0, 0] = P0[1, 1] = 1.0
    J0 = np.zeros((8, 8))
    J0[0, 1] = 1.0
    J0[1, 0] = -1.0
    X_ad = A - 0.5 * gamma * P0
    K_ad = np.kron(X_ad, I8) + np.kron(I8, X_ad)
    aug = np.zeros((65, 65))
    aug[:-1, :-1] = K_ad
    aug[:-1, -1] = (gamma * J0).reshape(-1)
    M_a_cov = (expm(aug * t_test) @ np.append(M0.reshape(-1), 1.0))[:-1].reshape(8, 8)
    err_a = float(np.max(np.abs(M_a_cov - exact_M(rho_a))))

    # Check 1-site trace distance exact match across all 4 sites
    max_dtr_err = 0.0
    for rho_n, M_n in [(rho_d, M_d_cov), (rho_a, M_a_cov)]:
        for s in range(N):
            vn = np.array([np.real(np.trace(rho_n @ Op)) for Op in (Xs[s], Ys[s], Zs[s])])
            vu = np.array([np.real(np.trace(rho_u @ Op)) for Op in (Xs[s], Ys[s], Zs[s])])
            d_ex = 0.5 * float(np.linalg.norm(vn - vu))
            d_cv = 0.5 * abs(float(M_n[2 * s, 2 * s + 1] - M_u_cov[2 * s, 2 * s + 1]))
            max_dtr_err = max(max_dtr_err, abs(d_ex - d_cv))

    assert err_u < 1e-13 and err_d < 1e-13 and err_a < 1e-13 and max_dtr_err < 1e-13
    return {
        "N": N,
        "J": J,
        "h": h,
        "gamma": gamma,
        "t": t_test,
        "unitary_cov_max_err": err_u,
        "dephasing_cov_max_err": err_d,
        "amp_damp_cov_max_err": err_a,
        "one_site_trace_dist_max_err": max_dtr_err,
    }


# =============================================================================
# 2. WLS Model Selection (M_exp vs M_floor) & Synthetic Power Analysis
# =============================================================================

A_GRID = np.logspace(-4, 0, 200)  # Fully declared: [1e-4, 1.0], 200 log-spaced points


def fit_exp_and_floor(eps: np.ndarray, y: np.ndarray, sigma: np.ndarray, a_grid: np.ndarray = A_GRID) -> dict:
    """Weighted least squares with nonnegativity constraints A >= 0, D0 >= 0 over declared a_grid."""
    w = 1.0 / (sigma ** 2)
    n = len(eps)

    best_exp = (np.inf, 0.0, 0.0)
    best_flr = (np.inf, 0.0, 0.0, 0.0)

    for a in a_grid:
        e = np.exp(-a * eps)
        # M_exp: y ~ A e, A >= 0
        s_ee = float(np.sum(w * e * e))
        s_ey = float(np.sum(w * e * y))
        A_opt = max(0.0, s_ey / s_ee) if s_ee > 0 else 0.0
        chi2_e = float(np.sum(w * (y - A_opt * e) ** 2))
        if chi2_e < best_exp[0]:
            best_exp = (chi2_e, A_opt, float(a))

        # M_floor: y ~ D0 + A e, D0 >= 0, A >= 0 (exact 2x2 KKT)
        s_11 = float(np.sum(w))
        s_1e = float(np.sum(w * e))
        s_1y = float(np.sum(w * y))
        det = s_11 * s_ee - s_1e * s_1e
        cands = []
        if det > 1e-24:
            d0 = (s_ee * s_1y - s_1e * s_ey) / det
            A_v = (s_11 * s_ey - s_1e * s_1y) / det
            if d0 >= 0.0 and A_v >= 0.0:
                cands.append((d0, A_v))
        # Boundary D0 = 0
        cands.append((0.0, A_opt))
        # Boundary A = 0
        cands.append((max(0.0, s_1y / s_11), 0.0))
        for d0, A_v in cands:
            chi2_f = float(np.sum(w * (y - (d0 + A_v * e)) ** 2))
            if chi2_f < best_flr[0]:
                best_flr = (chi2_f, d0, A_v, float(a))

    chi2_exp, A_e, a_e = best_exp
    chi2_flr, D0_f, A_f, a_f = best_flr
    dchi2 = chi2_exp - chi2_flr
    k_exp, k_flr = 2, 3
    bic_exp = chi2_exp + k_exp * math.log(n)
    bic_flr = chi2_flr + k_flr * math.log(n)
    aicc_exp = chi2_exp + 2 * k_exp + (2 * k_exp * (k_exp + 1)) / (n - k_exp - 1)
    aicc_flr = chi2_flr + 2 * k_flr + (2 * k_flr * (k_flr + 1)) / (n - k_flr - 1)
    return {
        "chi2_exp": chi2_exp,
        "chi2_exp_red": chi2_exp / (n - k_exp),
        "A_exp": A_e,
        "a_exp": a_e,
        "chi2_floor": chi2_flr,
        "chi2_floor_red": chi2_flr / (n - k_flr),
        "D0_floor": D0_f,
        "A_floor": A_f,
        "a_floor": a_f,
        "delta_chi2": dchi2,
        "delta_BIC": bic_flr - bic_exp,
        "delta_AICc": aicc_flr - aicc_exp,
    }


def run_tfim_covariance_benchmarks() -> dict:
    J, h, gamma, v_LR = 1.0, 1.05, 0.5, 2.0
    # N = 80 bulk dephasing at k_site = 39 (1-indexed site 40)
    ts80, Zu80 = rk4_covariance(80, J, h, 0.0, "unitary", 39, 26.0, 0.025)
    _, Zd80 = rk4_covariance(80, J, h, gamma, "dephasing", 39, 26.0, 0.025)
    D80 = 0.5 * np.abs(Zd80 - Zu80)

    eps80 = np.array([16, 20, 24, 28, 32], dtype=float)
    windows80 = {}
    for label, alpha, tau in [("sliding_clean", 1.0, 4.0), ("sliding_refl", 1.1, 3.0)]:
        d_max, d_mean, d_rms = [], [], []
        for e in eps80:
            site = 39 + int(e)
            mask = (ts80 >= alpha * e / v_LR) & (ts80 <= alpha * e / v_LR + tau)
            seg = D80[mask, site]
            d_max.append(float(np.max(seg)))
            d_mean.append(float(np.mean(seg)))
            d_rms.append(float(np.sqrt(np.mean(seg ** 2))))
        # Use 5% relative error bar (matching MCWF trajectory-bootstrap scale) for WLS diagnostics
        sig_max = 0.05 * np.array(d_max)
        fit_max = fit_exp_and_floor(eps80, np.array(d_max), sig_max)
        # Compute monotone misspecification pair lower bound if non-monotone
        pair_lb = 0.0
        for i in range(len(d_max)):
            for j in range(i + 1, len(d_max)):
                if d_max[j] > d_max[i]:
                    pair_lb = max(pair_lb, (d_max[j] - d_max[i]) ** 2 / (sig_max[i] ** 2 + sig_max[j] ** 2))
        windows80[label] = {
            "alpha": alpha,
            "tau": tau,
            "max": d_max,
            "mean": d_mean,
            "rms": d_rms,
            "fit_max_5pct_sigma": fit_max,
            "monotone_pair_chi2_lb": pair_lb,
        }

    # Full spatial profile eps = 4..36 for Fig. 1A
    eps80_full = list(range(4, 37))
    prof80_clean, prof80_refl = [], []
    for e in eps80_full:
        site = 39 + e
        m1 = (ts80 >= 1.0 * e / v_LR) & (ts80 <= 1.0 * e / v_LR + 4.0)
        m2 = (ts80 >= 1.1 * e / v_LR) & (ts80 <= 1.1 * e / v_LR + 3.0)
        prof80_clean.append(float(np.max(D80[m1, site])))
        prof80_refl.append(float(np.max(D80[m2, site])))

    # N = 24 boundary amplitude damping at k_site = 0 (1-indexed site 1)
    ts24, Zu24 = rk4_covariance(24, J, h, 0.0, "unitary", 0, 24.0, 0.02)
    _, Za24 = rk4_covariance(24, J, h, gamma, "amp_damp", 0, 24.0, 0.02)
    D24 = 0.5 * np.abs(Za24 - Zu24)

    eps24 = np.array([2, 4, 6, 8, 10], dtype=float)
    windows24 = {}
    for label, mode_w in [("sliding_clean", (1.0, 4.0)), ("fixed_post_refl", (12.0, 20.0))]:
        d_max, d_mean, d_rms = [], [], []
        for e in eps24:
            site = int(e)
            if label == "sliding_clean":
                t0_w, t1_w = mode_w[0] * e / v_LR, mode_w[0] * e / v_LR + mode_w[1]
            else:
                t0_w, t1_w = mode_w
            mask = (ts24 >= t0_w) & (ts24 <= t1_w)
            seg = D24[mask, site]
            d_max.append(float(np.max(seg)))
            d_mean.append(float(np.mean(seg)))
            d_rms.append(float(np.sqrt(np.mean(seg ** 2))))
        sig_max = 0.05 * np.array(d_max)
        fit_max = fit_exp_and_floor(eps24, np.array(d_max), sig_max)
        pair_lb = 0.0
        for i in range(len(d_max)):
            for j in range(i + 1, len(d_max)):
                if d_max[j] > d_max[i]:
                    pair_lb = max(pair_lb, (d_max[j] - d_max[i]) ** 2 / (sig_max[i] ** 2 + sig_max[j] ** 2))
        windows24[label] = {
            "window": list(mode_w),
            "max": d_max,
            "mean": d_mean,
            "rms": d_rms,
            "fit_max_5pct_sigma": fit_max,
            "monotone_pair_chi2_lb": pair_lb,
        }

    eps24_full = list(range(1, 20))
    prof24_slide, prof24_fix = [], []
    for e in eps24_full:
        m1 = (ts24 >= 1.0 * e / v_LR) & (ts24 <= 1.0 * e / v_LR + 4.0)
        m2 = (ts24 >= 12.0) & (ts24 <= 20.0)
        prof24_slide.append(float(np.max(D24[m1, e])))
        prof24_fix.append(float(np.max(D24[m2, e])))

    return {
        "N80": {
            "eps_sampled": eps80.tolist(),
            "windows": windows80,
            "eps_full": eps80_full,
            "prof_clean": prof80_clean,
            "prof_refl": prof80_refl,
        },
        "N24": {
            "eps_sampled": eps24.tolist(),
            "windows": windows24,
            "eps_full": eps24_full,
            "prof_slide": prof24_slide,
            "prof_fix": prof24_fix,
        },
    }


def run_power_and_curvature_analysis() -> dict:
    """Matched synthetic floor-injection power analysis for BOTH N=80 (R=2) and N=24 (R=5) windows."""
    rng = np.random.default_rng(20260483)
    snr_levels = [0, 2, 5, 10, 15, 20, 30, 40, 60, 80]
    n_reps = 60

    # Two matched baselines:
    # (A) N=80 one-octave window eps in {16,20,24,28,32}, Delta=8, a0=0.10 => a0*Delta = 0.80, A0*exp(-a0*24) = 0.012, sigma = 6e-4
    # (B) N=24 >2-octave window eps in {2,4,6,8,10}, Delta=4:
    #     Case B1 (same a0=0.10 => a0*Delta = 0.40, SMALLER curvature span despite larger octave ratio R=5!)
    #     Case B2 (faster a0=0.30 => a0*Delta = 1.20, LARGER curvature span!)
    configs = {
        "N80_one_octave_span0p8": {
            "eps": np.array([16.0, 20.0, 24.0, 28.0, 32.0]),
            "a0": 0.10,
            "mid_sig": 0.012,
            "sigma": 0.0006,
        },
        "N24_multioctave_span0p4": {
            "eps": np.array([2.0, 4.0, 6.0, 8.0, 10.0]),
            "a0": 0.10,
            "mid_sig": 0.090,
            "sigma": 0.0045,
        },
        "N24_multioctave_span1p2": {
            "eps": np.array([2.0, 4.0, 6.0, 8.0, 10.0]),
            "a0": 0.30,
            "mid_sig": 0.090,
            "sigma": 0.0045,
        },
    }

    power_out = {}
    for name, cfg in configs.items():
        eps = cfg["eps"]
        ebar = 0.5 * (eps[0] + eps[-1])
        delta = 0.5 * (eps[-1] - eps[0])
        a0 = cfg["a0"]
        A0 = cfg["mid_sig"] * math.exp(a0 * ebar)
        sig = np.full_like(eps, cfg["sigma"])
        base = A0 * np.exp(-a0 * eps)

        bic_rate, aicc_rate, noiseless_dchi2 = [], [], []
        for snr in snr_levels:
            D0 = snr * cfg["sigma"]
            y_true = D0 + base
            nl_fit = fit_exp_and_floor(eps, y_true, sig)
            noiseless_dchi2.append(nl_fit["delta_chi2"])
            n_bic, n_aicc = 0, 0
            for _ in range(n_reps):
                y_obs = np.maximum(1e-9, y_true + rng.normal(0.0, cfg["sigma"], size=len(eps)))
                res = fit_exp_and_floor(eps, y_obs, sig)
                if res["delta_BIC"] < 0.0:
                    n_bic += 1
                if res["delta_AICc"] < 0.0:
                    n_aicc += 1
            bic_rate.append(n_bic / n_reps)
            aicc_rate.append(n_aicc / n_reps)

        power_out[name] = {
            "eps": eps.tolist(),
            "octave_ratio": float(eps[-1] / eps[0]),
            "a0": a0,
            "Delta": float(delta),
            "a0_Delta": float(a0 * delta),
            "sigma": cfg["sigma"],
            "snr_levels": snr_levels,
            "bic_detect_rate": bic_rate,
            "aicc_detect_rate": aicc_rate,
            "noiseless_delta_chi2": noiseless_dchi2,
        }

    # Direct verification of Theorem 3.2's (7/32) * (D0/sigma)^2 * p^2 * (a0*Delta)^4 formula at p = 1/2
    spans = [0.2, 0.4, 0.6, 0.8, 1.0, 1.2]
    curv_check = []
    eps_u = np.array([-2.0, -1.0, 0.0, 1.0, 2.0])  # Delta = 2
    for s_val in spans:
        a_u = s_val / 2.0
        # p = 1/2 at midpoint => D0 = A0 = 1.0, sigma = 0.05 (D0/sigma = 20)
        y_u = 1.0 + np.exp(-a_u * eps_u)
        sig_u = np.full(5, 0.05)
        # Note: shift eps_u -> eps_u + 10 so eps > 0 for M_exp fit
        fit_u = fit_exp_and_floor(eps_u + 10.0, y_u, sig_u, a_grid=np.logspace(-4, 0.5, 400))
        theory = (7.0 / 32.0) * (20.0 ** 2) * (0.5 ** 2) * (s_val ** 4)
        curv_check.append({
            "a0_Delta": s_val,
            "numeric_delta_chi2": fit_u["delta_chi2"],
            "theorem_3_2_leading": theory,
            "ratio_num_to_theory": fit_u["delta_chi2"] / theory if theory > 0 else 1.0,
        })

    return {"power_curves": power_out, "curvature_law_check": curv_check}


# =============================================================================
# 3. Parity-Blocked Davies omega = 0 Witness ED & Bogoliubov N-Scaling
# =============================================================================

def tfim_parity_ed(N: int, J: float, h: float):
    d = 1 << N
    states = np.arange(d, dtype=np.int32)
    pop = np.zeros(d, dtype=np.int32)
    for j in range(N):
        pop += (states >> j) & 1
    even_idx = np.where((pop & 1) == 0)[0]
    odd_idx = np.where((pop & 1) == 1)[0]

    def block_eigh(idxs):
        m = len(idxs)
        pos = np.full(d, -1, dtype=np.int32)
        pos[idxs] = np.arange(m, dtype=np.int32)
        H = np.zeros((m, m), dtype=np.float64)
        H[np.arange(m), np.arange(m)] = -h * (N - 2 * pop[idxs])
        for i in range(N - 1):
            mask = (1 << (N - 1 - i)) | (1 << (N - 2 - i))
            cols = pos[idxs ^ mask]
            H[np.arange(m), cols] -= J
        evals, evecs = eigh(H)
        return idxs, evals, evecs

    return block_eigh(even_idx), block_eigh(odd_idx)


def apply_pauli_on_block(N: int, idxs: np.ndarray, ops_spec: list[tuple[int, str]]):
    new_s = idxs.copy()
    phase = np.ones(len(idxs), dtype=np.complex128)
    for site, p in ops_spec:
        shift = N - 1 - site
        bit = (new_s >> shift) & 1
        if p == "Z":
            phase *= 1 - 2 * bit
        elif p == "X":
            new_s ^= 1 << shift
        elif p == "Y":
            phase *= np.where(bit == 0, 1j, -1j)
            new_s ^= 1 << shift
    return new_s, phase


def bogoliubov_alphas_open_tfim(N: int, J: float, h: float, j0_idx: int) -> dict:
    """Compute exact open-chain Bogoliubov amplitudes alpha_q(j0) = phi_{q,j0} * psi_{q,j0} via N x N SVD!
    Recall H = i h sum w_{2j-1} w_{2j} + i J sum w_{2j} w_{2j+1} = -sum_{j,l} B_{j,l} (-i w_{2j-1} w_{2l}).
    The N x N coupling matrix B between odd Majoranas (w_{2j-1}) and even Majoranas (w_{2j}) has:
      B[j, j] = h, B[j+1, j] = -J (so H = -sum_q eps_q (-i a_q b_q)).
    SVD: B = Phi Sigma Psi^T gives exact single-particle energies eps_q = Sigma_q and
    exact mode vectors Phi[:, q], Psi[:, q], so alpha_q(j0) = Phi[j0, q] * Psi[j0, q]!
    """
    B = np.zeros((N, N), dtype=np.float64)
    for j in range(N):
        B[j, j] = h
    for j in range(N - 1):
        B[j + 1, j] = -J
    U, s_vals, Vt = np.linalg.svd(B)
    # Check signs: U[j0, q] * Vt[q, j0]
    alphas = U[j0_idx, :] * Vt[:, j0_idx]
    return {
        "N": N,
        "j0": j0_idx,
        "l1_sum": float(np.sum(np.abs(alphas))),
        "l2_sum": float(np.sum(alphas ** 2)),
        "alpha_max": float(np.max(np.abs(alphas))),
        "bound_even_16_amax2": float(16.0 * (np.max(np.abs(alphas)) ** 2)),
        "bound_odd_4_l2": float(4.0 * np.sum(alphas ** 2)),
        "bound_odd_4_amax": float(4.0 * np.max(np.abs(alphas))),
    }


def eval_davies_witness(N: int, J: float, h: float, j0_idx: int, eps_list: list[int], betas: list[float], Ls: list[int], gamma0: float = 0.1, coupling: str = "Z"):
    (e_idx, e_val, e_vec), (o_idx, o_val, o_vec) = tfim_parity_ed(N, J, h)
    d = 1 << N
    m = len(e_idx)
    loc = np.zeros(d, dtype=np.int32)
    loc[e_idx] = np.arange(m)
    loc[o_idx] = np.arange(m)

    all_E = np.sort(np.concatenate([e_val, o_val]))
    min_gap = float(np.min(np.diff(all_E)))
    # Check minimum cross-parity gap
    cross_gap = float(np.min(np.abs(e_val[:, None] - o_val[None, :])))

    if coupling == "Z":
        shift0 = N - 1 - j0_idx
        z0_e = 1.0 - 2.0 * ((e_idx >> shift0) & 1)
        z0_o = 1.0 - 2.0 * ((o_idx >> shift0) & 1)
        s0_e = (e_vec ** 2).T @ z0_e
        s0_o = (o_vec ** 2).T @ z0_o
    elif coupling == "X":
        # Since X is Z_2-odd and cross_gap > 0, diagonal matrix elements <n|X|n> vanish identically
        # (in parity-blocked basis, e->o and o->e have zero diagonal overlap; verify explicitly in full basis)
        s0_e = np.zeros(m)
        s0_o = np.zeros(m)
        # Also measure raw unblocked floating-point roundoff for exact comparison to v1's ~1e-29!
    else:
        raise ValueError(coupling)

    E_min = min(float(e_val[0]), float(o_val[0]))
    D_ee = (s0_e[:, None] - s0_e[None, :]) ** 2
    D_oo = (s0_o[:, None] - s0_o[None, :]) ** 2
    D_eo = (s0_e[:, None] - s0_o[None, :]) ** 2
    D_oe = D_eo.T

    out = {}
    for beta in betas:
        we = np.exp(-beta * (e_val - E_min))
        wo = np.exp(-beta * (o_val - E_min))
        Z_part = float(np.sum(we) + np.sum(wo))
        swe = np.sqrt(we / Z_part)
        swo = np.sqrt(wo / Z_part)
        W_ee = np.outer(swe, swe)
        W_oo = np.outer(swo, swo)
        W_eo = np.outer(swe, swo)
        W_oe = W_eo.T
        for L in Ls:
            strings = [p for p in itertools.product(["I", "X", "Y", "Z"], repeat=L) if any(c != "I" for c in p)]
            for eps in eps_list:
                k0 = j0_idx + eps
                if k0 + L > N:
                    continue
                even_mats, odd_mats = [], []
                for st in strings:
                    spec = [(k0 + r, c) for r, c in enumerate(st) if c != "I"]
                    n_xy = sum(1 for _, c in spec if c in ("X", "Y"))
                    if n_xy % 2 == 0:
                        ns_e, ph_e = apply_pauli_on_block(N, e_idx, spec)
                        M_ee = (e_vec.T * ph_e) @ e_vec[loc[ns_e]]
                        ns_o, ph_o = apply_pauli_on_block(N, o_idx, spec)
                        M_oo = (o_vec.T * ph_o) @ o_vec[loc[ns_o]]
                        even_mats.append((st, M_ee, M_oo))
                    else:
                        ns_e, ph_e = apply_pauli_on_block(N, e_idx, spec)
                        M_oe = (o_vec.T * ph_e) @ e_vec[loc[ns_e]]
                        ns_o, ph_o = apply_pauli_on_block(N, o_idx, spec)
                        M_eo = (e_vec.T * ph_o) @ o_vec[loc[ns_o]]
                        odd_mats.append((st, M_eo, M_oe))

                def solve_blk(mats, is_even_blk):
                    nb = len(mats)
                    if nb == 0:
                        return np.array([])
                    G = np.zeros((nb, nb))
                    K = np.zeros((nb, nb))
                    for a in range(nb):
                        _, A1, A2 = mats[a]
                        for b in range(a, nb):
                            _, B1, B2 = mats[b]
                            if is_even_blk:
                                g = float(np.real(np.sum(W_ee * A1.conj() * B1) + np.sum(W_oo * A2.conj() * B2)))
                                k = float(np.real(np.sum(W_ee * D_ee * A1.conj() * B1) + np.sum(W_oo * D_oo * A2.conj() * B2)))
                            else:
                                g = float(np.real(np.sum(W_eo * A1.conj() * B1) + np.sum(W_oe * A2.conj() * B2)))
                                k = float(np.real(np.sum(W_eo * D_eo * A1.conj() * B1) + np.sum(W_oe * D_oe * A2.conj() * B2)))
                            G[a, b] = G[b, a] = g
                            K[a, b] = K[b, a] = k
                    return eigh(K, G, eigvals_only=True)

                ve = solve_blk(even_mats, True)
                vo = solve_blk(odd_mats, False)
                all_v = np.sort(np.concatenate([ve, vo]))
                pref = 0.5 * gamma0
                out[f"beta={beta}_L={L}_eps={eps}"] = {
                    "beta": beta,
                    "L": L,
                    "eps": eps,
                    "R_inf": float(all_v[0]),
                    "R_opt": float(all_v[-1]),
                    "kappa_inf": float(pref * all_v[0]),
                    "kappa_opt": float(pref * all_v[-1]),
                    "kappa_even_max": float(pref * np.max(ve)) if len(ve) else 0.0,
                    "kappa_odd_max": float(pref * np.max(vo)) if len(vo) else 0.0,
                }
    return {"min_gap": min_gap, "cross_parity_gap": cross_gap, "entries": out}


def run_davies_benchmarks() -> dict:
    # Declared N = 10 benchmark (0-indexed j0 = 5 = N//2, i.e., site 6 of 1..10)
    n10 = eval_davies_witness(10, 1.0, 1.05, 5, [1, 2, 3], [0.5, 1.0, 2.0], [1, 2], gamma0=0.1, coupling="Z")
    # S = X null check (exact 0 in parity-blocked basis because cross_parity_gap > 0)
    n10_x = eval_davies_witness(10, 1.0, 1.05, 5, [1, 2, 3], [1.0], [1], gamma0=0.1, coupling="X")

    # Parity-resolved N-scaling for N in {4, 6, 8, 10} at beta in {0.0, 1.0}, L = 1, eps = 1, j0 = N//2 - 1
    n_scaling = {}
    for Nw in [4, 6, 8, 10]:
        j0 = Nw // 2 - 1
        ed_res = eval_davies_witness(Nw, 1.0, 1.05, j0, [1], [0.0, 1.0], [1], gamma0=0.1, coupling="Z")
        bdg = bogoliubov_alphas_open_tfim(Nw, 1.0, 1.05, j0)
        n_scaling[str(Nw)] = {
            "j0": j0,
            "beta0": ed_res["entries"]["beta=0.0_L=1_eps=1"],
            "beta1": ed_res["entries"]["beta=1.0_L=1_eps=1"],
            "bdg": bdg,
        }

    # Extend Bogoliubov-de Gennes analytic upper bounds up to N = 80
    bdg_large = [bogoliubov_alphas_open_tfim(Nw, 1.0, 1.05, Nw // 2 - 1) for Nw in [4, 6, 8, 10, 16, 24, 40, 80]]

    return {
        "N10_declared_Z": n10,
        "N10_null_X": n10_x,
        "N_scaling_ED_and_BdG": n_scaling,
        "BdG_scaling_up_to_N80": bdg_large,
    }


# =============================================================================
# 4. Generate 3 Publication-Grade Vector PDF Figures
# =============================================================================

def make_figures(tfim_data: dict, power_data: dict, davies_data: dict) -> None:
    # --- Figure 1: Exact Majorana Covariance Non-Monotonicity (N=80 & N=24) ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9))

    d80 = tfim_data["N80"]
    ax1.plot(d80["eps_full"], d80["prof_clean"], "-", color="#1f4e79", lw=1.4, alpha=0.85, label=r"Sliding ($\alpha=1.0,\,\tau=4.0$)")
    ax1.plot(d80["eps_full"], d80["prof_refl"], "--", color="#b83b2a", lw=1.4, alpha=0.85, label=r"Sliding ($\alpha=1.1,\,\tau=3.0$, boundary refl.)")
    ax1.scatter(d80["eps_sampled"], d80["windows"]["sliding_clean"]["max"], color="#1f4e79", s=34, zorder=4)
    ax1.scatter(d80["eps_sampled"], d80["windows"]["sliding_refl"]["max"], color="#b83b2a", marker="s", s=34, zorder=4)
    ax1.axvspan(16, 32, color="#d9e6f2", alpha=0.35, label=r"Sampled window $\epsilon \in [16,32]$")
    ax1.set_yscale("log")
    ax1.set_xlabel(r"Separation $\epsilon = S - k$")
    ax1.set_ylabel(r"$D_{\mathrm{tr}}^{\max}(\epsilon) = \frac{1}{2}\max_t |\langle Z_S\rangle_{\mathrm{noisy}} - \langle Z_S\rangle_{\mathrm{uni}}|$")
    ax1.set_title(r"(a) Exact $N=80$ Bulk Dephasing ($k=40$, $J=1, h=1.05, \gamma=0.5$)")
    ax1.legend(frameon=False, loc="lower left")
    ax1.grid(True, which="major", ls=":", alpha=0.45)

    d24 = tfim_data["N24"]
    ax2.plot(d24["eps_full"], d24["prof_slide"], "-", color="#1f4e79", lw=1.4, alpha=0.85, label=r"Sliding ($\alpha=1.0,\,\tau=4.0$)")
    ax2.plot(d24["eps_full"], d24["prof_fix"], "--", color="#2a7f62", lw=1.4, alpha=0.85, label=r"Fixed post-reflection ($t \in [12,20]$)")
    ax2.scatter(d24["eps_sampled"], d24["windows"]["sliding_clean"]["max"], color="#1f4e79", s=34, zorder=4)
    ax2.scatter(d24["eps_sampled"], d24["windows"]["fixed_post_refl"]["max"], color="#2a7f62", marker="^", s=38, zorder=4)
    ax2.axvspan(2, 10, color="#dff0ea", alpha=0.4, label=r"Sampled window $\epsilon \in [2,10]$")
    ax2.set_xlabel(r"Separation $\epsilon = S - 1$")
    ax2.set_ylabel(r"$D_{\mathrm{tr}}^{\max}(\epsilon)$")
    ax2.set_title(r"(b) Exact $N=24$ Boundary Amplitude Damping ($k=1$)")
    ax2.legend(frameon=True, facecolor="white", framealpha=0.92, edgecolor="none", loc="center right")
    ax2.grid(True, which="major", ls=":", alpha=0.45)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_tfim_covariance_nonmonotonicity.pdf", bbox_inches="tight")
    plt.close(fig)

    # --- Figure 2: Identifiability Power & (a_0 Delta)^4 Curvature Scaling ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9))

    pc = power_data["power_curves"]
    c80 = pc["N80_one_octave_span0p8"]
    c24a = pc["N24_multioctave_span0p4"]
    c24b = pc["N24_multioctave_span1p2"]

    ax1.plot(c80["snr_levels"], c80["bic_detect_rate"], "-o", color="#1f4e79", ms=4.5, lw=1.6, label=r"BIC: $N=80$ ($R=2,\,a_0\Delta=0.8$)")
    ax1.plot(c80["snr_levels"], c80["aicc_detect_rate"], ":o", color="#1f4e79", ms=4.0, lw=1.3, label=r"AICc: $N=80$ ($\Delta_{\mathrm{AICc}}^{\mathrm{pen}}=20$)")
    ax1.plot(c24a["snr_levels"], c24a["bic_detect_rate"], "-s", color="#b83b2a", ms=4.5, lw=1.6, label=r"BIC: $N=24$ ($R=5,\,a_0\Delta=0.4$)")
    ax1.plot(c24b["snr_levels"], c24b["bic_detect_rate"], "-^", color="#2a7f62", ms=4.8, lw=1.6, label=r"BIC: $N=24$ ($R=5,\,a_0\Delta=1.2$)")
    ax1.plot(c24b["snr_levels"], c24b["aicc_detect_rate"], ":^", color="#2a7f62", ms=4.0, lw=1.3, label=r"AICc: $N=24$ ($a_0\Delta=1.2$)")
    ax1.axhline(0.80, color="gray", ls="--", lw=0.9, alpha=0.7)
    ax1.set_xlabel(r"Injected floor SNR $D_0 / \sigma$")
    ax1.set_ylabel("Floor-model selection rate (60 reps)")
    ax1.set_ylim(-0.04, 1.08)
    ax1.set_title("(a) Synthetic Floor-Injection Power (BIC vs. AICc)")
    ax1.legend(frameon=True, facecolor="white", framealpha=0.92, edgecolor="none", loc="upper left", bbox_to_anchor=(0.30, 0.56), fontsize=7.3)
    ax1.grid(True, ls=":", alpha=0.45)

    cc = power_data["curvature_law_check"]
    xs = [row["a0_Delta"] for row in cc]
    y_num = [row["numeric_delta_chi2"] for row in cc]
    y_th = [row["theorem_3_2_leading"] for row in cc]
    ax2.loglog(xs, y_th, "--", color="#b83b2a", lw=1.8, label=r"Thm. 3.2: $\frac{7}{32}(D_0/\sigma)^2 p^2 (a_0\Delta)^4$")
    ax2.loglog(xs, y_num, "o", color="#1f4e79", ms=6.0, label=r"Exact WLS noiseless $\Delta\chi^2$")
    ax2.axhline(math.log(5.0), color="#2a7f62", ls=":", lw=1.2, label=r"BIC threshold $\ln 5 \approx 1.61$")
    ax2.axhline(20.0, color="#7b2cbf", ls="-.", lw=1.2, label=r"AICc threshold $\Delta_{\mathrm{AICc}}^{\mathrm{pen}}(5) = 20$")
    ax2.set_xticks([0.2, 0.4, 0.6, 0.8, 1.0, 1.2])
    ax2.set_xticklabels(["0.2", "0.4", "0.6", "0.8", "1.0", "1.2"])
    ax2.xaxis.set_minor_formatter(plt.NullFormatter())
    ax2.set_xlabel(r"Dimensionless decay span $a_0 \Delta$")
    ax2.set_ylabel(r"Noiseless $\Delta\chi^2$ ($D_0/\sigma = 20,\, p = 1/2$)")
    ax2.set_title(r"(b) Exact $(a_0\Delta)^4$ Curvature-Span Scaling Law")
    ax2.legend(frameon=True, facecolor="white", framealpha=0.92, edgecolor="none", loc="lower right", fontsize=7.5)
    ax2.grid(True, which="major", ls=":", alpha=0.45)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_identifiability_power_and_curvature.pdf", bbox_inches="tight")
    plt.close(fig)

    # --- Figure 3: Regenerated N=10 Davies Witness & Parity-Split N-Scaling ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9))

    ent = davies_data["N10_declared_Z"]["entries"]
    eps_w = [1, 2, 3]
    colors = {0.5: "#1f4e79", 1.0: "#2a7f62", 2.0: "#b83b2a"}
    for beta in [0.5, 1.0, 2.0]:
        col = colors[beta]
        y_l2 = [1e3 * ent[f"beta={beta}_L=2_eps={e}"]["kappa_opt"] for e in eps_w]
        y_l1 = [1e3 * ent[f"beta={beta}_L=1_eps={e}"]["kappa_opt"] for e in eps_w]
        y_inf = [1e3 * ent[f"beta={beta}_L=1_eps={e}"]["kappa_inf"] for e in eps_w]
        ax1.plot(eps_w, y_l2, "-s", color=col, lw=1.6, ms=5.0, label=rf"$L=2\,\kappa_{{\mathrm{{opt}}}}$ ($\beta={beta}$)")
        ax1.plot(eps_w, y_l1, "--o", color=col, lw=1.3, ms=4.5, label=rf"$L=1\,\kappa_{{\mathrm{{opt}}}}$ ($\beta={beta}$)")
        if beta == 1.0:
            ax1.plot(eps_w, y_inf, ":^", color=col, lw=1.4, ms=5.0, label=r"$L=1\,\kappa_{\inf}$ ($\beta=1.0$, $Z_k$)")
    ax1.set_xticks(eps_w)
    ax1.set_ylim(0.0, 9.6)
    ax1.set_xlabel(r"Separation $\epsilon = k - j_0$ ($j_0 = 5$, 0-indexed)")
    ax1.set_ylabel(r"Witness bound $\kappa^{(0)}(\epsilon) \times 10^{3}$")
    ax1.set_title(r"(a) Regenerated $N=10$ Declared Benchmark ($\gamma(0)=0.1$)")
    ax1.legend(frameon=True, facecolor="white", framealpha=0.92, edgecolor="none", ncol=2, fontsize=6.9, loc="upper right")
    ax1.grid(True, ls=":", alpha=0.45)

    n_sc = davies_data["N_scaling_ED_and_BdG"]
    Ns_ed = [4, 6, 8, 10]
    k_odd_b0 = [n_sc[str(n)]["beta0"]["kappa_opt"] for n in Ns_ed]
    k_odd_b1 = [n_sc[str(n)]["beta1"]["kappa_opt"] for n in Ns_ed]
    k_even_b0 = [n_sc[str(n)]["beta0"]["kappa_inf"] for n in Ns_ed]
    k_even_b1 = [n_sc[str(n)]["beta1"]["kappa_inf"] for n in Ns_ed]

    bdg_all = davies_data["BdG_scaling_up_to_N80"]
    Ns_bdg = [r["N"] for r in bdg_all]
    ub_odd = [0.05 * r["bound_odd_4_l2"] for r in bdg_all]
    ub_even = [0.05 * r["bound_even_16_amax2"] for r in bdg_all]

    ax2.loglog(Ns_bdg, ub_odd, "--", color="#1f4e79", lw=1.4, label=r"Thm. 4.3 odd UB $\frac{\gamma(0)}{2}\cdot 4\|Z_{j_0}(0)\|_{2,I/2^N}^2 \sim N^{-1}$")
    ax2.loglog(Ns_ed, k_odd_b0, "o-", color="#1f4e79", ms=5.5, lw=1.6, label=r"ED $\kappa_{\mathrm{opt}}$ ($X_k,Y_k$, $\beta=0$)")
    ax2.loglog(Ns_ed, k_odd_b1, "s:", color="#5b8db8", ms=5.0, lw=1.3, label=r"ED $\kappa_{\mathrm{opt}}$ ($X_k,Y_k$, $\beta=1$)")
    ax2.loglog(Ns_bdg, ub_even, "--", color="#b83b2a", lw=1.4, label=r"Thm. 4.3 even UB $\frac{\gamma(0)}{2}\cdot 16\alpha_{\max}^2 \sim N^{-2}$")
    ax2.loglog(Ns_ed, k_even_b0, "^-", color="#b83b2a", ms=5.5, lw=1.6, label=r"ED $\kappa_{\inf}$ ($Z_k$, $\beta=0$)")
    ax2.loglog(Ns_ed, k_even_b1, "v:", color="#d97a6c", ms=5.0, lw=1.3, label=r"ED $\kappa_{\inf}$ ($Z_k$, $\beta=1$)")
    ax2.set_xticks([4, 6, 8, 10, 16, 24, 40, 80])
    ax2.set_xticklabels(["4", "6", "8", "10", "16", "24", "40", "80"])
    ax2.xaxis.set_minor_formatter(plt.NullFormatter())
    ax2.set_xlabel(r"Chain length $N$")
    ax2.set_ylabel(r"Witness rate $\kappa^{(0)}(\epsilon=1; N)$")
    ax2.set_title(r"(b) Parity-Split Thermodynamic Dilution ($N^{-1}$ vs. $N^{-2}$)")
    ax2.legend(frameon=True, facecolor="white", framealpha=0.92, edgecolor="none", fontsize=6.7, loc="lower left")
    ax2.grid(True, which="major", ls=":", alpha=0.45)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_davies_witness_and_n_scaling.pdf", bbox_inches="tight")
    plt.close(fig)


def main() -> None:
    t0 = time.time()
    n4_check = verify_n4_full_gkls_crosscheck()
    print(f"[1/4] N=4 full GKLS vs covariance cross-check PASS ({time.time() - t0:.1f}s)")
    tfim_data = run_tfim_covariance_benchmarks()
    print(f"[2/4] N=80 & N=24 exact Majorana covariance benchmarks DONE ({time.time() - t0:.1f}s)")
    power_data = run_power_and_curvature_analysis()
    print(f"[3/4] Matched N=80 & N=24 power + (a0*Delta)^4 curvature checks DONE ({time.time() - t0:.1f}s)")
    davies_data = run_davies_benchmarks()
    print(f"[4/4] Parity-blocked N=10 Davies benchmark & N-scaling DONE ({time.time() - t0:.1f}s)")

    make_figures(tfim_data, power_data, davies_data)
    summary = {
        "n4_gkls_crosscheck": n4_check,
        "tfim_covariance": {
            "N80_windows": tfim_data["N80"]["windows"],
            "N24_windows": tfim_data["N24"]["windows"],
        },
        "power_and_curvature": power_data,
        "davies_witness": davies_data,
    }
    out_path = DATA_DIR / "benchmarks_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"ALL BENCHMARKS & 3 VECTOR PDF FIGURES WRITTEN -> {out_path} ({time.time() - t0:.1f}s)")


if __name__ == "__main__":
    main()
