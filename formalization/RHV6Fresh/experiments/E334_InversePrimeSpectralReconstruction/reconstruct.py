"""E334 - reconstruction spectrale inverse depuis les seuls nombres premiers.

Entree : premiers et puissances de premiers (crible).  Sortie : frequences
tau_j, exposants d'amplitude beta_j = 1/2 + d_j, phases, contacts, reinjection.

Ce module ne lit AUCUN fichier de donnees externe et n'appelle aucune fonction
analytique de la serie de Dirichlet (pas de prolongement analytique).
Toutes les sorties sont ecrites dans results/ et figures/.
"""
import json
import os
import time

import numpy as np
from scipy.optimize import least_squares
from scipy.integrate import cumulative_simpson
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from common import (sieve_primes, prime_power_atoms, input_hash, background_b,
                    background_atoms, F_increment, F_value, J0_at,
                    taylor_transform, direct_transform, GaussWindow, HannWindow,
                    gl_nodes, Ei_complex)

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
FIG = os.path.join(HERE, "figures")
os.makedirs(RES, exist_ok=True)
os.makedirs(FIG, exist_ok=True)

CHECKS = []
SUMMARY = {}
T0 = time.time()


def check(cid, ok, detail):
    CHECKS.append({"id": cid, "status": "PASS" if ok else "FAIL", "detail": detail})
    print(f"[{cid}] {'PASS' if ok else 'FAIL'} : {detail}", flush=True)


def log(msg):
    print(f"[{time.time() - T0:7.1f}s] {msg}", flush=True)


def save_csv(name, header, rows):
    path = os.path.join(RES, name)
    with open(path, "w") as f:
        f.write(",".join(header) + "\n")
        for r in rows:
            f.write(",".join(f"{v:.12g}" if isinstance(v, (float, np.floating)) else str(v)
                             for v in r) + "\n")


# ---------------------------------------------------------------------------
# Donnees : crible jusqu'a 1e8 (sous-ensembles pour X plus petits)
# ---------------------------------------------------------------------------
XMAX = 10 ** 8
log("crible jusqu'a 1e8")
PRIMES = sieve_primes(XMAX)
N_ALL, LP_ALL, K_ALL = prime_power_atoms(XMAX, PRIMES)
SUMMARY["inputs"] = {
    "Xmax": XMAX, "n_primes": int(len(PRIMES)), "n_atoms_prime_powers": int(len(N_ALL)),
    "sha256_primes": input_hash(PRIMES),
    "sha256_atoms": input_hash(N_ALL.astype(np.int64)),
}
log(f"{len(PRIMES)} premiers, {len(N_ALL)} atomes")


def atoms_upto(X):
    m = N_ALL <= X
    return N_ALL[m], LP_ALL[m], K_ALL[m]


# ---------------------------------------------------------------------------
# Methode A : transformee fenetree des impulsions en u = log x
#   N(tau) = <A, phi e^{-i tau u}> / (1/2 * int phi)
#          = -[ sum Lambda(n) n^{-1/2} phi(log n) e^{-i tau log n}
#               - int b(u) phi(u) e^{-i tau u} du ] / int phi
# ---------------------------------------------------------------------------

def windowed_transform(X, window, taus, ua=None, ub=None):
    n, lp, _ = atoms_upto(X)
    u = np.log(n)
    ua = window.a if ua is None else ua
    ub = window.b if ub is None else ub
    sel = (u >= ua) & (u <= ub)
    wa = lp[sel] / np.sqrt(n[sel]) * window(u[sel])
    bu, bw = background_atoms(window, max(ua, window.a), min(ub, window.b))
    uu = np.concatenate((u[sel], bu))
    ww = np.concatenate((wa, -bw)).astype(complex)
    F = taylor_transform(uu, ww, taus)
    return -F / window.norm()


def model_peaks(window, taus, params):
    """params : liste (T, d, logm, psi) ; modele normalise sum m e^{i psi} Gt/norm."""
    out = np.zeros(len(taus), dtype=complex)
    for (T, d, lm, ps) in params:
        out += np.exp(lm + 1j * ps) * window.Gt(d + 1j * (T - taus))
    return out / window.norm()


def find_peaks(taus, N, thr):
    a = np.abs(N)
    i = np.nonzero((a[1:-1] > a[:-2]) & (a[1:-1] >= a[2:]) & (a[1:-1] > thr))[0] + 1
    pk = []
    for j in i:
        y0, y1, y2 = np.log(a[j - 1:j + 2])
        den = y0 - 2 * y1 + y2
        off = 0.5 * (y0 - y2) / den if den != 0 else 0.0
        pk.append(taus[j] + off * (taus[1] - taus[0]))
    return np.array(pk)


def one_peak(window, taus, p):
    T, d, lm, ps = p
    return np.exp(lm + 1j * ps) * window.Gt(d + 1j * (T - taus)) / window.norm()


def global_fit(window, tt, NN, comps, sig, span=6.0):
    """Ajustement conjoint de toutes les composantes (T, d, log m, psi),
    jacobienne creuse : chaque composante n'agit que sur |tau - T| < span*sig."""
    from scipy.sparse import lil_matrix
    K = len(comps)
    x0 = np.array([v for p in comps for v in p], dtype=float)
    idx = [np.nonzero(np.abs(tt - p[0]) < span * sig)[0] for p in comps]
    n = len(tt)

    def model(x):
        M = np.zeros(n, dtype=complex)
        for j in range(K):
            T, d, lm, ps = x[4 * j:4 * j + 4]
            sl = idx[j]
            M[sl] += np.exp(lm + 1j * ps) * window.Gt(d + 1j * (T - tt[sl])) / window.norm()
        return M

    def res(x):
        r = NN - model(x)
        return np.concatenate((r.real, r.imag))

    S = lil_matrix((2 * n, 4 * K), dtype=int)
    for j in range(K):
        for q in range(4):
            S[idx[j], 4 * j + q] = 1
            S[idx[j] + n, 4 * j + q] = 1
    sol = least_squares(res, x0, method="trf", jac_sparsity=S, x_scale="jac", max_nfev=60,
                        xtol=1e-14, ftol=1e-14, gtol=1e-14)
    x = sol.x
    comps = [tuple(x[4 * j:4 * j + 4]) for j in range(K)]
    return comps, model(x)


def method_A(X, kfac=5.0, ua=0.5, tau_max=250.0, dtau=0.01, thr=0.25, split_thr=2e-4,
             window=None, label=None, keep_grid=False):
    ub = np.log(X)
    W = window or GaussWindow.on_interval(ua, ub, kfac)
    taus = np.arange(5.0, tau_max + 1e-9, dtau)
    N = windowed_transform(X, W, taus)
    pk = find_peaks(taus, N, thr)
    sig = 1.0 / W.s
    tt, NN = taus[::4], N[::4]
    comps = []
    for T in pk:
        v = N[np.argmin(np.abs(taus - T))]
        comps.append((T, 0.0, np.log(max(abs(v), 1e-3)), np.angle(v)))
    comps, M = global_fit(W, tt, NN, comps, sig)
    nsplit = 0
    peakmax = np.max(np.abs(NN))
    for _ in range(4):
        r = NN - M
        # residu relatif local : fenetres glissantes de largeur 2 sigma
        added = []
        for j, p in enumerate(comps):
            loc = np.abs(tt - p[0]) < 2.0 * sig
            rel = np.sqrt(np.mean(np.abs(r[loc]) ** 2)) / peakmax
            if rel > split_thr:
                i = np.argmax(np.abs(r) * loc)
                Tn = tt[i]
                if all(abs(Tn - q[0]) > 0.15 * sig for q in comps + added):
                    added.append((Tn, 0.0, np.log(abs(r[i])), np.angle(r[i])))
        if not added:
            break
        # dedoublonnage des ajouts
        added.sort()
        ded = []
        for a_ in added:
            if not ded or a_[0] - ded[-1][0] > 0.5 * sig:
                ded.append(a_)
        trial = sorted(comps + ded)
        trial, Mt = global_fit(W, tt, NN, trial, sig)
        trial_keep = [p for p in trial if np.exp(p[2]) > 0.3]
        if len(trial_keep) < len(trial):
            trial, Mt = global_fit(W, tt, NN, trial_keep, sig)
        if len(trial) > len(comps) and np.sqrt(np.mean(np.abs(NN - Mt) ** 2)) < 0.5 * np.sqrt(np.mean(np.abs(NN - M) ** 2)):
            ded = [p for p in trial if all(abs(p[0] - q[0]) > 1e-9 for q in comps)]
            comps, M = trial, Mt
            nsplit += len(ded)
        else:
            break
    r = NN - M
    nsplit = len(comps) - len(pk)
    out_comps = []
    for p in sorted(comps):
        loc = np.abs(tt - p[0]) < 2.0 * sig
        rel = np.sqrt(np.mean(np.abs(r[loc]) ** 2)) / peakmax
        out_comps.append((p[0], p[1], np.exp(p[2]), np.angle(np.exp(1j * p[3])), rel))
    out_comps = [c for c in out_comps if 8.0 < c[0] < tau_max - 4 * sig and c[2] > 0.05]
    out = {"X": X, "window": W, "taus": taus, "N": N if keep_grid else None,
           "peaks": pk, "comps": out_comps, "sigma_tau": sig, "nsplit": nsplit,
           "global_rel_resid": float(np.sqrt(np.mean(np.abs(r) ** 2)) / peakmax)}
    if label:
        log(f"A[{label}] X={X:.0e} s={W.s:.3f} : {len(out_comps)} composantes "
            f"({nsplit} ajoutees au-dela des maxima locaux), sigma_tau={sig:.3f}, residu global {out['global_rel_resid']:.1e}")
    return out


# ---------------------------------------------------------------------------
# A0 : exactitude du moteur de transformee
# ---------------------------------------------------------------------------
log("A0 : exactitude du moteur")
n5, lp5, _ = atoms_upto(10 ** 5)
u5 = np.log(n5)
w5 = lp5 / np.sqrt(n5)
tt = np.linspace(5, 250, 41)
e_rel = np.max(np.abs(taylor_transform(u5, w5, tt) - direct_transform(u5, w5, tt))) / np.max(
    np.abs(direct_transform(u5, w5, tt)))
check("A0", e_rel < 1e-10, f"moteur de Taylor contre somme directe (X=1e5, 41 tau) : erreur relative {e_rel:.2e}")
SUMMARY["A0_engine_rel_err"] = float(e_rel)

# ---------------------------------------------------------------------------
# A : X = 1e8, fenetre gaussienne pleine [0.5, log X]
# ---------------------------------------------------------------------------
log("A : X = 1e8")
A8 = method_A(1e8, label="gauss", keep_grid=True)
W8 = A8["window"]
comps8 = A8["comps"]
rows = [(c[0], 0.5 + c[1], c[1], c[2], c[3], c[4]) for c in comps8]
save_csv("A_components_X1e8.csv", ["tau_hat", "beta_hat", "d_hat", "m_hat", "psi_hat", "local_rel_resid"], rows)
save_csv("A_transform_X1e8.csv", ["tau", "ReN", "ImN", "absN"],
         [(t, v.real, v.imag, abs(v)) for t, v in zip(A8["taus"][::2], A8["N"][::2])])
dd = np.array([c[1] for c in comps8])
mm = np.array([c[2] for c in comps8])
pp = np.array([c[3] for c in comps8])
rr = np.array([c[4] for c in comps8])
SUMMARY["A_X1e8"] = {
    "n_components": len(comps8), "n_split": A8["nsplit"], "sigma_tau": A8["sigma_tau"],
    "window_s": W8.s, "window_c": W8.c,
    "median_abs_d": float(np.median(np.abs(dd))), "max_abs_d_first10": float(np.max(np.abs(dd[:10]))),
    "median_abs_m_minus_1": float(np.median(np.abs(mm - 1))),
    "median_abs_psi": float(np.median(np.abs(pp))),
    "median_cluster_rel_resid": float(np.median(rr)),
    "tau_hat_first10": [float(c[0]) for c in comps8[:10]],
    "beta_hat_first10": [float(0.5 + c[1]) for c in comps8[:10]],
}
check("A1", np.median(rr) < 1e-3,
      f"modele de pics gaussiens exacts : residu relatif median des amas {np.median(rr):.2e}")
check("A2", np.median(np.abs(pp)) < 1e-2 and np.median(np.abs(mm - 1)) < 1e-2,
      f"phase des coefficients mediane |psi|={np.median(np.abs(pp)):.2e}, |m-1|={np.median(np.abs(mm - 1)):.2e} "
      "(normalisation cos(Tu), signe -1/2 coherents)")

# variante Hann (positions seules, interpolation parabolique)
log("A : variante Hann")
WH = HannWindow(0.5, np.log(1e8))
tH = np.arange(5.0, 250.0, 0.01)
NH = windowed_transform(1e8, WH, tH)
pkH = find_peaks(tH, NH, 0.25)
tauG = np.array([c[0] for c in comps8])
dH = np.array([np.min(np.abs(pkH - t)) for t in tauG[:30]])
check("A3", np.median(dH) < A8["sigma_tau"] / 10,
      f"Hann contre gaussienne (30 premieres) : ecart median {np.median(dH):.2e} (< sigma_tau/10)")
SUMMARY["A_hann"] = {"n_peaks": int(len(pkH)), "median_dev_first30": float(np.median(dH))}

# sous-fenetres par decade (frequences)
log("A : sous-fenetres par decade")
dec_rows = []
for k in range(1, 8):
    a_, b_ = np.log(10.0 ** k), np.log(10.0 ** (k + 1))
    Wd = GaussWindow.on_interval(a_, b_, 3.0)
    taus_d = np.arange(8.0, 60.0, 0.01)
    Nd = windowed_transform(1e8, Wd, taus_d)
    pkd = find_peaks(taus_d, Nd, 0.25)
    for t in tauG[tauG < 55][:10]:
        j = np.argmin(np.abs(pkd - t)) if len(pkd) else -1
        dec_rows.append((k, t, pkd[j] if j >= 0 else np.nan,
                         abs(Nd[np.argmin(np.abs(taus_d - t))])))
save_csv("A_decade_windows.csv", ["decade_k", "tau_hat_full", "tau_peak_decade", "absN_at_tau"], dec_rows)

# ---------------------------------------------------------------------------
# J : convergence en X et en longueur de fenetre
# ---------------------------------------------------------------------------
log("J : convergence")
J_rows = []
J_runs = {}
for X in [1e4, 1e5, 1e6, 1e7, 1e8]:
    r = A8 if X == 1e8 else method_A(X, label="conv", tau_max=70.0)
    J_runs[X] = r
    for j, c in enumerate(r["comps"][:12]):
        J_rows.append((X, "full", j + 1, c[0], 0.5 + c[1], c[2], r["sigma_tau"], 2 * np.pi / (np.log(X) - 0.5)))
for frac in [0.5, 0.75]:
    ubw = 0.5 + frac * (np.log(1e8) - 0.5)
    r = method_A(1e8, window=GaussWindow.on_interval(0.5, ubw, 5.0), label=f"L*{frac}", tau_max=70.0)
    J_runs[f"L{frac}"] = r
    for j, c in enumerate(r["comps"][:12]):
        J_rows.append((1e8, f"L*{frac}", j + 1, c[0], 0.5 + c[1], c[2], r["sigma_tau"], 2 * np.pi / (ubw - 0.5)))
save_csv("J_convergence.csv", ["X", "window", "j", "tau_hat", "beta_hat", "m_hat", "sigma_tau", "2pi_over_L"], J_rows)


def match(ref, cand, tol):
    out = []
    for t in ref:
        if len(cand) == 0:
            out.append(np.nan)
            continue
        k = np.argmin(np.abs(cand - t))
        out.append(cand[k] - t if abs(cand[k] - t) < tol else np.nan)
    return np.array(out)


conv = {}
ref10 = tauG[:10]
for X in [1e4, 1e5, 1e6, 1e7]:
    tc = np.array([c[0] for c in J_runs[X]["comps"]])
    dm = match(ref10, tc, 1.0)
    bc = np.array([0.5 + c[1] for c in J_runs[X]["comps"]])
    conv[f"{X:.0e}"] = {"n_comp": len(tc), "max_abs_dtau_vs_1e8_first10": float(np.nanmax(np.abs(dm))),
                        "n_matched_first10": int(np.sum(~np.isnan(dm))),
                        "beta_first3": [float(b) for b in bc[:3]]}
SUMMARY["J"] = conv
e6 = conv["1e+06"]["max_abs_dtau_vs_1e8_first10"]
e7 = conv["1e+07"]["max_abs_dtau_vs_1e8_first10"]
check("J1", conv["1e+07"]["n_matched_first10"] == 10 and e7 <= e6 + 1e-12,
      f"tau_1..10 stables : max|tau(1e6)-tau(1e8)|={e6:.2e}, max|tau(1e7)-tau(1e8)|={e7:.2e}")
check("J2", conv["1e+04"]["max_abs_dtau_vs_1e8_first10"] > 10 * e6 and max(e6, e7) < 1e-7,
      f"[a posteriori] plancher de precision atteint des X=1e6 : max|dtau| 1e4:{conv['1e+04']['max_abs_dtau_vs_1e8_first10']:.1e}, "
      f"1e5:{conv['1e+05']['max_abs_dtau_vs_1e8_first10']:.1e}, 1e6:{e6:.1e}, 1e7:{e7:.1e}")
fwhm_meas = []
for X in [1e4, 1e5, 1e6, 1e7, 1e8]:
    r = J_runs[X]
    fwhm_meas.append((X, 2.3548 * r["sigma_tau"], 2 * np.pi / (np.log(X) - 0.5), len(r["comps"])))
SUMMARY["J_resolution"] = [{"X": a, "fwhm_tau": b, "2pi_over_L": c, "n_components": d} for a, b, c, d in fwhm_meas]

# ---------------------------------------------------------------------------
# E : amplitudes par fenetres successives (8 fenetres sur [log 10, log X])
# ---------------------------------------------------------------------------
log("E : amplitudes par fenetres successives")
sw = 0.6
centers = np.linspace(np.log(10) + 5 * sw, np.log(1e8) - 5 * sw, 8)
tauF = tauG[tauG < 80]
taus_E = np.arange(8.0, 66.0, 0.02)
A_jk = np.zeros((len(tauF), len(centers)), dtype=complex)
coll = []
for k, c in enumerate(centers):
    Wk = GaussWindow(c, sw, 5.0)
    Nk = windowed_transform(1e8, Wk, taus_E)
    Bm = np.stack([Wk.Gt(1j * (t - taus_E)) / Wk.norm() for t in tauF], axis=1)
    coef, *_ = np.linalg.lstsq(Bm, Nk, rcond=None)
    A_jk[:, k] = coef
    coll.append((c, np.sqrt(np.mean(np.abs(Nk) ** 2)), np.sqrt(np.mean(np.abs(Nk - Bm @ coef) ** 2))))
E_rows, slopes = [], []
for j in range(min(10, len(tauF))):
    y = np.log(np.abs(A_jk[j]))
    A_ = np.vstack([centers, np.ones_like(centers)]).T
    (sl, ic), res, *_ = np.linalg.lstsq(A_, y, rcond=None)
    yfit = A_ @ np.array([sl, ic])
    se = np.sqrt(np.sum((y - yfit) ** 2) / (len(y) - 2) / np.sum((centers - centers.mean()) ** 2))
    ph = np.angle(A_jk[j])
    slopes.append((j + 1, tauF[j], sl, se, 0.5 + sl, comps8[j][1], np.std(ph), np.max(np.abs(ph))))
    for k, c in enumerate(centers):
        E_rows.append((j + 1, tauF[j], c, abs(A_jk[j, k]), np.angle(A_jk[j, k])))
save_csv("E_multiwindow_coefficients.csv", ["j", "tau_hat", "window_center_u", "abs_a", "arg_a"], E_rows)
save_csv("E_amplitude_slopes.csv", ["j", "tau_hat", "slope_d", "se_d", "beta_hat_multiwindow",
                                     "d_hat_fullwindow", "std_phase", "max_abs_phase"], slopes)
save_csv("E_collective.csv", ["window_center_u", "rms_N_collective", "rms_residual_after_modes"], coll)
sl_arr = np.array([s[2] for s in slopes])
se_arr = np.array([s[3] for s in slopes])
SUMMARY["E"] = {"window_s": sw, "centers": centers.tolist(),
                "slope_d_first10": sl_arr.tolist(), "se_d_first10": se_arr.tolist(),
                "max_abs_slope": float(np.max(np.abs(sl_arr)))}
check("E1", np.all(np.abs(sl_arr) < np.maximum(3 * se_arr, 5e-3)),
      f"pente d'amplitude par fenetres nulle a 3 ecarts-types (max |d|={np.max(np.abs(sl_arr)):.2e})")
dfull = np.array([s[5] for s in slopes])
check("E2", np.all(np.abs(sl_arr - dfull) < np.maximum(3 * se_arr, 5e-3)),
      "accord des deux estimateurs de d (pente multi-fenetres / pente de phase fenetre pleine)")

# ---------------------------------------------------------------------------
# B : serie de Dirichlet tronquee lissee (aucun prolongement)
# ---------------------------------------------------------------------------
log("B : serie de Dirichlet tronquee")
XB = 1e7
nB, lpB, _ = atoms_upto(XB)
uB = np.log(nB)
UB = np.log(XB)


def phiB(t):
    t = np.asarray(t, dtype=float)
    return np.where(t <= 0.5, 1.0, np.where(t >= 1.0, 0.0, np.cos(np.pi * (t - 0.5)) ** 2))


tauB = np.arange(8.0, 120.0, 0.02)
B_rows, B_sum = [], {}
B_curves = {}
for sg in [0.6, 0.75, 1.0]:
    L = taylor_transform(uB, lpB * nB ** (-sg) * phiB(uB / UB), tauB)
    gx, gw = gl_nodes(np.linspace(0, UB, 2001)[:-1], np.linspace(0, UB, 2001)[1:], 16)
    gx, gw = gx.ravel(), gw.ravel()
    pole = taylor_transform(gx, np.exp((1 - sg) * gx) * phiB(gx / UB) * gw, tauB)
    Lc = L - pole
    B_curves[sg] = (np.abs(L), np.abs(Lc))
    for name, cur in [("L", L), ("L_minus_pole", Lc)]:
        pk = find_peaks(tauB, cur, 0.0)
        a = np.abs(cur)
        # pics significatifs : au-dessus de la mediane + 3 MAD
        med = np.median(a)
        mad = np.median(np.abs(a - med))
        pk = np.array([p for p in pk if a[np.argmin(np.abs(tauB - p))] > med + 3 * mad])
        dm = match(tauG[tauG < 118], pk, 0.4)
        B_sum[f"sigma{sg}_{name}"] = {"n_peaks": int(len(pk)),
                                      "n_A_freqs_matched": int(np.sum(~np.isnan(dm))),
                                      "n_A_freqs": int(np.sum(tauG < 118)),
                                      "median_abs_dev": float(np.nanmedian(np.abs(dm))) if np.any(~np.isnan(dm)) else None}
        for p in pk:
            B_rows.append((sg, name, p, np.min(np.abs(tauG - p))))
save_csv("B_peaks.csv", ["sigma", "series", "tau_peak", "dist_to_nearest_A_freq"], B_rows)
SUMMARY["B"] = B_sum
check("B1", B_sum["sigma0.6_L_minus_pole"]["n_A_freqs_matched"] >= 0.8 * B_sum["sigma0.6_L_minus_pole"]["n_A_freqs"],
      f"sigma=0.6, pole soustrait : {B_sum['sigma0.6_L_minus_pole']['n_A_freqs_matched']}/"
      f"{B_sum['sigma0.6_L_minus_pole']['n_A_freqs']} frequences de A retrouvees a 0.4 pres")

# ---------------------------------------------------------------------------
# C : poursuite de modes sur les corrections par ecart D_n (X = 1e6)
#   D_n = C(p_{n+1}) - C(p_n),  C = J0 - F ; mode : densite
#   a e^{(gamma-1/2)(u-u_ref)} e^{u/2} cos(tau u - theta)/u, integree exactement sur chaque ecart.
#   v1 (pre-declaree) : tous les ecarts p >= 11, tau dans [8, 120], amplitude en u = 0.
#   v2 (refonte a posteriori, documentee) : ecarts p >= 1000 (repliement des grands ecarts en u),
#        tau dans [8, 60], amplitude rapportee au centre de la fenetre (decorrelation a/gamma).
# ---------------------------------------------------------------------------
log("C : poursuite de modes sur les ecarts")
XC = 1e6
nC, lpC, kC = atoms_upto(XC)
wC = lpC / np.log(nC)  # w(n) = 1/k
prC = PRIMES[PRIMES <= XC].astype(float)
a_all, b_all = prC[:-1], prC[1:]
Dn_all = (J0_at(b_all, nC, wC) - J0_at(a_all, nC, wC)) - F_increment(a_all, b_all, 8)


def run_C(tag, pmin, taumax, uref_mode, cid0):
    m_ = a_all >= pmin
    a_g, b_g, Dn = a_all[m_], b_all[m_], Dn_all[m_]
    ua_g, ub_g = np.log(a_g), np.log(b_g)
    du_g = ub_g - ua_g
    um_g = 0.5 * (ua_g + ub_g)
    node_u, node_w, node_g = [], [], []
    for q, msk in [(6, du_g < 0.02), (16, (du_g >= 0.02) & (du_g < 0.2)), (48, du_g >= 0.2)]:
        if not np.any(msk):
            continue
        nd, wt = gl_nodes(ua_g[msk], ub_g[msk], q)
        node_u.append(nd.ravel()); node_w.append(wt.ravel())
        node_g.append(np.repeat(np.nonzero(msk)[0], q))
    node_u = np.concatenate(node_u); node_w = np.concatenate(node_w); node_g = np.concatenate(node_g)
    G = len(a_g)
    base_node = node_w / node_u
    norm_g = um_g / (np.exp(um_g / 2) * du_g)

    def gap_mode(tau, gam, amp, th, uref):
        v = amp * base_node * np.exp(gam * node_u - (gam - 0.5) * uref) * np.cos(tau * node_u - th)
        return np.bincount(node_g, v, G)

    def refine(rn, Wt, x0, uref):
        sw_ = np.sqrt(Wt)
        def res(x):
            return sw_ * (rn - norm_g * gap_mode(*x, uref))
        lo = [x0[0] - 1.0, 0.0, 0.0, -10.0]
        hi = [x0[0] + 1.0, 1.0, 20.0, 10.0]
        x0 = np.clip(x0, np.array(lo) + 1e-9, np.array(hi) - 1e-9)
        return least_squares(res, x0, bounds=(lo, hi), x_scale="jac").x

    def uref_of(wa, wb):
        return 0.0 if uref_mode == "zero" else 0.5 * (wa + wb)

    ua0, ub0 = np.log(max(pmin, 11.0)), np.log(XC)
    taper = HannWindow(ua0, ub0)
    Wt_full = du_g * taper(um_g)
    ur = uref_of(ua0, ub0)
    resid = Dn.copy()
    modes = []
    tauS = np.arange(8.0, taumax, 0.02)
    for k in range(10):
        rn = resid * norm_g
        F = taylor_transform(um_g, Wt_full * rn, tauS)
        i = np.argmax(np.abs(F))
        x = refine(rn, Wt_full, np.array([tauS[i], 0.5, 2 * np.abs(F[i]) / np.sum(Wt_full), -np.angle(F[i])]), ur)
        modes.append(x)
        resid = resid - gap_mode(*x, ur)
    contrib = [gap_mode(*mm_, ur) for mm_ in modes]
    for cyc in range(2):
        for k in range(len(modes)):
            others = sum(contrib[j] for j in range(len(modes)) if j != k)
            modes[k] = refine((Dn - others) * norm_g, Wt_full, modes[k], ur)
            contrib[k] = gap_mode(*modes[k], ur)
    tC = np.array([mm_[0] for mm_ in modes])
    gam = np.array([mm_[1] for mm_ in modes])
    dA = np.array([np.min(np.abs(tauG - t)) for t in tC])
    save_csv(f"C_{tag}_modes.csv", ["extraction_order", "tau", "gamma", "amplitude_a", "theta_mod_2pi",
                                   "dist_to_nearest_A_freq"],
             [(k + 1, mm_[0], mm_[1], mm_[2], np.mod(mm_[3], 2 * np.pi), dA[k]) for k, mm_ in enumerate(modes)])
    edges = np.linspace(ua0, ub0, 4)
    Cw = []
    for wa, wb in zip(edges[:-1], edges[1:]):
        Wt = du_g * HannWindow(wa, wb)(um_g)
        urw = uref_of(wa, wb)
        for k in range(len(modes)):
            others = sum(contrib[j] for j in range(len(modes)) if j != k)
            x0 = modes[k].copy()
            if uref_mode != "zero":
                x0[2] = x0[2] * np.exp((x0[1] - 0.5) * (urw - ur))
            x = refine((Dn - others) * norm_g, Wt, x0, urw)
            Cw.append((wa, wb, k + 1, x[0], x[1], x[2], np.mod(x[3], 2 * np.pi)))
    save_csv(f"C_{tag}_window_consistency.csv", ["u_a", "u_b", "mode", "tau", "gamma", "amplitude_a",
                                                "theta_mod_2pi"], Cw)
    cw = np.array(Cw)
    sp_t = [float(np.ptp(cw[cw[:, 2] == k + 1, 3])) for k in range(len(modes))]
    sp_g = [float(np.ptp(cw[cw[:, 2] == k + 1, 4])) for k in range(len(modes))]
    out = {"pmin": pmin, "taumax": taumax, "n_gaps": int(G), "taus": tC.tolist(), "gammas": gam.tolist(),
           "amps": [float(mm_[2]) for mm_ in modes], "thetas": [float(np.mod(mm_[3], 2 * np.pi)) for mm_ in modes],
           "dist_to_A": dA.tolist(),
           "rms_D_before": float(np.sqrt(np.mean(Dn ** 2))),
           "rms_D_after10": float(np.sqrt(np.mean((Dn - sum(contrib)) ** 2))),
           "window_spread_tau": sp_t, "window_spread_gamma": sp_g}
    return out, tC, gam, cw


C1o, tC1, gam1, cw1 = run_C("v1", 11.0, 120.0, "zero", 1)
d10 = match(tauG[:10], tC1, 0.5)
check("C1", np.sum(~np.isnan(d10)) >= 8 and np.nanmax(np.abs(d10)) < 0.05,
      f"[v1] {np.sum(~np.isnan(d10))}/10 premieres frequences de A parmi les 10 modes, ecart max {np.nanmax(np.abs(d10)):.2e}")
check("C2", np.median(np.abs(gam1 - 0.5)) < 0.05, f"[v1] |gamma-1/2| median {np.median(np.abs(gam1 - 0.5)):.3f}")
check("C3", np.median(C1o["window_spread_tau"]) < 0.1,
      f"[v1] coherence par fenetres : etendue mediane tau {np.median(C1o['window_spread_tau']):.3f}, "
      f"gamma {np.median(C1o['window_spread_gamma']):.3f}")
C2o, tC, gam, cw = run_C("v2", 1000.0, 60.0, "center", 4)
dA2 = np.array(C2o["dist_to_A"])
check("C4", np.all(dA2 < 0.05),
      f"[v2, a posteriori] modes extraits sur des frequences de A : {np.sum(dA2 < 0.05)}/10 a 0.05 pres "
      f"(ecart median {np.median(dA2):.1e})")
check("C5", np.median(np.abs(gam - 0.5)) < 0.05, f"[v2] |gamma-1/2| median {np.median(np.abs(gam - 0.5)):.3f}, "
      f"max {np.max(np.abs(gam - 0.5)):.3f}")
check("C6", np.median(C2o["window_spread_tau"]) < 0.1,
      f"[v2] coherence par 3 fenetres : etendue mediane tau {np.median(C2o['window_spread_tau']):.3f}, "
      f"gamma {np.median(C2o['window_spread_gamma']):.3f}")
SUMMARY["C"] = {"v1": C1o, "v2": C2o}
modes = list(range(10))

# ---------------------------------------------------------------------------
# D : phase du mode brut, contacts, inversion tangentielle (X = 1e6)
#   R(u) = e^{-u/2}(psi(e^u) - e^u + 1/2 log(1 - e^{-2u}))   (constante omise)
# ---------------------------------------------------------------------------
log("D : phase du mode brut et contacts")
XD = 1e6
nD, lpD, _ = atoms_upto(XD)
uD = np.log(nD)
WD = GaussWindow.on_interval(0.5, np.log(XD), 5.0)
selD = [c for c in comps8 if c[0] < 110]
tD = np.array([c[0] for c in selD])
dD = np.array([c[1] for c in selD])
evalT = np.concatenate([tD, tD - 0.3 / WD.s, tD + 0.3 / WD.s])
vg = np.linspace(WD.a, WD.b, 1_300_001)
kern_base = np.exp(-vg / 2) * WD(vg)
gx, gw = gl_nodes(np.linspace(WD.a, WD.b, 3001)[:-1], np.linspace(WD.a, WD.b, 3001)[1:], 16)
gx, gw = gx.ravel(), gw.ravel()
smooth_w = (-np.exp(gx / 2) + 0.5 * np.log(-np.expm1(-2 * gx)) * np.exp(-gx / 2)) * WD(gx) * gw
RT = np.zeros(len(evalT), dtype=complex)
smooth_part = direct_transform(gx, smooth_w, evalT)
for i, t in enumerate(evalT):
    k = kern_base * np.exp(-1j * t * vg)
    I = cumulative_simpson(k.real, x=vg, initial=0) + 1j * cumulative_simpson(k.imag, x=vg, initial=0)
    K = I[-1] - I
    Kat = np.interp(uD, vg, K.real, left=K.real[0]) + 1j * np.interp(uD, vg, K.imag, left=K.imag[0])
    RT[i] = np.sum(lpD * Kat) + smooth_part[i]
RTn = RT / WD.norm()
Bm = np.stack([WD.Gt(d + 1j * (t - evalT)) / WD.norm() for t, d in zip(tD, dD)], axis=1)
aR, *_ = np.linalg.lstsq(Bm, RTn, rcond=None)
fitres = np.max(np.abs(Bm @ aR - RTn)) / np.max(np.abs(RTn))
theta = -np.angle(-aR)        # = arg rho
rho_abs = 1 / np.abs(aR)
beta_inv = tD / np.tan(theta)
beta_mod = np.sqrt(np.maximum(rho_abs ** 2 - tD ** 2, 0))
D_rows = []
touch_err, offs_err = [], []
for j in range(len(tD)):
    rho = (0.5 + dD[j]) + 1j * tD[j]
    Cm = np.exp((theta[j] + 0 * np.pi) / tD[j])
    Cp = np.exp((theta[j] + 1 * np.pi) / tD[j])
    T_inv = np.pi / np.log(Cp / Cm)
    b_inv = T_inv / np.tan(T_inv * np.log(Cm))
    # mode brut reconstruit : -2 Re(e^{(rho-1/2)u}/rho_hat) avec rho_hat recupere
    rho_hat = rho_abs[j] * np.exp(1j * theta[j])
    for kk in range(1, 4):
        uk = (theta[j] + kk * np.pi) / tD[j]
        val = np.real(np.exp(1j * tD[j] * uk) / rho_hat)
        env = 1 / abs(rho_hat)
        touch_err.append(abs(abs(val) - env) / env)
    # zero de densite (extremum du brut) le plus proche, phase psi de A
    psi = selD[j][3]
    uz = (np.pi / 2 - psi + np.pi) / tD[j]
    uc = (theta[j] + np.pi) / tD[j]
    off = uc - uz  # contact - zero de densite
    pred = -np.arctan((0.5 + dD[j]) / tD[j]) / tD[j]
    offs_err.append(abs(off - pred))
    D_rows.append((j + 1, tD[j], 0.5 + dD[j], theta[j], rho_abs[j], beta_inv[j], b_inv, beta_mod[j],
                   Cm, Cp, T_inv - tD[j], off, pred))
save_csv("D_contacts.csv", ["j", "tau_hat", "beta_hat_A", "theta_hat_raw", "abs_rho_hat", "beta_inversion",
                            "beta_inversion_from_contacts", "beta_from_abs_rho", "C_minus", "C_plus",
                            "T_inv_minus_tau", "offset_contact_minus_densityzero_u", "offset_pred_from_betaA"], D_rows)
SUMMARY["D"] = {"X": XD, "n_modes": int(len(tD)), "fit_rel_resid": float(fitres),
                "beta_inversion_first10": beta_inv[:10].tolist(),
                "median_abs_beta_inv_minus_half": float(np.median(np.abs(beta_inv - 0.5))),
                "max_abs_beta_inv_minus_half_first10": float(np.max(np.abs(beta_inv[:10] - 0.5))),
                "median_abs_beta_mod_minus_half": float(np.median(np.abs(beta_mod - 0.5))),
                "max_touch_err": float(np.max(touch_err)), "max_offset_err": float(np.max(offs_err))}
Tinv_err = max(abs(r[10]) for r in D_rows)
check("D1", Tinv_err < 1e-9, f"inversion T = pi/log(C+/C-) restitue tau_hat (identite) : ecart {Tinv_err:.1e}")
check("D2", np.max(touch_err) < 1e-12, f"le mode brut reconstruit touche son enveloppe aux contacts (identite) : {np.max(touch_err):.1e}")
check("D3", np.max(np.abs(beta_inv[:10] - 0.5)) < 0.05,
      f"phase brute mesuree -> beta par inversion, 10 premieres : max|beta-1/2|={np.max(np.abs(beta_inv[:10] - 0.5)):.2e}")
check("D4", np.max(offs_err) < 1e-3,
      f"contacts distincts des zeros de densite, decalage = -arctan(beta/T)/T : ecart max {np.max(offs_err):.1e}")

# ---------------------------------------------------------------------------
# H : reinjection des modes recuperes dans le champ de comptage (gaps <= 1e5)
# ---------------------------------------------------------------------------
log("H : reinjection")
XH = 1e5
prH = PRIMES[PRIMES <= XH].astype(float)
nH, lpH, _ = atoms_upto(XH)
wH = lpH / np.log(nH)
aH, bH = prH[:-1], prH[1:]
DH = (J0_at(bH, nH, wH) - J0_at(aH, nH, wH)) - F_increment(aH, bH, 8)
rhos = np.array([(0.5 + c[1]) + 1j * c[0] for c in comps8])
mult = np.array([c[2] for c in comps8])
contrib = np.zeros((len(rhos), len(aH)))
la, lb = np.log(aH), np.log(bH)
for j, r in enumerate(rhos):
    contrib[j] = -2 * np.real(Ei_complex(r * lb) - Ei_complex(r * la))
H_rows = []
Ks = [0, 1, 3, 10, 30, 50, 100, len(rhos)]
for K in Ks:
    if K > len(rhos):
        continue
    S = contrib[:K].sum(axis=0) if K > 0 else 0.0
    res = DH - S
    nres = res * (np.log(aH) / (np.sqrt(aH) * (lb - la))) * (lb - la)
    H_rows.append((K, np.sqrt(np.mean(res ** 2)), np.max(np.abs(res)),
                   np.sqrt(np.mean(res[aH > 1e3] ** 2)), np.corrcoef(DH, S)[0, 1] if K > 0 else 0.0))
save_csv("H_reinjection.csv", ["K", "rms_gap_residual", "max_gap_residual", "rms_gap_residual_p_gt_1e3", "corr_D_SK"], H_rows)
rmsH = [r[1] for r in H_rows]
SUMMARY["H"] = {"X": XH, "n_gaps": int(len(aH)), "rows": [list(map(float, r)) for r in H_rows]}
check("H1", all(rmsH[i + 1] <= rmsH[i] * 1.001 for i in range(len(rmsH) - 1)),
      f"residu par ecart decroissant avec K : " + ", ".join(f"K={r[0]}:{r[1]:.3f}" for r in H_rows))

# ---------------------------------------------------------------------------
# G : regularite - S_K lisse, convergence sur les ecarts / aux evenements, Gibbs
# ---------------------------------------------------------------------------
log("G : regularite")
xg = np.exp(np.linspace(np.log(2.5), np.log(60.0), 40001))
nG, lpG, _ = atoms_upto(100)
wG = lpG / np.log(nG)
Cx = J0_at(xg, nG, wG) - F_value(xg)
ev = nG[(nG > 2.5) & (nG < 60)]
uxg = np.log(xg)
dist = np.min(np.abs(uxg[:, None] - np.log(ev)[None, :]), axis=1)
G_rows = []
EiG = np.stack([-2 * np.real(Ei_complex(r * uxg)) for r in rhos])
for K in [3, 10, 30, len(rhos)]:
    S = EiG[:K].sum(axis=0)
    err = S - Cx
    inter = dist > 0.05
    at_ev = []
    gib = []
    for e_ in ev:
        Se = (-2 * np.real(Ei_complex(rhos[:K] * np.log(e_)))).sum()
        Ce = J0_at(np.array([e_]), nG, wG)[0] - F_value(np.array([e_]))[0]
        at_ev.append(abs(Se - Ce))
        jump = wG[np.argmin(np.abs(nG - e_))]
        right = (uxg > np.log(e_)) & (uxg < np.log(e_) + 0.05)
        if np.any(right):
            gib.append(np.max(err[right]) / jump)
    G_rows.append((K, np.max(np.abs(err[inter])), np.sqrt(np.mean(err[inter] ** 2)),
                   np.median(at_ev), np.max(at_ev), np.median(gib)))
save_csv("G_regularity.csv", ["K", "sup_err_open_gaps_dist_gt_0.05", "rms_err_open_gaps", "median_err_at_events_halfjump",
                              "max_err_at_events", "median_overshoot_over_jump_right_side"], G_rows)
SUMMARY["G"] = {"rows": [list(map(float, r)) for r in G_rows],
                "statement": "C = J0 - F est C^infini sur chaque ecart ouvert, saute de w(p^k) en p^k ; "
                             "A est une mesure (atomes + densite lisse) ; aucune affirmation de non-derivabilite."}
check("G1", G_rows[-1][1] < G_rows[0][1] and G_rows[-1][3] < G_rows[0][3],
      f"convergence : sup ecarts {G_rows[0][1]:.3f} -> {G_rows[-1][1]:.3f}, aux evenements (demi-saut) "
      f"{G_rows[0][3]:.3f} -> {G_rows[-1][3]:.3f}")

# ---------------------------------------------------------------------------
# Section 7 : resolution requise par ecart, T_req = pi p / g
# ---------------------------------------------------------------------------
log("Section 7 : resolution")
gaps = np.diff(PRIMES).astype(float)
pp_ = PRIMES[:-1].astype(float)
Treq = np.pi * pp_ / gaps
R_rows = []
tmax_rec = tauG.max()
for k in range(1, 8):
    m = (pp_ >= 10 ** k) & (pp_ < 10 ** (k + 1))
    q = np.quantile(Treq[m], [0.05, 0.5, 0.95])
    R_rows.append((k, int(m.sum()), q[0], q[1], q[2], float(np.mean(Treq[m] <= tmax_rec)),
                   float(np.median(np.searchsorted(np.sort(tauG), Treq[m])))))
save_csv("res_Treq_by_decade.csv", ["decade_k", "n_gaps", "Treq_q05", "Treq_median", "Treq_q95",
                                    "frac_Treq_le_max_recovered_tau", "median_n_recovered_modes_below_Treq"], R_rows)
SUMMARY["resolution"] = {"max_recovered_tau": float(tmax_rec), "rows": [list(map(float, r)) for r in R_rows]}

# ---------------------------------------------------------------------------
# Figures
# ---------------------------------------------------------------------------
log("figures")
fig, ax = plt.subplots(2, 1, figsize=(12, 7))
ax[0].plot(A8["taus"], np.abs(A8["N"]), lw=0.6, color="#1f4e79")
ax[0].plot(tauG, [c[2] * np.exp(c[1] * W8.c) for c in comps8], "o", ms=3, color="#c0392b", label="composantes ajustees")
ax[0].set_xlabel("tau"); ax[0].set_ylabel("|N(tau)|"); ax[0].legend()
ax[0].set_title("E334-A : transformee fenetree des impulsions (premiers seuls, X=1e8)")
ax[1].semilogy(tauG, np.abs(dd) + 1e-16, ".", label="|d_hat| (pente de phase)")
ax[1].semilogy(tauG, np.abs(mm - 1) + 1e-16, ".", label="|m_hat - 1|")
ax[1].semilogy(tauG, rr, ".", label="residu relatif de l'amas")
ax[1].set_xlabel("tau_hat"); ax[1].legend()
fig.tight_layout(); fig.savefig(os.path.join(FIG, "fig_A_transform_X1e8.png"), dpi=130); plt.close(fig)

fig, ax = plt.subplots(1, 2, figsize=(12, 4.5))
for X in [1e4, 1e5, 1e6, 1e7]:
    tc = np.array([c[0] for c in J_runs[X]["comps"]])
    dm = match(ref10, tc, 1.0)
    ax[0].semilogy(range(1, 11), np.abs(dm) + 1e-16, "o-", label=f"X={X:.0e}")
ax[0].set_xlabel("j"); ax[0].set_ylabel("|tau_j(X) - tau_j(1e8)|"); ax[0].legend()
xs = [r[0] for r in fwhm_meas]
ax[1].loglog(xs, [r[1] for r in fwhm_meas], "o-", label="FWHM en tau (gaussienne)")
ax[1].loglog(xs, [r[2] for r in fwhm_meas], "s--", label="2 pi / L")
ax[1].set_xlabel("X"); ax[1].legend(); ax[1].set_title("resolution")
fig.tight_layout(); fig.savefig(os.path.join(FIG, "fig_J_convergence.png"), dpi=130); plt.close(fig)

fig, ax = plt.subplots(1, 2, figsize=(12, 4.5))
for j in range(min(10, len(tauF))):
    ax[0].plot(centers, np.log(np.abs(A_jk[j])), "o-", ms=3, label=f"tau={tauF[j]:.2f}")
ax[0].set_xlabel("centre de fenetre u"); ax[0].set_ylabel("log|a_jk|"); ax[0].legend(fontsize=6)
ax[0].set_title("E334-E : amplitude individuelle par fenetre")
ax[1].plot([c[0] for c in coll], [c[1] for c in coll], "o-", label="RMS collectif |N_k|")
ax[1].plot([c[0] for c in coll], [c[2] for c in coll], "s-", label="residu apres modes")
ax[1].set_yscale("log"); ax[1].legend(); ax[1].set_xlabel("centre u")
fig.tight_layout(); fig.savefig(os.path.join(FIG, "fig_E_amplitudes.png"), dpi=130); plt.close(fig)

fig, ax = plt.subplots(3, 1, figsize=(12, 8), sharex=True)
for i, sg in enumerate([0.6, 0.75, 1.0]):
    ax[i].plot(tauB, B_curves[sg][0], lw=0.6, label="|L_X|")
    ax[i].plot(tauB, B_curves[sg][1], lw=0.6, label="|L_X - pole|")
    for t in tauG[tauG < 120]:
        ax[i].axvline(t, color="grey", lw=0.3)
    ax[i].set_ylabel(f"sigma={sg}"); ax[i].legend(fontsize=7)
ax[2].set_xlabel("tau (traits gris : frequences de A)")
fig.tight_layout(); fig.savefig(os.path.join(FIG, "fig_B_dirichlet.png"), dpi=130); plt.close(fig)

fig, ax = plt.subplots(1, 2, figsize=(12, 4.5))
ax[0].plot(tC1, gam1, "x", label="v1 (p>=11, tau<=120)")
ax[0].plot(tC, gam, "o", label="v2 (p>=1000, tau<=60)")
ax[0].axhline(0.5, color="grey", lw=0.5); ax[0].legend()
ax[0].set_xlabel("tau (methode C)"); ax[0].set_ylabel("gamma")
ax[0].set_title("E334-C : modes extraits des ecarts")
for k in range(10):
    sub = cw[cw[:, 2] == k + 1]
    ax[1].plot(sub[:, 0], sub[:, 4], "o-", ms=3)
ax[1].set_xlabel("debut de fenetre u (v2)"); ax[1].set_ylabel("gamma par fenetre")
fig.tight_layout(); fig.savefig(os.path.join(FIG, "fig_C_pursuit.png"), dpi=130); plt.close(fig)

fig, ax = plt.subplots(1, 2, figsize=(12, 4.5))
ax[0].plot(tD, beta_inv, "o", label="beta par inversion de la phase brute")
ax[0].plot(tD, 0.5 + dD, "s", ms=3, label="beta_hat (A)")
ax[0].set_xlabel("tau"); ax[0].legend()
j0 = 0
uu = np.linspace(2.0, 2.0 + 6 * np.pi / tD[j0], 4000)
rho_h = rho_abs[j0] * np.exp(1j * theta[j0])
raw = -2 * np.real(np.exp(1j * tD[j0] * uu) / rho_h)
ax[1].plot(uu, raw, label="mode brut reconstruit (normalise)")
ax[1].plot(uu, 2 / rho_abs[j0] * np.ones_like(uu), "k--", lw=0.5)
ax[1].plot(uu, -2 / rho_abs[j0] * np.ones_like(uu), "k--", lw=0.5)
for kk in range(-1, 12):
    uc = (theta[j0] + kk * np.pi) / tD[j0]
    uz = (np.pi / 2 + kk * np.pi) / tD[j0]
    if uu[0] < uc < uu[-1]:
        ax[1].axvline(uc, color="#c0392b", lw=0.6)
    if uu[0] < uz < uu[-1]:
        ax[1].axvline(uz, color="#27ae60", lw=0.6, ls=":")
ax[1].set_title("contacts (rouge) / zeros de densite (vert)")
fig.tight_layout(); fig.savefig(os.path.join(FIG, "fig_D_contacts.png"), dpi=130); plt.close(fig)

fig, ax = plt.subplots(2, 1, figsize=(12, 7))
ax[0].plot(xg, Cx, "k", lw=0.8, label="C = J0 - F")
for K in [3, 10, len(rhos)]:
    ax[0].plot(xg, EiG[:K].sum(axis=0), lw=0.6, label=f"S_K, K={K}")
ax[0].set_xscale("log"); ax[0].legend(fontsize=7); ax[0].set_title("E334-G : sommes finies lisses, limite en escalier")
ax[1].semilogy([r[0] for r in H_rows], [r[1] for r in H_rows], "o-", label="RMS residu par ecart (p<=1e5)")
ax[1].set_xscale("symlog"); ax[1].set_xlabel("K modes reinjectes"); ax[1].legend()
fig.tight_layout(); fig.savefig(os.path.join(FIG, "fig_G_H_regularity_reinjection.png"), dpi=130); plt.close(fig)

fig, ax = plt.subplots(figsize=(8, 4.5))
idx = np.random.default_rng(0).choice(len(Treq), 200000, replace=False)
ax.loglog(pp_[idx], Treq[idx], ",", alpha=0.3)
ax.axhline(tmax_rec, color="r", label="tau max recupere")
ax.set_xlabel("p_n"); ax.set_ylabel("T_req = pi p / g"); ax.legend()
fig.tight_layout(); fig.savefig(os.path.join(FIG, "fig_res_Treq.png"), dpi=130); plt.close(fig)

# sauvegarde des composantes pour la validation (sans aucune donnee externe)
np.savez(os.path.join(RES, "recovered.npz"),
         tau=tauG, d=dd, m=mm, psi=pp, taus_A=A8["taus"], N_A=A8["N"],
         window=np.array([W8.c, W8.s, W8.k]), tauC=tC, gamC=gam,
         theta_D=theta, tau_D=tD, beta_inv=beta_inv,
         tau_hann=pkH, B_peaks_06=np.array([r[2] for r in B_rows if r[0] == 0.6 and r[1] == "L_minus_pole"]),
         Jtaus_1e6=np.array([c[0] for c in J_runs[1e6]["comps"]]),
         Jtaus_1e7=np.array([c[0] for c in J_runs[1e7]["comps"]]),
         slopeE=sl_arr, seE=se_arr)
SUMMARY["runtime_s"] = time.time() - T0
with open(os.path.join(RES, "reconstruction_summary.json"), "w") as f:
    json.dump(SUMMARY, f, indent=1, default=float)
with open(os.path.join(RES, "checks_reconstruction.json"), "w") as f:
    json.dump(CHECKS, f, indent=1)
log("reconstruction terminee")
