"""E335 - reconstruction du premier mode depuis les seuls nombres premiers.

Entree : crible des premiers <= 1e8 et puissances de premiers.  Aucun fichier de
donnees n'est lu, aucune hauteur de reference n'est utilisee, aucun prolongement
analytique n'est evalue.  Sorties : results/*.csv, results/reconstruction_summary.json,
results/checks_reconstruction.json, figures/fig_B_convergence.png, figures/fig_D_contacts.png.

Parties : A (premier mode, incertitudes), B (convergence, cinq sources),
C (fenetres I1..I5 avec parametres reconstruits), D (phase brute, contacts).
"""
import json
import os
import time

import numpy as np
from scipy.integrate import cumulative_simpson
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from common_e335 import (sieve_primes, prime_power_atoms, input_hash, background_b,
                         background_atoms, F_increment, F_value, J0_at, dF_du,
                         taylor_transform, direct_transform, GaussWindow, HannWindow,
                         gl_nodes, Ei_complex, find_peaks, global_fit, li_inverse,
                         b_mode, d_mode_quad)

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
    with open(os.path.join(RES, name), "w") as f:
        f.write(",".join(header) + "\n")
        for r in rows:
            f.write(",".join(f"{v:.15g}" if isinstance(v, (float, np.floating)) else str(v) for v in r) + "\n")


class HannWindowGt(HannWindow):
    """Hann avec transformee exacte : sin^2 = 1/2 - (e^{iw(u-a)} + e^{-iw(u-a)})/4."""

    def Gt(self, z):
        z = np.asarray(z, dtype=complex)
        a, b = self.a, self.b
        w = 2 * np.pi / (b - a)

        def I(y):
            return (np.exp(y * b) - np.exp(y * a)) / y
        return 0.5 * I(z) - 0.25 * np.exp(-1j * w * a) * I(z + 1j * w) - 0.25 * np.exp(1j * w * a) * I(z - 1j * w)


# ---------------------------------------------------------------------------
# Donnees
# ---------------------------------------------------------------------------
XMAX = 10 ** 8
log("crible jusqu'a 1e8")
PRIMES = sieve_primes(XMAX)
N_ALL, LP_ALL, K_ALL = prime_power_atoms(XMAX, PRIMES)
W_ALL = LP_ALL / np.log(N_ALL)
SUMMARY["inputs"] = {"Xmax": XMAX, "n_primes": int(len(PRIMES)), "n_atoms_prime_powers": int(len(N_ALL)),
                     "sha256_primes": input_hash(PRIMES), "sha256_atoms": input_hash(N_ALL.astype(np.int64))}
log(f"{len(PRIMES)} premiers, {len(N_ALL)} atomes")

# corrections D_n sur tous les ecarts p_n -> p_{n+1} <= 1e8 (canal J, demi-saut)
log("corrections D_n sur tous les ecarts")
PA, PB = PRIMES[:-1].astype(float), PRIMES[1:].astype(float)
D_ALL = (J0_at(PB, N_ALL, W_ALL) - J0_at(PA, N_ALL, W_ALL)) - F_increment(PA, PB, 8)
U_MID = 0.5 * (np.log(PA) + np.log(PB))
GAP = (PB - PA)
GCLASS = np.where(GAP % 6 == 2, 1.0, np.where(GAP % 6 == 4, -1.0, 0.0))
log("positions par le rang seul li^{-1}(n)")
XRANK = li_inverse(np.arange(1, len(PRIMES) + 1, dtype=float))

# ---------------------------------------------------------------------------
# Transformees normalisees N(tau) = <A, phi e^{-i tau u}> / (1/2 int phi)
# ---------------------------------------------------------------------------


def transform_source(src, X, W, taus):
    ua, ub = W.a, min(W.b, np.log(X))
    if src in ("1", "2", "5"):
        m = N_ALL <= X
        if src == "1":
            m &= K_ALL == 1
        n, lp = N_ALL[m], LP_ALL[m]
        u = np.log(n)
        sel = (u >= ua) & (u <= ub)
        uu, ww = u[sel], lp[sel] / np.sqrt(n[sel]) * W(u[sel])
        if src != "2":
            bu, bw = background_atoms(W, max(ua, W.a), ub)
            uu, ww = np.concatenate((uu, bu)), np.concatenate((ww, -bw))
        return -taylor_transform(uu, ww.astype(complex), taus) / W.norm()
    if src == "3":
        m = PB <= X
        u = U_MID[m]
        sel = (u >= ua) & (u <= ub)
        u = u[sel]
        ww = D_ALL[m][sel] * u * np.exp(-u / 2) * W(u)
        return -taylor_transform(u, ww.astype(complex), taus) / W.norm()
    if src in ("4a", "4b"):
        m = XRANK <= X
        x = XRANK[m]
        u = np.log(x)
        sel = (u >= ua) & (u <= ub)
        if src == "4a":
            ww = np.log(x[sel]) / np.sqrt(x[sel]) * W(u[sel])
            bu, bw = background_atoms(W, max(ua, W.a), ub)
            uu, ww = np.concatenate((u[sel], bu)), np.concatenate((ww, -bw))
        else:
            cl = GCLASS[:len(x)] if len(x) <= len(GCLASS) else np.concatenate((GCLASS, [0.0]))[:len(x)]
            ww = cl[sel] * np.log(x[sel]) / np.sqrt(x[sel]) * W(u[sel])
            uu = u[sel]
        return -taylor_transform(uu, ww.astype(complex), taus) / W.norm()
    raise ValueError(src)


def fit_modes(W, taus, N, tmax_keep=60.0, thr=0.25):
    """Pics (maxima locaux > thr) puis ajustement conjoint ; composantes 8 < T < tmax_keep."""
    pk = find_peaks(taus, N, thr)
    sig = 1.0 / W.s if hasattr(W, "s") else 2 * np.pi / (W.b - W.a)
    tt, NN = taus[::4], N[::4]
    comps = []
    for T in pk:
        v = N[np.argmin(np.abs(taus - T))]
        comps.append((T, 0.0, np.log(max(abs(v), 1e-3)), np.angle(v)))
    comps, M = global_fit(W, tt, NN, comps, sig)
    r = NN - M
    out = sorted([(c[0], c[1], np.exp(c[2]), float(np.angle(np.exp(1j * c[3])))) for c in comps
                  if 8.0 < c[0] < tmax_keep])
    peakmax = np.max(np.abs(NN))
    loc_res = []
    for c in out:
        loc = np.abs(tt - c[0]) < 2.0 * sig
        loc_res.append(float(np.sqrt(np.mean(np.abs(r[loc]) ** 2)) / peakmax) if np.any(loc) else np.nan)
    return {"comps": out, "peaks": pk, "sig": sig, "rms_resid": float(np.sqrt(np.mean(np.abs(r) ** 2))),
            "loc_res": loc_res, "absN": np.abs(N)}


# ---------------------------------------------------------------------------
# A0 : moteur
# ---------------------------------------------------------------------------
log("A0 : moteur de Taylor")
n5, lp5, _ = N_ALL[N_ALL <= 1e5], LP_ALL[N_ALL <= 1e5], None
tt0 = np.linspace(5, 66, 41)
w5 = lp5 / np.sqrt(n5)
e_rel = np.max(np.abs(taylor_transform(np.log(n5), w5, tt0) - direct_transform(np.log(n5), w5, tt0))) / \
    np.max(np.abs(direct_transform(np.log(n5), w5, tt0)))
check("A0", e_rel < 1e-10, f"moteur de Taylor contre somme directe (X=1e5) : erreur relative {e_rel:.2e}")

TAUS = np.arange(5.0, 66.0 + 1e-9, 0.01)

# ---------------------------------------------------------------------------
# A : premier mode, X = 1e8, variantes de fenetre et de X
# ---------------------------------------------------------------------------
log("A : premier mode (source 5)")
A_rows = []
variants = {}


def first_mode(fit):
    c = fit["comps"]
    return c[0] if c else None


for X in [1e6, 3e6, 1e7, 3e7, 1e8]:
    W = GaussWindow.on_interval(0.5, np.log(X), 5.0)
    N = transform_source("5", X, W, TAUS)
    f = fit_modes(W, TAUS, N)
    variants[f"gauss_k5_ua0.5_X{X:.0e}"] = (f, W, N)
for lab, (k, ua) in {"gauss_k4_ua0.5": (4.0, 0.5), "gauss_k6_ua0.5": (6.0, 0.5),
                     "gauss_k5_ua1": (5.0, 1.0), "gauss_k5_ua2": (5.0, 2.0)}.items():
    W = GaussWindow.on_interval(ua, np.log(1e8), k)
    N = transform_source("5", 1e8, W, TAUS)
    variants[lab + "_X1e+08"] = (fit_modes(W, TAUS, N), W, N)
WH = HannWindowGt(0.5, np.log(1e8))
NH = transform_source("5", 1e8, WH, TAUS)
variants["hann_ua0.5_X1e+08"] = (fit_modes(WH, TAUS, NH), WH, NH)

REF = "gauss_k5_ua0.5_X1e+08"
fref, Wref, Nref = variants[REF]
c1 = first_mode(fref)
T1, d1, m1, psi1 = c1
for lab, (f, W, N) in variants.items():
    c = first_mode(f)
    A_rows.append((lab, c[0], 0.5 + c[1], c[1], c[2], c[3], f["loc_res"][0], f["sig"],
                   f["comps"][1][0] if len(f["comps"]) > 1 else np.nan, len(f["comps"])))
save_csv("A_first_mode_variants.csv", ["variant", "T1_hat", "beta1_hat_ia", "d1_hat", "m1_hat", "psi1_hat",
                                       "local_rel_resid", "sigma_tau", "T2_hat", "n_components_8_60"], A_rows)
save_csv("A_transform_X1e8_raw.csv", ["tau", "ReN", "ImN", "absN"],
         [(t, v.real, v.imag, abs(v)) for t, v in zip(TAUS[::2], Nref[::2]) if t <= 40])
T_all = np.array([r[1] for r in A_rows])
B_all = np.array([r[2] for r in A_rows])
uT = float(np.max(np.abs(T_all - T1)))
uB_ia = float(np.max(np.abs(B_all - (0.5 + d1))))
check("A1", fref["loc_res"][0] < 1e-3,
      f"X=1e8 : premier mode T1={T1:.10f}, residu relatif local {fref['loc_res'][0]:.2e}")
check("A2", uT < 1e-6, f"etendue de T1 sur {len(A_rows)} variantes (fenetres, X) : max|dT|={uT:.2e}")
check("A3", abs(m1 - 1) < 1e-3 and abs(psi1) < 1e-3, f"m1={m1:.9f}, psi1={psi1:.2e}")
SUMMARY["A"] = {"T1_hat": T1, "d1_hat_ia": d1, "beta1_hat_ia": 0.5 + d1, "m1_hat": m1, "psi1_hat": psi1,
                "uncertainty_T1_variants": uT, "uncertainty_beta_ia_variants": uB_ia,
                "sigma_tau_ref": fref["sig"], "window_ref": [Wref.c, Wref.s, Wref.k],
                "T2_hat": fref["comps"][1][0], "components_ref": [list(map(float, c)) for c in fref["comps"]]}
log(f"A : T1={T1:.12f}  beta(i-a)={0.5 + d1:.12f}  m1={m1:.9f}  u_T={uT:.1e}")

# (i-b) pente d'amplitude normalisee, 8 fenetres s = 0.6, iteration a pente nulle
MODES = np.array([c[0] for c in fref["comps"] if c[0] < 64])
sw = 0.6
taus_w = np.arange(8.0, 66.0, 0.02)


def multiwindow_slope(centers, transform_fn, basis_fn, beta0, it=6, Ns=None):
    """Coefficients de chaque mode par fenetre ; iteration conjointe beta_j <- beta_j + pente_j(log|a_j|).
    Retour : beta (vecteur, un par mode de MODES), erreurs types, coefficients a[j, k], historique."""
    if Ns is None:
        Ns = [transform_fn(c) for c in centers]
    b0 = np.full(len(MODES), float(beta0))
    hist = []
    A_ = np.vstack([centers, np.ones_like(centers)]).T
    for _ in range(it):
        a = np.zeros((len(MODES), len(centers)), dtype=complex)
        for k, (c, Nk) in enumerate(zip(centers, Ns)):
            Wk = GaussWindow(c, sw, 5.0)
            Bm = basis_fn(Wk, MODES, b0)
            coef, *_ = np.linalg.lstsq(Bm, Nk, rcond=None)
            a[:, k] = coef
        y = np.log(np.abs(a))
        sol, *_ = np.linalg.lstsq(A_, y.T, rcond=None)
        sl = sol[0]
        res = y.T - A_ @ sol
        se = np.sqrt(np.sum(res ** 2, axis=0) / max(len(centers) - 2, 1) / np.sum((centers - centers.mean()) ** 2))
        hist.append((b0[0], sl[0], se[0], b0[1], sl[1], b0[2], sl[2]))
        b0 = b0 + sl
        if np.max(np.abs(sl[:4])) < 1e-13:
            break
    return b0, se, a, hist


log("A : beta (i-b) normalise multi-fenetres")
cent_n = np.linspace(np.log(10) + 5 * sw, np.log(1e8) - 5 * sw, 8)
b_ib, se_ib, a_ib, h_ib = multiwindow_slope(
    cent_n, lambda c: transform_source("5", 1e8, GaussWindow(c, sw, 5.0), taus_w),
    lambda Wk, Ts, b0s: np.stack([Wk.Gt((b0 - 0.5) + 1j * (T - taus_w)) / Wk.norm() for T, b0 in zip(Ts, b0s)], axis=1),
    0.5 + 0.0)
BV_ib, SE_ib, AA_ib = b_ib, se_ib, a_ib
b_ib, se_ib, a_ib = b_ib[0], se_ib[0], a_ib[0]
log(f"beta(i-b) = {b_ib:.12f} (se {se_ib:.1e})")

# (ii-a) champ brut dC = dJ0 - dF, sans aucune normalisation : modele -e^{beta u}e^{iTu}/u


def raw_transform(c):
    Wk = GaussWindow(c, sw, 5.0)
    u = np.log(N_ALL)
    sel = (u >= Wk.a) & (u <= Wk.b)
    bu, bw = background_atoms(Wk, Wk.a, Wk.b, fun=dF_du)
    uu = np.concatenate((u[sel], bu))
    ww = np.concatenate((W_ALL[sel] * Wk(u[sel]), -bw))
    return taylor_transform(uu, ww.astype(complex), taus_w)


def raw_dn_transform(c):
    Wk = GaussWindow(c, sw, 5.0)
    sel = (U_MID >= Wk.a) & (U_MID <= Wk.b)
    return taylor_transform(U_MID[sel], (D_ALL[sel] * Wk(U_MID[sel])).astype(complex), taus_w)


_GLN = {}


def raw_basis(Wk, Ts, b0s):
    """Base brute de tous les modes : B[tau, j] = -int phi e^{(beta_j + i(T_j - tau))u}/u du (Gauss-Legendre),
    calculee par un seul produit matriciel e^{-i tau u} @ f_j(u)."""
    key = Wk.c
    if key not in _GLN:
        e = np.linspace(Wk.a, Wk.b, 401)
        x, w = gl_nodes(e[:-1], e[1:], 12)
        x, w = x.ravel(), w.ravel()
        _GLN[key] = (x, w, np.exp(-1j * np.outer(taus_w, x)))
    x, w, E = _GLN[key]
    f = -(Wk(x) * w / x)[:, None] * np.exp(np.outer(x, np.asarray(b0s) + 1j * np.asarray(Ts)))
    return E @ f


log("A : beta (ii-a) champ brut")
b_iia, se_iia, a_iia, h_iia = multiwindow_slope(cent_n, raw_transform, raw_basis, 0.0)
BV_iia, SE_iia, AA_iia = b_iia, se_iia, a_iia
b_iia, se_iia, a_iia = b_iia[0], se_iia[0], a_iia[0]
log(f"beta(ii-a) = {b_iia:.12f} (se {se_iia:.1e}), |a| brut = {np.abs(a_iia).mean():.9f}")
log("A : beta (ii-b) seules corrections D_n")
cent_d = np.linspace(np.log(1e3) + 5 * sw, np.log(1e8) - 5 * sw, 6)
NS_DN = [raw_dn_transform(c) for c in cent_d]
b_iib, se_iib, a_iib, h_iib = multiwindow_slope(cent_d, None, raw_basis, 0.0, Ns=NS_DN)
BV_iib, SE_iib = b_iib, se_iib
b_iib, se_iib, a_iib = b_iib[0], se_iib[0], a_iib[0]
log(f"beta(ii-b) = {b_iib:.12f} (se {se_iib:.1e})")
save_csv("A_beta_multiwindow.csv", ["estimateur", "centre_u", "abs_a1", "arg_a1"],
         [("i-b", c, abs(a), np.angle(a)) for c, a in zip(cent_n, a_ib)]
         + [("ii-a", c, abs(a), np.angle(a)) for c, a in zip(cent_n, a_iia)]
         + [("ii-b", c, abs(a), np.angle(a)) for c, a in zip(cent_d, a_iib)])
save_csv("A_beta_iterations.csv", ["estimateur", "beta0_1", "pente_1", "erreur_type_1", "beta0_2", "pente_2",
                                   "beta0_3", "pente_3"],
         [("i-b",) + h for h in h_ib] + [("ii-a",) + h for h in h_iia] + [("ii-b",) + h for h in h_iib])
check("A4", abs(b_ib - (0.5 + d1)) < 1e-4, f"beta(i-a)={0.5 + d1:.10f}, beta(i-b)={b_ib:.10f}")
check("A5", se_iia < 1e-2 and abs(b_iia - (0.5 + d1)) < 1e-2,
      f"beta(ii-a) brut = {b_iia:.10f} (erreur type {se_iia:.1e})")
check("A6", abs(b_iib - (0.5 + d1)) < 5e-2, f"beta(ii-b) D_n seules = {b_iib:.8f} (erreur type {se_iib:.1e})")
SUMMARY["A"].update({"beta1_ib": b_ib, "se_ib": se_ib, "beta1_iia_raw": b_iia, "se_iia": se_iia,
                     "raw_coef_abs_iia": float(np.abs(a_iia).mean()), "raw_coef_arg_iia": float(np.angle(a_iia).mean()),
                     "beta1_iib_Dn": b_iib, "se_iib": se_iib, "centers_normalized_raw": cent_n.tolist(),
                     "centers_Dn": cent_d.tolist(), "window_s_multi": sw})

# extension : trois premieres arrivees et arrivee suivante (j = 1..4), meme producteur
J4 = min(4, len(MODES))
comps_ref = fref["comps"]
modes_rows = []
for j in range(J4):
    Tj, dj, mj, pj = comps_ref[j]
    Tv = [first_mode({"comps": f["comps"][j:]})[0] for f, _, _ in variants.values() if len(f["comps"]) > j]
    bv = [0.5 + f["comps"][j][1] for f, _, _ in variants.values() if len(f["comps"]) > j]
    modes_rows.append({"j": j + 1, "T": Tj, "u_T": float(np.max(np.abs(np.array(Tv) - Tj))),
                       "d_ia": dj, "u_d_ia": float(np.max(np.abs(np.array(bv) - 0.5 - dj))), "m": mj, "psi": pj,
                       "loc_res": fref["loc_res"][j], "beta_ib": float(BV_ib[j]), "se_ib": float(SE_ib[j]),
                       "beta_iia": float(BV_iia[j]), "se_iia": float(SE_iia[j]),
                       "raw_coef_abs": float(np.abs(AA_iia[j]).mean()), "beta_iib": float(BV_iib[j]),
                       "se_iib": float(SE_iib[j])})
check("X1", all(r["loc_res"] < 1e-3 for r in modes_rows[:3]),
      "trois premieres composantes : " + ", ".join(f"T{r['j']}={r['T']:.9f} (res {r['loc_res']:.1e})" for r in modes_rows[:3]))
check("X2", all(abs(r["beta_iia"] - 0.5 - r["d_ia"]) < 1e-2 for r in modes_rows[:3]),
      "normalise (i-a) contre brut (ii-a) : " + ", ".join(f"j={r['j']}: {0.5 + r['d_ia']:.9f} / {r['beta_iia']:.6f}" for r in modes_rows[:3]))
dd_ia = [r["d_ia"] for r in modes_rows]
dd_iia = [r["beta_iia"] - 0.5 for r in modes_rows]
check("X4", modes_rows[0]["T"] < modes_rows[1]["T"] < modes_rows[2]["T"]
      and all(abs(dd_ia[j + 1] - dd_ia[j]) < 1e-3 and abs(dd_iia[j + 1] - dd_iia[j]) < 1e-3 for j in range(2)),
      f"regime initial mesure : d(i-a) = {[f'{v:.1e}' for v in dd_ia[:3]]}, d(ii-a) = {[f'{v:.1e}' for v in dd_iia[:3]]}")
if J4 >= 4:
    check("X5", abs(dd_ia[3]) < 1e-3 and abs(dd_iia[3]) < 1e-3,
          f"arrivee suivante (4e composante) : T4={modes_rows[3]['T']:.9f}, d(i-a)={dd_ia[3]:.1e}, d(ii-a)={dd_iia[3]:.1e}")
SUMMARY["modes_1_4"] = modes_rows

# ---------------------------------------------------------------------------
# D : phase brute theta = arg rho sur R(u), contacts, inversion (X = 1e6 et 1e7)
# ---------------------------------------------------------------------------
log("D : phase brute")
tD = np.array([c[0] for c in fref["comps"] if c[0] < 60])
dD = np.array([c[1] for c in fref["comps"] if c[0] < 60])
D_out = {}
for XD, ngrid in [(1e6, 1_300_001), (1e7, 1_600_001)]:
    m = N_ALL <= XD
    uD, lpD = np.log(N_ALL[m]), LP_ALL[m]
    WD = GaussWindow.on_interval(0.5, np.log(XD), 5.0)
    evalT = np.concatenate([tD, tD - 0.3 / WD.s, tD + 0.3 / WD.s])
    vg = np.linspace(WD.a, WD.b, ngrid)
    kern_base = np.exp(-vg / 2) * WD(vg)
    gx, gw = gl_nodes(np.linspace(WD.a, WD.b, 3001)[:-1], np.linspace(WD.a, WD.b, 3001)[1:], 16)
    gx, gw = gx.ravel(), gw.ravel()
    smooth_w = (-np.exp(gx / 2) + 0.5 * np.log(-np.expm1(-2 * gx)) * np.exp(-gx / 2)) * WD(gx) * gw
    smooth_part = direct_transform(gx, smooth_w, evalT)
    RT = np.zeros(len(evalT), dtype=complex)
    for i, t in enumerate(evalT):
        k = kern_base * np.exp(-1j * t * vg)
        I = cumulative_simpson(k.real, x=vg, initial=0) + 1j * cumulative_simpson(k.imag, x=vg, initial=0)
        K = I[-1] - I
        Kat = np.interp(uD, vg, K.real) + 1j * np.interp(uD, vg, K.imag)
        RT[i] = np.sum(lpD * Kat) + smooth_part[i]
    RTn = RT / WD.norm()
    Bm = np.stack([WD.Gt(d + 1j * (t - evalT)) / WD.norm() for t, d in zip(tD, dD)], axis=1)
    aR, *_ = np.linalg.lstsq(Bm, RTn, rcond=None)
    theta = float(-np.angle(-aR[0]))
    thetas4 = [float(-np.angle(-aR[j])) for j in range(min(4, len(tD)))]
    D_out[XD] = {"theta1": theta, "abs_rho1": float(1 / abs(aR[0])), "beta_iii": float(tD[0] / np.tan(theta)),
                 "fit_rel_resid": float(np.max(np.abs(Bm @ aR - RTn)) / np.max(np.abs(RTn))),
                 "theta_1_4": thetas4, "abs_rho_1_4": [float(1 / abs(aR[j])) for j in range(len(thetas4))],
                 "beta_iii_1_4": [float(tD[j] / np.tan(thetas4[j])) for j in range(len(thetas4))]}
    log(f"D X={XD:.0e} : theta1={theta:.12f}, |rho|={1 / abs(aR[0]):.9f}, beta(iii)={tD[0] / np.tan(theta):.9f}")
th = D_out[1e7]["theta1"]
C_rows, inv_err, invb_err, touch = [], [], [], []
rho_hat = D_out[1e7]["abs_rho1"] * np.exp(1j * th)
for kk in range(0, 6):
    Ck = np.exp((th + kk * np.pi) / T1)
    Ck1 = np.exp((th + (kk + 1) * np.pi) / T1)
    T_inv = np.pi / np.log(Ck1 / Ck)
    b_inv = T_inv / np.tan(T_inv * np.log(Ck))
    val = np.real(Ck ** (1j * T1) / rho_hat)
    inv_err.append(abs(T_inv - T1))
    invb_err.append(abs(b_inv - T1 / np.tan(th)))
    touch.append(abs(abs(val) - 1 / abs(rho_hat)) * abs(rho_hat))
    C_rows.append((kk, Ck, np.log(Ck), T_inv, b_inv, (-1) ** kk, val * abs(rho_hat)))
save_csv("D_contacts.csv", ["k", "C_k", "log_C_k", "T_inversion", "beta_inversion", "signe_attendu",
                            "Re(C^{iT}/rho)*|rho|"], C_rows)
save_csv("D_phase.csv", ["X", "theta1", "abs_rho1", "beta_iii", "fit_rel_resid"],
         [(X, v["theta1"], v["abs_rho1"], v["beta_iii"], v["fit_rel_resid"]) for X, v in D_out.items()])
check("D1", max(inv_err) < 1e-9, f"T = pi/log(C_(k+1)/C_k) restitue T1 (identite) : {max(inv_err):.1e}")
check("D2", max(invb_err) < 1e-9, f"beta par les contacts = T cot theta (identite) : {max(invb_err):.1e}")
check("D3", all(abs(v["beta_iii"] - (0.5 + d1)) < 1e-3 for v in D_out.values()),
      "beta(iii) par la phase brute : " + ", ".join(f"X={X:.0e}: {v['beta_iii']:.8f}" for X, v in D_out.items()))
check("X3", all(abs(r["d_ia"]) < 1e-3 and abs(r["beta_iia"] - .5) < 1e-3 for r in modes_rows[:3])
      and all(abs(b - .5) < 1e-3 for v in D_out.values() for b in v["beta_iii_1_4"][:3]),
      "|d_j| j=1..3 : (i-a) " + ", ".join(f"{abs(r['d_ia']):.1e}" for r in modes_rows[:3]) + " ; (ii-a) "
      + ", ".join(f"{abs(r['beta_iia'] - .5):.1e}" for r in modes_rows[:3]) + " ; (iii, X=1e7) "
      + ", ".join(f"{abs(b - .5):.1e}" for b in D_out[1e7]["beta_iii_1_4"][:3]))
SUMMARY["D"] = {str(k): v for k, v in D_out.items()}
SUMMARY["D"]["contacts_X1e7"] = [list(map(float, r)) for r in C_rows]
SUMMARY["D"]["touch_err_max"] = float(max(touch))
check("A7", all(abs(b - 0.5) < 1e-3 for b in [0.5 + d1, b_ib, b_iia, D_out[1e7]["beta_iii"]]),
      f"|beta1 - 1/2| : i-a {abs(d1):.1e}, i-b {abs(b_ib - .5):.1e}, ii-a {abs(b_iia - .5):.1e}, "
      f"iii {abs(D_out[1e7]['beta_iii'] - .5):.1e} (mesure finie)")

# ---------------------------------------------------------------------------
# B : convergence en X, cinq sources
# ---------------------------------------------------------------------------
log("B : convergence")
XS = [100, 300, 1000, 3000, 10000, 30000, 100000, 300000, 1000000, 3000000, 10000000, 30000000, 100000000]
B_rows = []
Bres = {}
for src in ["1", "2", "3", "4a", "4b", "5"]:
    Bres[src] = {}
    for X in XS:
        W = GaussWindow.on_interval(0.5, np.log(X), 5.0)
        N = transform_source(src, X, W, TAUS)
        absN = np.abs(N)
        sig = 1.0 / W.s
        if src in ("4a", "4b"):
            # aucune hypothese de forme : maxima locaux de |N|, bruit = RMS |N| sur [5, 60]
            pk = find_peaks(TAUS, N, 0.0)
            pk = pk[(pk > 8) & (pk < 60)]
            rms = float(np.sqrt(np.mean(absN[TAUS <= 60] ** 2)))
            hts = np.array([absN[np.argmin(np.abs(TAUS - p))] for p in pk])
            Bres[src][X] = {"peaks": pk.tolist(), "heights": hts.tolist(), "rms": rms, "sig": sig}
            first = pk[0] if len(pk) else np.nan
            B_rows.append((src, X, len(pk), first, np.nan, np.nan, sig, hts[0] if len(pk) else np.nan, rms,
                           np.nan, np.nan, np.nan))
            continue
        f = fit_modes(W, TAUS, N)
        comps = f["comps"]
        pk = f["peaks"]
        pk = pk[pk > 8]
        a_ok = len(comps) >= 2
        b_ok, c_ok, h1, dip = False, False, np.nan, np.nan
        if a_ok and len(pk) >= 2:
            p1 = pk[np.argmin(np.abs(pk - comps[0][0]))]
            p2 = pk[np.argmin(np.abs(pk - comps[1][0]))]
            if p1 < p2 and abs(p1 - comps[0][0]) < sig / 2 and abs(p2 - comps[1][0]) < sig / 2:
                seg = (TAUS >= p1) & (TAUS <= p2)
                h1 = absN[np.argmin(np.abs(TAUS - p1))]
                h2 = absN[np.argmin(np.abs(TAUS - p2))]
                dip = float(np.min(absN[seg]))
                b_ok = dip < 0.9 * min(h1, h2)
        if a_ok:
            h1 = absN[np.argmin(np.abs(TAUS - comps[0][0]))]
            c_ok = h1 > 3 * f["rms_resid"]
        Bres[src][X] = {"T1": comps[0][0] if comps else np.nan, "beta1": 0.5 + comps[0][1] if comps else np.nan,
                        "m1": comps[0][2] if comps else np.nan, "T2": comps[1][0] if len(comps) > 1 else np.nan,
                        "a": a_ok, "b": b_ok, "c": c_ok, "sig": sig, "h1": float(h1), "rms": f["rms_resid"],
                        "dip": dip, "n": len(comps)}
        B_rows.append((src, X, len(comps), Bres[src][X]["T1"], Bres[src][X]["beta1"], Bres[src][X]["m1"], sig,
                       float(h1), f["rms_resid"], Bres[src][X]["T2"], int(b_ok), int(c_ok)))
    log(f"B source {src} faite")
save_csv("B_convergence.csv", ["source", "X", "n_composantes", "T1_hat", "beta1_hat", "m1_hat", "sigma_tau",
                               "hauteur_pic1", "rms_residu", "T2_hat", "separe_b", "au_dessus_bruit_c"], B_rows)


def horizon(src):
    r = Bres[src]
    Tref, bref = r[1e8]["T1"] if 1e8 in r else r[XS[-1]]["T1"], r[XS[-1]]["beta1"]
    ok = {X: (r[X]["a"] and r[X]["b"] and r[X]["c"] and abs(r[X]["T1"] - Tref) < 0.05
              and abs(r[X]["beta1"] - bref) < 0.05) for X in XS}
    for i, X in enumerate(XS):
        if all(ok[Y] for Y in XS[i:]):
            return X, ok
    return None, ok


HZ = {}
for src in ["1", "2", "3", "5"]:
    HZ[src], okmap = horizon(src)
    log(f"horizon source {src} : {HZ[src]}")
T5 = Bres["5"][XS[-1]]["T1"]
check("B1", HZ["5"] is not None and HZ["5"] <= 1e3, f"source 5 (signal complet) : horizon {HZ['5']}")
bias1 = Bres["1"][XS[-1]]["T1"] - T5
check("B2", HZ["1"] is not None and HZ["1"] <= 1e4 and abs(bias1) < 1e-2,
      f"source 1 (premiers seuls) : horizon {HZ['1']}, biais T a 1e8 = {bias1:.2e}, "
      f"beta = {Bres['1'][XS[-1]]['beta1']:.6f}")
bias3 = Bres["3"][XS[-1]]["T1"] - T5
check("B3", HZ["3"] is not None and HZ["3"] <= 1e5 and abs(bias3) < 1e-2,
      f"source 3 (D_n) : horizon {HZ['3']}, ecart T a 1e8 = {bias3:.2e}, beta = {Bres['3'][XS[-1]]['beta1']:.6f}")
hits4 = []
for src in ["4a", "4b"]:
    for X in XS:
        if X < 1e4:
            continue
        r = Bres[src][X]
        for p, h in zip(r["peaks"], r["heights"]):
            if abs(p - T5) < 0.5 and h > 3 * r["rms"]:
                hits4.append((src, X, p, h / r["rms"]))
ratio4 = {src: [float(Bres[src][X]["heights"][int(np.argmin(np.abs(np.array(Bres[src][X]["peaks"]) - T5)))]
                      / Bres[src][X]["rms"]) if Bres[src][X]["peaks"] else 0.0 for X in XS] for src in ["4a", "4b"]}
check("B4", not hits4, f"sources 4a/4b (grammaire, rangs) : aucune composante significative pres de T(5) "
      f"(detections : {hits4[:4]}) ; hauteur/RMS au maximum le plus proche a 1e8 : "
      f"4a {ratio4['4a'][-1]:.2f}, 4b {ratio4['4b'][-1]:.2f}")
bias2 = Bres["2"][XS[-1]]["T1"] - T5
check("B5", abs(bias2) < 1e-3, f"source 2 (sans fond) : ecart T a 1e8 = {bias2:.2e}, "
      f"beta = {Bres['2'][XS[-1]]['beta1']:.6f}")
SUMMARY["B"] = {"horizons": {k: v for k, v in HZ.items()},
                "T1_1e8": {s: Bres[s][XS[-1]]["T1"] for s in ["1", "2", "3", "5"]},
                "beta1_1e8": {s: Bres[s][XS[-1]]["beta1"] for s in ["1", "2", "3", "5"]},
                "ratio_height_rms_near_T5_grammar": ratio4, "XS": XS,
                "table": {s: {str(X): {k: (float(v) if isinstance(v, (float, np.floating, int, bool)) else v)
                                       for k, v in Bres[s][X].items()} for X in XS} for s in Bres}}

# figure B
fig, ax = plt.subplots(1, 3, figsize=(16, 4.8))
cols = {"1": "#c0392b", "2": "#8e44ad", "3": "#16a085", "5": "#1f4e79"}
names = {"1": "(1) premiers seuls", "2": "(2) premiers+puissances, sans fond", "3": "(3) corrections D_n",
         "5": "(5) signal complet"}
for s in ["1", "2", "3", "5"]:
    xs = np.array(XS, dtype=float)
    dT = np.array([abs(Bres[s][X]["T1"] - T5) for X in XS])
    db = np.array([abs(Bres[s][X]["beta1"] - 0.5) for X in XS])
    ax[0].loglog(xs, dT + 1e-14, "o-", color=cols[s], label=names[s], ms=4)
    ax[1].loglog(xs, db + 1e-14, "o-", color=cols[s], label=names[s], ms=4)
for s, mk in [("4a", "s"), ("4b", "^")]:
    ax[2].semilogx(XS, ratio4[s], mk + "-", label=f"({s}) " + ("rangs seuls" if s == "4a" else "classes mod 6"))
ax[2].axhline(3, color="k", ls=":", lw=1, label="seuil 3 x RMS")
for H in HZ.values():
    if H:
        ax[0].axvline(H, color="0.8", lw=0.6)
ax[0].set_xlabel("X"); ax[0].set_ylabel("|T1(X) - T1(5, 1e8)|"); ax[0].set_title("frequence du premier mode")
ax[1].set_xlabel("X"); ax[1].set_ylabel("|beta1(X) - 1/2| (pente de phase)"); ax[1].set_title("exposant du premier mode")
ax[2].set_xlabel("X"); ax[2].set_ylabel("hauteur / RMS au maximum le plus proche de T1(5)")
ax[2].set_title("grammaire et rangs seuls")
for a in ax:
    a.legend(fontsize=7)
fig.suptitle("E335-B : convergence du premier mode reconstruit depuis les premiers (aucune hauteur publiee)")
fig.tight_layout()
fig.savefig(os.path.join(FIG, "fig_B_convergence.png"), dpi=130)
plt.close(fig)

# ---------------------------------------------------------------------------
# C : fenetres I1..I5, parametres reconstruits
# ---------------------------------------------------------------------------
log("C : fenetres I1..I5")
INT = [(2, 3), (3, 5), (5, 7), (7, 11), (11, 13)]
nC, lpC = N_ALL[N_ALL <= 100], LP_ALL[N_ALL <= 100]
wC = lpC / np.log(nC)
rho1 = (0.5 + d1) + 1j * T1
C_rows, c1e, c2e = [], [], []
for i, (a, b) in enumerate(INT):
    J = J0_at(np.array([b]), nC, wC)[0] - J0_at(np.array([a]), nC, wC)[0]
    dFq = F_increment(np.array([float(a)]), np.array([float(b)]), 16)[0]
    dFv = F_value(np.array([float(b)]))[0] - F_value(np.array([float(a)]))[0]
    c1e.append(abs(dFq - dFv))
    D = J - dFq
    d1n = b_mode(rho1, b) - b_mode(rho1, a)
    d1q = d_mode_quad(rho1, a, b)
    c2e.append(abs(d1n - d1q))
    internes = [int(n) for n in nC if a < n < b]
    C_rows.append((f"I{i + 1}", a, b, b - a, ";".join(map(str, internes)) or "-", J, dFq, D, d1n, D - d1n,
                   d1n / D))
save_csv("C_windows_reconstructed.csv", ["fenetre", "p_n", "p_n+1", "ecart", "evenements_internes", "Delta_J0",
                                         "Delta_F", "D_n", "d_1n_reconstruit", "R_n1", "d_1n_sur_D_n"], C_rows)
check("C1", max(c1e) < 1e-10, f"Delta F par quadrature et par difference de F : {max(c1e):.1e}")
check("C2", max(c2e) < 1e-9, f"d_1n par Ei(rho log x) et par integrale directe : {max(c2e):.1e}")
TR = [("1->2", 0, 1), ("2->2", 1, 2), ("2->4", 2, 3), ("4->2", 3, 4)]
T_rows = []
for lab, i, j in TR:
    Di, Dj = C_rows[i][7], C_rows[j][7]
    di, dj = C_rows[i][8], C_rows[j][8]
    Ri, Rj = C_rows[i][9], C_rows[j][9]
    T_rows.append((lab, f"I{i + 1}->I{j + 1}", Dj - Di, dj - di, Rj - Ri, int(np.sign(Dj - Di)),
                   int(np.sign(dj - di)), int(np.sign(Rj - Ri)), (dj - di) / (Dj - Di)))
save_csv("C_transitions_reconstructed.csv", ["transition", "fenetres", "Delta_D", "Delta_d1", "Delta_R",
                                             "signe_D", "signe_d1", "signe_R", "part_d1"], T_rows)
SUMMARY["C"] = {"rho1_reconstructed": [rho1.real, rho1.imag], "rows": [list(r) for r in C_rows],
                "transitions": [list(r) for r in T_rows]}

# figure D (contacts)
fig, ax = plt.subplots(1, 2, figsize=(13, 4.6))
x = np.exp(np.linspace(0.0, np.log(np.exp((th + 6 * np.pi) / T1)), 4000))
mode = np.real(x ** (1j * T1) / rho_hat) * abs(rho_hat)
ax[0].plot(x, mode, lw=0.9, color="#1f4e79", label="Re(x^{iT}/rho)·|rho| (mode brut reconstruit, x^beta retire)")
ax[0].plot(x, np.cos(T1 * np.log(x)), lw=0.7, ls="--", color="0.5", label="cos(T log x) (zeros de densite decales)")
Cs = [r[1] for r in C_rows]
ax[0].plot(Cs, [(-1) ** k for k in range(len(Cs))], "o", color="#c0392b", label="contacts C_k (enveloppe ±1)")
ax[0].set_xlabel("x"); ax[0].set_title("contacts depuis la phase brute mesuree (X=1e7)")
ax[0].legend(fontsize=7)
ax[1].bar(["T: pi/log(C1/C0) - T1", "beta: contacts - T cot theta", "contact - enveloppe"],
          [max(inv_err) + 1e-18, max(invb_err) + 1e-18, max(touch) + 1e-18], color="#7f8c8d")
ax[1].set_yscale("log"); ax[1].set_title("identites (restitution, aucune information nouvelle)")
fig.tight_layout()
fig.savefig(os.path.join(FIG, "fig_D_contacts.png"), dpi=130)
plt.close(fig)

np.savez(os.path.join(RES, "recovered_anchor.npz"), modes_T=np.array([r["T"] for r in modes_rows]),
         modes_beta=np.array([0.5 + r["d_ia"] for r in modes_rows]), T1=T1, d1=d1, m1=m1, psi1=psi1, uT=uT,
         beta_ib=b_ib, beta_iia=b_iia, beta_iib=b_iib, theta1=th, abs_rho1=D_out[1e7]["abs_rho1"],
         comps_ref=np.array(fref["comps"]), window_ref=np.array([Wref.c, Wref.s, Wref.k]),
         taus=TAUS, N_ref=Nref)
SUMMARY["duration_s"] = time.time() - T0
with open(os.path.join(RES, "reconstruction_summary.json"), "w") as f:
    json.dump(SUMMARY, f, indent=1, default=float)
with open(os.path.join(RES, "checks_reconstruction.json"), "w") as f:
    json.dump(CHECKS, f, indent=1)
log("reconstruction terminee")
