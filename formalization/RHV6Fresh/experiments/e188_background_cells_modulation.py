# -*- coding: utf-8 -*-
"""E188 : fond li, cellules de Tour brute [C_k, C_{k+1}], modulation du canal de comptage b_rho = -2 Re Ei(rho log x).
Observations sur un nombre fini de zéros et un x fini. Aucun fichier Lean. Voir e188_background_cells_modulation_output.md."""
import time, os, sys
import numpy as np, mpmath as mp
from scipy.special import exp1, expi
from scipy.integrate import quad
T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, "data")
ZS = np.loadtxt(os.path.join(DATA, "odlyzko_zeros1_first300.txt"))[:300]
mp.mp.dps = 30
CONTROLS = []
def check(name, ok, detail=""):
    CONTROLS.append((name, bool(ok), detail)); print(("PASS " if ok else "FAIL ") + name + " | " + detail, flush=True)
def csv(name, header, rows):
    with open(os.path.join(DATA, name), "w") as f:
        f.write(",".join(header) + "\n")
        for r in rows: f.write(",".join(str(v) for v in r) + "\n")
def reEi(beta, T, u):   # Re Ei(rho u), Im(rho u) > 0 : branche principale
    z = (beta + 1j * np.asarray(T)) * np.asarray(u, dtype=float)
    return -exp1(-z).real
def b_fun(beta, T, x): return -2.0 * reEi(beta, T, np.log(x))
GLX, GLW = np.polynomial.legendre.leggauss(24)
def gl(f, a, b):   # f vectorisée sur u (n_cells, n_nodes)
    m = 0.5 * (a + b)[:, None]; h = 0.5 * (b - a)[:, None]
    return (f(m + h * GLX[None, :]) * GLW[None, :] * h).sum(axis=1)
def contacts(beta, T, X):
    phi = np.arctan2(T, beta); kmax = int(np.floor((np.log(X) * T - phi) / np.pi)); k = np.arange(0, kmax + 1)
    return (phi + k * np.pi) / T      # log C_k, k = 0..kmax (C_kmax <= X)
def cells(beta, T, X):
    lc = contacts(beta, T, X)
    a, b = lc[:-1], lc[1:]
    dli = gl(lambda u: np.exp(u) / u, a, b)
    db = gl(lambda u: -2 * np.exp(beta * u) * np.cos(T * u) / u, a, b)
    return a, b, dli, db
def slope(x, y):
    return np.polyfit(x, y, 1)[0]

# ------------------------------------------------------------------ TÂCHE 1
print("== Tâche 1", flush=True)
# branche scipy vs mpmath
zz = [(0.5, 14.134725142, 3.7), (0.5, 400.0, 11.0), (0.75, 50.0, 6.0), (0.25, 99.3, 13.0)]
dm = max(abs(float(-2 * mp.re(mp.ei(mp.mpc(b, t) * u))) - b_fun(b, t, np.exp(u))) / abs(float(-2 * mp.re(mp.ei(mp.mpc(b, t) * u)))) for b, t, u in zz)
check("scipy -Re E1(-z) = Re Ei(z) (branche principale) vs mpmath", dm < 1e-12, f"err rel max {dm:.1e}")
mp.mp.dps = 40
def bm(beta, T, x): return -2 * mp.re(mp.ei(mp.mpc(beta, T) * mp.log(x)))
def cm(beta, T, x): return -2 * mp.re(mp.power(x, mp.mpc(beta, T)) / mp.mpc(beta, T))
XS = [mp.mpf(v) for v in ("7.3", "50.1", "1234.5", "98765.4", "3e6")]
e_a = e_b = e_c = 0.0; rows1 = []
for T in ZS[:15]:
    T = mp.mpf(T); beta = mp.mpf(1) / 2
    for x in XS:
        h = x * mp.mpf(10) ** -12
        db = (bm(beta, T, x + h) - bm(beta, T, x - h)) / (2 * h)
        dl = (mp.li(x + h) - mp.li(x - h)) / (2 * h)
        dc = (cm(beta, T, x + h) - cm(beta, T, x - h)) / (2 * h)
        u = mp.log(x); amp = 2 * x ** (beta - 1)
        an_b = amp * mp.cos(T * u) / u * (-1); an_r = -amp * mp.cos(T * u)
        sc = max(abs(an_b), mp.mpf("1e-3") * amp / u)
        ea = abs(db - an_b) / sc; eb = abs(db / dl - an_r) / max(abs(an_r), mp.mpf("1e-3") * amp); ec = abs(dc - an_r) / max(abs(an_r), mp.mpf("1e-3") * amp)
        e_a = max(e_a, float(ea)); e_b = max(e_b, float(eb)); e_c = max(e_c, float(ec))
        rows1.append((float(T), float(x), float(db), float(an_b), float(db / dl), float(an_r), float(dc)))
check("1a b'_rho = -2 x^{beta-1} cos(T log x)/log x (dérivée numérique, 15 zéros x 5 x)", e_a < 1e-6, f"err rel max {e_a:.1e} (échelle max(|valeur|, 1e-3 amp))")
check("1b b'_rho / li' = -2 x^{beta-1} cos(T log x)", e_b < 1e-6, f"err rel max {e_b:.1e}")
check("1c b'/li' = dérivée de c(x) = -2 Re(x^rho/rho) (canal brut psi)", e_c < 1e-6, f"err rel max {e_c:.1e}")
csv("e188_formula_checks.csv", ["T", "x", "bprime_num", "bprime_formula", "ratio_num", "ratio_formula", "cprime_num"], rows1)
# 1d
e_root = e_gap = e_gapON = e_sign = e_real = 0.0; nsign_ok = 0; ntot = 0
for T in ZS[:15]:
    for beta in (mp.mpf(1) / 2, mp.mpf("0.75"), mp.mpf("0.3")):
        T_ = mp.mpf(T); phi = mp.atan2(T_, beta)
        for k in range(0, 21):
            Ck = mp.e ** ((phi + k * mp.pi) / T_); Dk = mp.e ** ((mp.pi / 2 + k * mp.pi) / T_)
            gap = mp.log(Dk / Ck); pred = mp.atan(beta / T_) / T_
            e_gap = max(e_gap, float(abs(gap - pred)))
            if beta == mp.mpf(1) / 2: e_gapON = max(e_gapON, float(abs(gap - mp.atan(1 / (2 * T_)) / T_)))
            # Im(x^rho/rho) = 0 en C_k
            w = mp.power(Ck, mp.mpc(beta, T_)) / mp.mpc(beta, T_)
            e_real = max(e_real, float(abs(mp.im(w)) / abs(w)))
            # extremum de b : dérivée numérique s'annule en D_k et change de signe
            hh = Dk * mp.mpf(10) ** -12
            d0 = (bm(beta, T_, Dk + hh) - bm(beta, T_, Dk - hh)) / (2 * hh)
            amp = 2 * Dk ** (beta - 1) / mp.log(Dk)
            e_root = max(e_root, float(abs(d0) / amp))
            dl_ = lambda y: (bm(beta, T_, y * (1 + mp.mpf(10) ** -12)) - bm(beta, T_, y * (1 - mp.mpf(10) ** -12))) / (2 * y * mp.mpf(10) ** -12)
            s1 = dl_(Dk * (1 - mp.mpf("1e-3") / T_)); s2 = dl_(Dk * (1 + mp.mpf("1e-3") / T_)); ntot += 1
            if s1 * s2 < 0: nsign_ok += 1
check("1d D_k annule b' (|b'_num|/amp)", e_root < 1e-8, f"max {e_root:.1e} (k=0..20, 15 zéros, beta=1/2, 0.75, 0.3)")
check("1d b' change de signe en D_k", nsign_ok == ntot, f"{nsign_ok}/{ntot}")
check("1d log(D_k/C_k) = arctan(beta/T)/T", e_gap < 1e-12, f"err abs max {e_gap:.1e}")
check("1d ON : log(D_k/C_k) = arctan(1/(2T))/T", e_gapON < 1e-12, f"err abs max {e_gapON:.1e}")
check("1e C_k : x^rho/rho réel (|Im|/|.|)", e_real < 1e-12, f"max {e_real:.1e}")
mp.mp.dps = 30

# ------------------------------------------------------------------ TÂCHE 2
print("== Tâche 2", flush=True)
def cell_stats(Tlist, beta_of, X, detail_rows=None, label=""):
    out = []
    for n, T in enumerate(Tlist):
        beta = beta_of(n)
        a, b, dli, db = cells(beta, T, X)
        C = np.exp(a)
        bnd = np.abs(db) / (2 * C ** (beta - 1) * dli)
        r_bg = db / dli; r_on = db / (dli * C ** -0.5)
        m = C >= 10
        s_bg = slope(a[m], np.log(np.abs(r_bg[m]))); s_on = slope(a[m], np.log(np.abs(r_on[m])))
        out.append(dict(n=n + 1, T=T, beta=beta, ncell=len(a), bnd_max=bnd.max(), med_bg=np.median(np.abs(r_bg)), med_on=np.median(np.abs(r_on)),
                        s_bg=s_bg, s_on=s_on, a=a, dli=dli, db=db, C=C))
        if detail_rows is not None:
            for k in range(len(a)): detail_rows.append((label, n + 1, T, beta, k, C[k], dli[k], db[k], r_bg[k], r_on[k], bnd[k]))
    return out
X6 = 1e6
detail = []
res = {}
for N in (15, 100, 300):
    res[N] = cell_stats(ZS[:N], lambda n: 0.5, X6, detail if N == 15 else None, "zeta")
res8 = cell_stats(ZS[:15], lambda n: 0.5, 1e8, detail, "zeta_X1e8")
csv("e188_cells_detail_first15.csv", ["serie", "n", "T", "beta", "k", "C_k", "dli", "db", "db_over_dli", "db_over_dli_Ck_m12", "bound_ratio"], detail)
def agg(r):
    return dict(cells=sum(x["ncell"] for x in r), bnd=max(x["bnd_max"] for x in r), med_bg=np.median([x["med_bg"] for x in r]), med_on=np.median([x["med_on"] for x in r]),
                s_bg=np.median([x["s_bg"] for x in r]), s_bg_rng=(min(x["s_bg"] for x in r), max(x["s_bg"] for x in r)),
                s_on=np.median([x["s_on"] for x in r]), s_on_rng=(min(x["s_on"] for x in r), max(x["s_on"] for x in r)))
AG = {N: agg(res[N]) for N in res}; AG8 = agg(res8)
for N in AG: print(N, AG[N], flush=True)
print("1e8", AG8)
csv("e188_cells_summary_zeta.csv", ["N_set", "n", "T", "ncells", "bound_ratio_max", "med_abs_bg", "med_abs_on", "slope_bg", "slope_on"],
    [(N, x["n"], x["T"], x["ncell"], x["bnd_max"], x["med_bg"], x["med_on"], x["s_bg"], x["s_on"]) for N in (300,) for x in res[N]])
allb = max(AG[N]["bnd"] for N in AG); allb8 = AG8["bnd"]
check("2 borne compilée |Δb_k| <= 2 C_k^{beta-1} Δli_k (X=1e6, 300 zéros)", allb <= 1 + 1e-12, f"max rapport = {allb:.6f}")
check("2 borne compilée (X=1e8, 15 zéros)", allb8 <= 1 + 1e-12, f"max rapport = {allb8:.6f}")
# Δb quadrature vs Ei ; Δli quadrature vs expi
e_ei = e_li = 0.0
for x in res[300]:
    lc = np.log(x["C"]); lc_all = contacts(0.5, x["T"], X6)
    bc = b_fun(0.5, x["T"], np.exp(lc_all)); dEi = np.diff(bc)
    e_ei = max(e_ei, np.max(np.abs(dEi - x["db"]) / np.abs(x["db"])))
    lic = expi(lc_all); e_li = max(e_li, np.max(np.abs(np.diff(lic) - x["dli"]) / x["dli"]))
check("2 Δb (quadrature) = b(C_{k+1}) - b(C_k) via Ei (scipy), 300 zéros, X=1e6", e_ei < 1e-8, f"err rel max {e_ei:.1e}")
check("2 Δli (quadrature) = li(C_{k+1}) - li(C_k)", e_li < 1e-10, f"err rel max {e_li:.1e}")
# Ei mpmath sur 15 zéros
e_mp = 0.0
for x in res[15]:
    lc_all = contacts(0.5, x["T"], X6)
    T_ = mp.mpf(x["T"]); vals = [-2 * mp.re(mp.ei(mp.mpc(0.5, T_) * mp.mpf(float(l)))) for l in lc_all]
    d = np.array([float(vals[i + 1] - vals[i]) for i in range(len(vals) - 1)])
    e_mp = max(e_mp, np.max(np.abs(d - x["db"]) / np.abs(x["db"])))
check("2 Δb (quadrature) = différence mpmath Ei (30 chiffres), 15 zéros, X=1e6", e_mp < 1e-8, f"err rel max {e_mp:.1e}")
check("2 pentes ON : fond -1/2, échelle ON 0 (médiane sur 300 zéros, tolérance 0,02)", abs(AG[300]["s_bg"] + 0.5) < 0.02 and abs(AG[300]["s_on"]) < 0.02,
      f"fond {AG[300]['s_bg']:.4f}, ON {AG[300]['s_on']:.4f}")

# ------------------------------------------------------------------ TÂCHE 6 (monde témoin, cellules)
print("== Tâche 6", flush=True)
WIT = {}
for d in (0.1, 0.25):
    for sgn in (+1, -1):
        beta = 0.5 + sgn * d
        for N in (15, 100, 300):
            r = cell_stats(ZS[:N], lambda n: beta, X6)
            WIT[(d, sgn, N)] = agg(r)
        print(d, sgn, WIT[(d, 1 if sgn > 0 else -1, 300)], flush=True)
rows6 = [(d, sgn, N, 0.5 + sgn * d, a["cells"], a["bnd"], a["med_bg"], a["med_on"], a["s_bg"], a["s_on"]) for (d, sgn, N), a in WIT.items()]
csv("e188_witness_slopes.csv", ["delta", "sign", "N", "beta", "cells", "bound_ratio_max", "med_abs_bg", "med_abs_on", "slope_bg", "slope_on"], rows6)
for d in (0.1, 0.25):
    a = WIT[(d, 1, 300)]; b = WIT[(d, -1, 300)]
    check(f"6 delta={d} : beta=1/2+d, pente fond = d-1/2 (ne sépare pas : < 0)", abs(a["s_bg"] - (d - 0.5)) < 0.02 and a["s_bg"] < 0, f"mesuré {a['s_bg']:.4f}, attendu {d-0.5:.4f}")
    check(f"6 delta={d} : beta=1/2+d, pente échelle ON = +d (sépare)", abs(a["s_on"] - d) < 0.02, f"mesuré {a['s_on']:.4f}, attendu {d:.4f}")
    check(f"6 delta={d} : beta=1/2-d, pente échelle ON = -d (membre bas : décroît)", abs(b["s_on"] + d) < 0.02, f"mesuré {b['s_on']:.4f}, attendu {-d:.4f}")
    check(f"6 delta={d} : borne compilée 2 C^{{beta-1}} Δli tenue (beta=1/2±d, 300 zéros)", max(a["bnd"], b["bnd"]) <= 1 + 1e-12, f"max {max(a['bnd'], b['bnd']):.6f}")

# ------------------------------------------------------------------ données premiers
print("== Premiers", flush=True)
PM = 10 ** 6
sv = np.ones(PM + 1, bool); sv[:2] = False
for i in range(2, int(PM ** 0.5) + 1):
    if sv[i]: sv[i * i::i] = False
P = np.nonzero(sv)[0].astype(np.int64)
pp_val = []; pp_w = []
for p in P:
    q = int(p); m = 1
    while q <= PM:
        pp_val.append(q); pp_w.append(1.0 / m); q *= int(p); m += 1
pp_val = np.array(pp_val, dtype=np.int64); pp_w = np.array(pp_w); o = np.argsort(pp_val, kind="stable"); pp_val = pp_val[o]; pp_w = pp_w[o]
cw = np.concatenate([[0.0], np.cumsum(pp_w)])
def J0(x):   # moyenne des limites gauche/droite
    x = np.asarray(x, dtype=float)
    right = cw[np.searchsorted(pp_val, x, side="right")]; left = cw[np.searchsorted(pp_val, x, side="left")]
    return 0.5 * (left + right)
g_int = lambda t: 1.0 / (t * (t * t - 1.0) * np.log(t))
I_inf = lambda x: quad(lambda s_: g_int(x*np.exp(s_))*x*np.exp(s_), 0, 60, limit=200, epsabs=1e-30, epsrel=1e-13)[0]   # t = x e^s (quad direct sur [x,inf) divergeait numériquement)
GL2X, GL2W = np.polynomial.legendre.leggauss(64)
def gap_int(a, b):
    m = 0.5 * (a + b)[:, None]; h = 0.5 * (b - a)[:, None]
    return (g_int(m + h * GL2X[None, :]) * GL2W[None, :] * h).sum(axis=1)
Pf = P.astype(float)
gaps_I = gap_int(Pf[:-1], Pf[1:])
Iat = I_inf(Pf[-1]) + np.concatenate([np.cumsum(gaps_I[::-1])[::-1], [0.0]])   # somme depuis la queue (petits termes d'abord)
check("∫_x^∞ dt/(t(t²-1)log t) : cumul des écarts depuis la queue = quad direct en p=2", abs(Iat[0] - I_inf(2.0)) < 1e-14, f"diff {abs(Iat[0]-I_inf(2.0)):.1e}")
RJ = J0(Pf) - expi(np.log(Pf)) + np.log(2) - Iat       # R_J aux premiers (convention milieu)
# sommes cumulées Σ_{n<=N} b_n aux premiers
t1 = time.time()
logP = np.log(Pf)
NSET = (1, 15, 100, 300)
S = {N: np.zeros(len(P)) for N in NSET}; run = np.zeros(len(P))
for n in range(300):
    run += b_fun(0.5, ZS[n], Pf)
    if (n + 1) in S: S[n + 1] = run.copy()
print(f"sommes b_n sur {len(P)} premiers x 300 zéros : {time.time()-t1:.1f} s", flush=True)
# ------------------------------------------------------------------ TÂCHE 3
dR = np.diff(RJ)
rows3 = []; RMS3 = {}
for lim in (1e5, 1e6):
    idx = np.nonzero(P[1:] <= lim)[0]
    RMS3[lim] = {"n": len(idx), "rms_dR": float(np.sqrt(np.mean(dR[idx] ** 2)))}
    for N in NSET:
        r = dR[idx] - np.diff(S[N])[idx]
        RMS3[lim][N] = float(np.sqrt(np.mean(r ** 2)))
        rows3.append((lim, N, len(idx), RMS3[lim]["rms_dR"], RMS3[lim][N], RMS3[lim][N] / RMS3[lim]["rms_dR"]))
# par décade
dec = []
for lo, hi in ((2, 1e2), (1e2, 1e3), (1e3, 1e4), (1e4, 1e5), (1e5, 1e6)):
    idx = np.nonzero((P[:-1] >= lo) & (P[1:] <= hi))[0]
    if len(idx) == 0: continue
    row = [lo, hi, len(idx), float(np.sqrt(np.mean(dR[idx] ** 2)))]
    for N in NSET: row.append(float(np.sqrt(np.mean((dR[idx] - np.diff(S[N])[idx]) ** 2))))
    dec.append(row)
csv("e188_prime_residuals.csv", ["x_max", "N", "n_events", "rms_dR", "rms_resid", "ratio"], rows3)
csv("e188_prime_residuals_decades.csv", ["lo", "hi", "n_events", "rms_dR", "resid_N1", "resid_N15", "resid_N100", "resid_N300"], dec)
for r in rows3: print(r)
# contrôle : ΔR_J = ΔJ - Δli + ∫g exactement
dJ = np.diff(J0(Pf)); dli = np.diff(expi(logP)); chk = dJ - dli + gap_int(Pf[:-1], Pf[1:]) - dR
check("3 ΔR_J = ΔJ - Δli + ∫g (décomposition en incréments)", np.max(np.abs(chk)) < 1e-9, f"max {np.max(np.abs(chk)):.1e}")
check("3 ΔJ = 1 + puissances de premiers intercalées (>= 1)", dJ.min() >= 1 - 1e-12, f"min ΔJ = {dJ.min():.3f}")
check("3 résidu RMS décroît avec N (1 > 15 > 100 > 300) sur p <= 1e5", RMS3[1e5][1] > RMS3[1e5][15] > RMS3[1e5][100] > RMS3[1e5][300], " ; ".join(f"N={N}: {RMS3[1e5][N]:.4f}" for N in NSET))
# ------------------------------------------------------------------ TÂCHE 4
print("== Tâche 4", flush=True)
b1 = S[1]; i0 = int(np.searchsorted(P, 5)); cls = (P % 6)
rows4 = []; W4 = {}
for lim in (1e5, 1e6):
    imax = int(np.searchsorted(P, lim, side="right")) - 1
    for m in (12, 24, 36):
        st = np.arange(i0, imax - m + 1, m); en = st + m
        dem = RJ[en] - RJ[st]; first = b1[en] - b1[st]
        stat = dict(nwin=len(st), med_abs_dem=float(np.median(np.abs(dem))), med_abs_first=float(np.median(np.abs(first))))
        # AB / BA
        ab = np.zeros(len(st)); ba = np.zeros(len(st))
        trans_AB = ((cls[:-1] == 5) & (cls[1:] == 1)).astype(int); trans_BA = ((cls[:-1] == 1) & (cls[1:] == 5)).astype(int)
        cAB = np.concatenate([[0], np.cumsum(trans_AB)]); cBA = np.concatenate([[0], np.cumsum(trans_BA)])
        ab = cAB[en] - cAB[st]; ba = cBA[en] - cBA[st]
        stat.update(mean_AB=float(ab.mean()), mean_BA=float(ba.mean()), max_absdiff=int(np.max(np.abs(ab - ba))))
        for N in (15, 100, 300):
            fol = (S[N] - b1)[en] - (S[N] - b1)[st]; res_ = dem - first - fol
            big = np.abs(first) > np.abs(dem)
            mask = big & (np.sign(first) != np.sign(fol)) & (np.abs(first + fol) < np.abs(first))
            stat[N] = dict(frac_big=float(big.mean()), frac_mask=float(mask.mean()), rms_res=float(np.sqrt(np.mean(res_ ** 2))), rms_fol=float(np.sqrt(np.mean(fol ** 2))),
                           rms_dem=float(np.sqrt(np.mean(dem ** 2))), rms_first=float(np.sqrt(np.mean(first ** 2))))
            rows4.append((lim, m, N, len(st), stat[N]["rms_dem"], stat[N]["rms_first"], stat[N]["rms_fol"], stat[N]["rms_res"], stat[N]["frac_big"], stat[N]["frac_mask"],
                          stat["mean_AB"], stat["mean_BA"], stat["max_absdiff"]))
        W4[(lim, m)] = stat
    print(lim, {k: v for k, v in W4.items() if k[0] == lim}, flush=True)
csv("e188_windows.csv", ["x_max", "window", "N", "n_windows", "rms_demand", "rms_first", "rms_followers", "rms_residual", "frac_abs_first_gt_demand", "frac_masking", "mean_AB", "mean_BA", "max_abs_AB_minus_BA"], rows4)
check("4 verrou de canal : |#AB - #BA| <= 1 sur chaque fenêtre (p<=1e6, 12/24/36)", all(W4[(1e6, m)]["max_absdiff"] <= 1 for m in (12, 24, 36)), f"max {[W4[(1e6,m)]['max_absdiff'] for m in (12,24,36)]}")
check("4 identité de fenêtre : demande = premier + suivants + résidu (par construction, RMS résidu fini)", all(np.isfinite(W4[(1e6, m)][300]["rms_res"]) for m in (12, 24, 36)), "calculé")
# ------------------------------------------------------------------ TÂCHE 5
print("== Tâche 5", flush=True)
xg = np.exp(np.linspace(np.log(10), np.log(1e6), 4000))
Rg = J0(xg) - expi(np.log(xg)) + np.log(2) - np.array([I_inf(x) for x in xg])
b1g = b_fun(0.5, ZS[0], xg)
Sg = Rg - b1g
Cg = np.max(np.abs(Rg) / np.sqrt(xg)); B = Cg * np.sqrt(xg)
lo_s = -B - b1g; hi_s = B - b1g
inside = np.all((Sg >= lo_s - 1e-9) & (Sg <= hi_s + 1e-9))
wrong = np.abs(Sg) > (B - np.abs(b1g)) + 1e-12
cut = [Rg[: 0]]  # placeholder
S300g = np.zeros_like(xg)
for n in range(300): S300g += b_fun(0.5, ZS[n], xg)
rms_R = float(np.sqrt(np.mean((Rg / np.sqrt(xg)) ** 2))); rms_RS = float(np.sqrt(np.mean(((Rg - S300g) / np.sqrt(xg)) ** 2)))
rows5 = [(x, r, b, s, l, h, bb - abs(b)) for x, r, b, s, l, h, bb in zip(xg[::20], Rg[::20], b1g[::20], Sg[::20], lo_s[::20], hi_s[::20], B[::20])]
csv("e188_signed_removal.csv", ["x", "R", "b1", "S", "signed_lo", "signed_hi", "wrong_halfwidth_B_minus_abs_b1"], rows5)
print(Cg, inside, wrong.sum(), rms_R, rms_RS, flush=True)
check("5 S = R - b_1 est dans l'intervalle SIGNÉ [-B-b_1, B-b_1], B = C√x (C = max|R|/√x sur la grille)", inside, f"C = {Cg:.4f}")
check("5 explicite : RMS((R - S_300)/√x) < RMS(R/√x) sur la grille", rms_RS < rms_R, f"{rms_RS:.4f} < {rms_R:.4f}")
check("5 la forme B-|b_1| est FAUSSE : violée par S en au moins un point (donc non admissible)", wrong.sum() > 0, f"{int(wrong.sum())}/{len(xg)} points de grille violent |S| <= B-|b_1|")
s_lo, s_hi = float(np.min(Sg / np.sqrt(xg))), float(np.max(Sg / np.sqrt(xg)))
# normalisations de b (amplitude) sur la grille : envelopes
def env_slope(beta, T, xlo=1e2):
    xx = np.exp(np.linspace(np.log(xlo), np.log(1e6), 6000)); bb = np.abs(b_fun(beta, T, xx)); lg = np.log(xx)
    bins = np.linspace(lg[0], lg[-1], 6 * int((lg[-1] - lg[0]) / np.log(10)) + 1); out = {}
    for name, f in (("bg", bb * lg / xx), ("on", bb * lg / np.sqrt(xx))):
        cx = []; cy = []
        for i in range(len(bins) - 1):
            mk = (lg >= bins[i]) & (lg < bins[i + 1])
            if mk.any(): cx.append(0.5 * (bins[i] + bins[i + 1])); cy.append(np.log(f[mk].max()))
        out[name] = slope(np.array(cx), np.array(cy))
    return out
env = {}
for label, beta in (("zeta ON beta=1/2", 0.5), ("W0.1 beta=0.6", 0.6), ("W0.1 beta=0.4", 0.4), ("W0.25 beta=0.75", 0.75), ("W0.25 beta=0.25", 0.25)):
    env[label] = env_slope(beta, ZS[0])
    print(label, env[label])
for label, beta in (("W0.1 beta=0.6", 0.6), ("W0.25 beta=0.75", 0.75)):
    check(f"6/5 enveloppe |b| : pente ON-scale = beta-1/2 ({label})", abs(env[label]["on"] - (beta - 0.5)) < 0.05, f"mesuré {env[label]['on']:.3f}, attendu {beta-0.5:.3f}")
    check(f"6/5 enveloppe |b| : pente fond = beta-1 < 0 ({label})", abs(env[label]["bg"] - (beta - 1)) < 0.05, f"mesuré {env[label]['bg']:.3f}, attendu {beta-1:.3f}")
check("5 enveloppe |b_1| ON : pente fond -1/2, pente ON 0", abs(env["zeta ON beta=1/2"]["bg"] + 0.5) < 0.05 and abs(env["zeta ON beta=1/2"]["on"]) < 0.05,
      f"fond {env['zeta ON beta=1/2']['bg']:.3f}, ON {env['zeta ON beta=1/2']['on']:.3f}")
csv("e188_envelope_slopes.csv", ["membre", "pente_fond", "pente_ON"], [(k, v["bg"], v["on"]) for k, v in env.items()])

# ------------------------------------------------------------------ SORTIE
DUR = time.time() - T0
npass = sum(1 for c in CONTROLS if c[1]); nfail = len(CONTROLS) - npass
L = []; P_ = L.append
P_("# E188 — fond li, cellules de Tour brute, modulation du canal de comptage\n")
P_(f"Script : `e188_background_cells_modulation.py`, durée {DUR:.1f} s. Zéros d'Odlyzko (300 premiers), `mpmath` + `scipy`. Aucun fichier Lean.\n")
P_("Calculé : contacts bruts `C_k = exp((φ+kπ)/T)`, `φ = arctan(T/β)` ; `b_ρ(x) = −2 Re Ei(ρ log x)` (branche principale, Im(ρ u) > 0, convention de e180) ; cellules `[C_k, C_{k+1}]` ; incréments entre événements premiers ; fenêtres 12/24/36 ; retrait signé du premier zéro ; monde témoin β = 1/2 ± δ (contributions seules).\n")
P_(f"## Contrôles : {npass} PASS, {nfail} FAIL (sur {len(CONTROLS)})\n")
for n, ok, d in CONTROLS: P_(f"- {'PASS' if ok else 'FAIL'} — {n} — {d}")
P_("\n## Mesures\n")
P_("### Tâche 2 : cellules ζ (β = 1/2), X = 1e6\n")
P_("| N zéros | cellules | max |Δb|/(2C^{β−1}Δli) | médiane |Δb/Δli| | pente fond (log C) | pente échelle ON |\n|---|---|---|---|---|---|")
for N in (15, 100, 300):
    a = AG[N]; P_(f"| {N} | {a['cells']} | {a['bnd']:.4f} | {a['med_bg']:.3e} | {a['s_bg']:.4f} [{a['s_bg_rng'][0]:.4f}, {a['s_bg_rng'][1]:.4f}] | {a['s_on']:.4f} [{a['s_on_rng'][0]:.4f}, {a['s_on_rng'][1]:.4f}] |")
a = AG8; P_(f"| 15 (X=1e8) | {a['cells']} | {a['bnd']:.4f} | {a['med_bg']:.3e} | {a['s_bg']:.4f} | {a['s_on']:.4f} |")
P_("\nPentes : régression de log|ratio| sur log C_k, cellules avec C_k ≥ 10 ; médiane sur les zéros, [min, max] entre crochets. Médiane de |Δb/(Δli C^{-1/2})| (échelle ON) : " + ", ".join(f"N={N}: {AG[N]['med_on']:.3e}" for N in AG) + ".\n")
P_("### Tâche 3 : résidu du canal de comptage aux événements premiers (ΔR_J − Σ_{n≤N} Δb_n), RMS\n")
P_("| p ≤ | événements | RMS ΔR_J | N=1 | N=15 | N=100 | N=300 |\n|---|---|---|---|---|---|---|")
for lim in (1e5, 1e6):
    r = RMS3[lim]; P_(f"| {lim:.0e} | {r['n']} | {r['rms_dR']:.4f} | " + " | ".join(f"{r[N]:.4f}" for N in NSET) + " |")
P_("\nPar décade (RMS du résidu) : voir `data/e188_prime_residuals_decades.csv`.\n")
for row in dec: P_(f"- [{row[0]:.0e}, {row[1]:.0e}] : {row[2]} événements, RMS ΔR {row[3]:.4f} ; résidu N=1 {row[4]:.4f}, 15 {row[5]:.4f}, 100 {row[6]:.4f}, 300 {row[7]:.4f}")
P_("\n### Tâche 4 : fenêtres de m événements consécutifs (non chevauchantes, premiers > 3), p ≤ 1e6\n")
P_("| m | N suivants | fenêtres | RMS demande | RMS premier | RMS suivants | RMS résidu | frac |premier|>|demande| | frac masquage | AB moy | BA moy |\n|---|---|---|---|---|---|---|---|---|---|---|")
for m in (12, 24, 36):
    for N in (15, 100, 300):
        s = W4[(1e6, m)]; q = s[N]
        P_(f"| {m} | {N} | {s['nwin']} | {q['rms_dem']:.4f} | {q['rms_first']:.4f} | {q['rms_fol']:.4f} | {q['rms_res']:.4f} | {q['frac_big']:.3f} | {q['frac_mask']:.3f} | {s['mean_AB']:.2f} | {s['mean_BA']:.2f} |")
P_("\nMasquage : |premier| > |demande|, signe(premier) ≠ signe(suivants), |premier + suivants| < |premier|. p ≤ 1e5 : voir `data/e188_windows.csv`.\n")
P_("### Tâche 5 : retrait signé du premier zéro (grille log, 4000 points, x ∈ [10, 1e6])\n")
P_(f"- C = max|R|/√x = {Cg:.4f} ; S/√x occupe [{s_lo:.4f}, {s_hi:.4f}] ; RMS(R/√x) = {rms_R:.4f}, RMS((R−S_300)/√x) = {rms_RS:.4f}.")
P_(f"- Intervalle signé `[−B−b_1, B−b_1]` : contient S en tout point. Forme fausse `|S| ≤ B−|b_1|` : violée en {int(wrong.sum())}/{len(xg)} points. Elle n'est jamais l'intervalle admissible ; échantillon : `data/e188_signed_removal.csv`.")
P_("\n### Tâche 6/7 : ζ contre monde témoin W_δ, pentes en log C_k (N = 300, X = 1e6)\n")
P_("| membre | β | pente fond Δb/Δli | pente échelle ON | attendu fond | attendu ON |\n|---|---|---|---|---|---|")
a = AG[300]; P_(f"| ζ | 0,5 | {a['s_bg']:.4f} | {a['s_on']:.4f} | −0,5 | 0 |")
for d in (0.1, 0.25):
    for sgn in (1, -1):
        a = WIT[(d, sgn, 300)]; b_ = 0.5 + sgn * d
        P_(f"| W_{d} | {b_:.2f} | {a['s_bg']:.4f} | {a['s_on']:.4f} | {b_-1:.2f} | {sgn*d:+.2f} |")
P_("\nTous N (15/100/300) : `data/e188_witness_slopes.csv`. Enveloppes de |b| sur la grille (premier zéro, x ∈ [1e2, 1e6]) : `data/e188_envelope_slopes.csv` — " + " ; ".join(f"{k}: fond {v['bg']:.3f}, ON {v['on']:.3f}" for k, v in env.items()) + ".\n")
P_("Lecture : la normalisation par le fond (Δb/Δli) tend vers 0 aussi pour β = 1/2 + δ < 1, ζ et W_δ ne sont donc PAS séparés par elle ; la normalisation à l'échelle ON croît comme C_k^{+δ} pour β = 1/2 + δ, reste plate pour ζ, et décroît pour le membre bas β = 1/2 − δ. Le monde témoin sépare seulement par l'échelle ON, c'est-à-dire par la taille exacte du poids.\n")
P_("## Portée\n")
P_("Observations sur un nombre fini de zéros (15, 100, 300) et à x fini (≤ 1e6, ≤ 1e8 pour 15 zéros). Les identités (1a–1e, bornes compilées de cellule) sont des vérifications numériques de formules démontrées, pas des preuves. Aucune borne uniforme à l'infini n'est dérivée ; la troncature au-delà du 300e zéro n'est pas contrôlée (le résidu de la tâche 3 mesure cette troncature, il n'est pas une borne). Les pentes sont des ajustements sur des cellules finies. La borne signée de la tâche 5 utilise C = max sur la grille, un maximum échantillonné et non un supremum. Aucun changement Lean, aucune conclusion sur RH.")
open(os.path.join(HERE, "e188_background_cells_modulation_output.md"), "w").write("\n".join(L) + "\n")
print(f"\nPASS {npass} FAIL {nfail}  durée totale {DUR:.1f} s")
