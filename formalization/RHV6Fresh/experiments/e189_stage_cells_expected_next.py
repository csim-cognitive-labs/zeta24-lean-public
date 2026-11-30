# -*- coding: utf-8 -*-
"""E189 : cellules d'étage (k = n) du membre de rang n, attendu du canal J pour le membre suivant, intervalles admissibles
tirés de l'historique, inversion tangentielle. Observations sur zéros publiés d'Odlyzko (tous supposés ON, beta = 1/2).
Aucun fichier Lean. Voir e189_stage_cells_expected_next_output.md."""
import time, os
import numpy as np, mpmath as mp
from scipy.special import exp1, expi
T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, "data")
ZS = np.loadtxt(os.path.join(DATA, "odlyzko_zeros1_first5000.txt"))[:5000]
NZ = len(ZS); PI = np.pi; BETA = 0.5
SCALES = (15, 100, 300); NMAX = 300
CONTROLS = []
def check(name, ok, detail=""):
    CONTROLS.append((name, bool(ok), detail)); print(("PASS " if ok else "FAIL ") + name + " | " + detail, flush=True)
def csv(name, header, rows):
    with open(os.path.join(DATA, name), "w") as f:
        f.write(",".join(header) + "\n")
        for r in rows: f.write(",".join(str(v) for v in r) + "\n")
GLX, GLW = np.polynomial.legendre.leggauss(32)
def gl(f, a, b):
    a = np.atleast_1d(a); b = np.atleast_1d(b)
    m = 0.5 * (a + b)[:, None]; h = 0.5 * (b - a)[:, None]
    return (f(m + h * GLX[None, :]) * GLW[None, :] * h).sum(axis=1)
def bu(T, u):
    """b_rho(e^u) = -2 Re Ei(rho u), branche principale (convention E188). T, u broadcastables."""
    z = (BETA + 1j * np.asarray(T, float)) * np.asarray(u, float)
    return 2.0 * exp1(-z).real
def dbcell(T, a, b):  # Delta b par quadrature, T, a, b broadcastables
    T = np.asarray(T, float)
    return gl(lambda u: -2 * np.exp(BETA * u) * np.cos(T.reshape(-1, 1) * u) / u, a, b) if T.ndim <= 1 else None
def dli(a, b): return gl(lambda u: np.exp(u) / u, a, b)
def dK(a, b): return -gl(lambda u: 1.0 / ((np.exp(2 * u) - 1) * u), a, b)
def med(x): return float(np.median(x))
# prime powers
def sieve(n):
    s = np.ones(n + 1, bool); s[:2] = False
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0]
PR = sieve(2000000)
PP = []; PW = []
for p in PR[PR <= 20000]:
    q = int(p); k = 1
    while q <= 20000: PP.append(q); PW.append(1.0 / k); q *= p; k += 1
o = np.argsort(PP); PP = np.array(PP, float)[o]; PW = np.array(PW)[o]; CUMW = np.concatenate([[0], np.cumsum(PW)])
def Jmid(x):
    x = np.asarray(x, float)
    return 0.5 * (CUMW[np.searchsorted(PP, x, 'left')] + CUMW[np.searchsorted(PP, x, 'right')])

# ---------------------------------------------------------------- objets du membre de rang n
n_ = np.arange(1, NZ + 1)
phi = np.arctan(ZS / BETA); U = (phi + n_ * PI) / ZS; W = PI / ZS; AM = 1 / np.sqrt(ZS ** 2 + .25)
UB = U + W; CM = np.exp(U); CP = np.exp(UB)

# ================================================================ TÂCHE 1
print("== Tâche 1", flush=True)
mp.mp.dps = 30
Ln = dli(U[:NMAX], UB[:NMAX])
Lmp = np.array([float(mp.li(mp.e ** mp.mpf(float(b))) - mp.li(mp.e ** mp.mpf(float(a)))) for a, b in zip(U[:NMAX], UB[:NMAX])])
# li(e^b)-li(e^a) en mpmath à partir des mêmes bornes flottantes
rel = np.max(np.abs(Ln - Lmp) / Lmp)
check("1 L_n : Gauss-Legendre sur e^u/u vs différence mpmath li (300 membres)", rel < 1e-12, f"err rel max {rel:.1e}")
Db_q = np.array([dbcell(np.array([ZS[i]]), U[i], UB[i])[0] for i in range(NMAX)])
Db_e = bu(ZS[:NMAX], UB[:NMAX]) - bu(ZS[:NMAX], U[:NMAX])
relb = np.max(np.abs(Db_q - Db_e) / np.maximum(np.abs(Db_q), 1e-3 * 2 * CM[:NMAX] ** -.5 * Ln))
check("1 Delta b_n : quadrature de -2 e^{u/2} cos(Tu)/u vs b(C+)-b(C-) (Ei scipy)", relb < 1e-9, f"err max (échelle max(|.|,1e-3*2C^-1/2 L)) {relb:.1e}")
mpD = []
for i in range(15):
    f = lambda u: -2 * mp.e ** (u / 2) * mp.cos(mp.mpf(float(ZS[i])) * u) / u
    mpD.append(float(mp.quad(f, [mp.mpf(float(U[i])), mp.mpf(float(UB[i]))])))
rm = max(abs(mpD[i] - Db_q[i]) / max(abs(mpD[i]), 1e-12) for i in range(15))
check("1 Delta b_n (15 premiers) vs mpmath.quad", rm < 1e-9, f"err rel max {rm:.1e}")
a_, b_ = U[:NMAX], UB[:NMAX]; w_ = W[:NMAX]
cls = np.where(b_ <= 1, 0, np.where(a_ >= 1, 2, 1))  # 0 avant, 1 croisement, 2 après
CN = ["avant", "croisement", "après"]
check("1 L >= e*W universel", np.all(Ln >= np.e * w_ * (1 - 1e-13)), f"min L/(eW) = {np.min(Ln/(np.e*w_)):.6f}")
fa = np.exp(a_) / a_; fb = np.exp(b_) / b_
m_after = cls == 2; m_before = cls == 0; m_cross = cls == 1
okA = np.all((w_ * fa <= Ln * (1 + 1e-13))[m_after] & (Ln <= w_ * fb * (1 + 1e-13))[m_after]) if m_after.any() else True
okB = np.all((w_ * fb <= Ln * (1 + 1e-13))[m_before] & (Ln <= w_ * fa * (1 + 1e-13))[m_before]) if m_before.any() else True
okC = np.all((np.e * w_ <= Ln * (1 + 1e-13))[m_cross] & (Ln <= w_ * np.maximum(fa, fb) * (1 + 1e-13))[m_cross]) if m_cross.any() else True
check(f"1 après (u>=1) : W e^a/a <= L <= W e^b/b ({m_after.sum()} cellules)", okA, "")
check(f"1 avant (u+W<=1) : W e^b/b <= L <= W e^a/a ({m_before.sum()} cellules)", okB, "")
check(f"1 croisement : eW <= L <= W max(e^a/a, e^b/b) ({m_cross.sum()} cellules)", okC, f"{m_cross.sum()} cellules")
Dn_log = (PI / 2 + n_ * PI) / ZS
ok_in = np.all((Dn_log > U) & (Dn_log < UB))
check("1 D_n = exp((pi/2+n pi)/T) dans (C-, C+) strictement (5000 membres)", ok_in, f"min marge relative {np.min(np.minimum(Dn_log-U,UB-Dn_log)/W):.2e} W")
e_gap = np.max(np.abs((Dn_log - U) - np.arctan(BETA / ZS) / ZS))
check("1 log(D/C-) = arctan(beta/T)/T (5000 membres)", e_gap < 1e-12, f"err abs max {e_gap:.1e}")
bound = np.abs(Db_e) / (2 * CM[:NMAX] ** (BETA - 1) * Ln)
check("1 |Delta b_n| <= 2 (C-)^{beta-1} L_n", np.all(bound <= 1 + 1e-12), f"max rapport {bound.max():.4f}")
# interprétation de 'a' dans L/a : amplitude a_n
rat = {"L/W": Ln / w_, "L/a_n": Ln / AM[:NMAX], "L/a_n^2": Ln / AM[:NMAX] ** 2}
T1 = {}
for N in SCALES:
    sl = slice(0, N); T1[N] = {"cls": [int((cls[sl] == c).sum()) for c in range(3)]}
    for k, v in rat.items():
        d = np.diff(v[sl]); T1[N][k] = (v[sl].min(), med(v[sl]), v[sl].max(), int((d > 0).sum()), int((d < 0).sum()))
    T1[N]["db"] = (float(np.min(Db_e[sl])), med(np.abs(Db_e[sl])), float(np.max(np.abs(Db_e[sl]))))
    T1[N]["bnd"] = float(bound[sl].max())
    T1[N]["Lmin_over_eW"] = float((Ln[sl] / (np.e * w_[sl])).min())
csv("e189_cells.csv", ["n", "T", "u_Cminus", "W", "C_minus", "C_plus", "L", "classe", "L_over_W", "L_over_a", "L_over_a2", "Delta_b", "bound_ratio"],
    [(i + 1, ZS[i], U[i], W[i], CM[i], CP[i], Ln[i], CN[cls[i]], Ln[i] / w_[i], Ln[i] / AM[i], Ln[i] / AM[i] ** 2, Db_e[i], bound[i]) for i in range(NMAX)])

# ================================================================ TÂCHE 2
print("== Tâche 2", flush=True)
T2 = {}
for g in (3, 4):
    ordd = 0; ovl = 0; tot = 0; gaps = []; ncross = 0
    for N in SCALES:
        ordd = ovl = tot = 0; gaps = []
        for n in range(1, N - g + 2):
            idx = np.arange(n - 1, n - 1 + g)
            tot += 1
            # cellules disjointes et ordonnées en u ?
            hi = UB[idx[:-1]]; lo = U[idx[1:]]
            if np.all(lo >= hi): ordd += 1
            else: ovl += 1
            gaps.extend(((lo - hi) / W[idx[:-1]]).tolist())
        T2[(g, N)] = dict(tot=tot, ordered=ordd, overlap=ovl, gmin=min(gaps), gmed=med(gaps), gmax=max(gaps))
dgap = np.array([(U[i + 1] - UB[i]) / W[i] for i in range(NZ - 1)])
Ginc = np.diff(U[:NMAX])
print(f"MESURE 2 u_(n+1) > u_n : {(Ginc>0).sum()}/{NMAX-1} ; max u_n = {U[:NMAX].max():.3f}", flush=True)
UINC = (int((Ginc > 0).sum()), int((Ginc < 0).sum()))
# fenêtres globales non chevauchantes de premiers, p <= 1e5
PR5 = PR[(PR > 3) & (PR <= 100000)].astype(float)
NB = NMAX + 3
uq = np.log(PR5)
B = np.empty((NB, len(PR5)))
for j in range(NB): B[j] = bu(ZS[j], uq)
LI = expi(uq)
GW = {}
for m in (12, 24, 36):
    idx = np.arange(0, len(PR5) - m, m)
    dl = LI[idx + m] - LI[idx]
    for g in (3, 4):
        for N in SCALES:
            sums = []
            for n in range(0, N - g + 1):
                s = B[n:n + g].sum(axis=0); sums.append(s[idx + m] - s[idx])
            S = np.array(sums)
            GW[(m, g, N)] = (len(idx), np.sqrt(np.mean(dl ** 2)), np.sqrt(np.mean(S ** 2)), med(np.abs(S) / dl), med(np.abs(S).max(axis=0) / dl))
# fenêtres ancrées (Tâche 3) calculées plus bas

# ================================================================ TÂCHE 3
print("== Tâche 3", flush=True)
# vérification du signe de la formule explicite de J, 5000 zéros
xs = np.array([7.5, 13.3, 23.5, 50.5, 123.4, 500.5, 2000.5, 10000.5])
uxs = np.log(xs)
Kx = np.array([-np.log(2) + gl(lambda u: 1.0 / ((np.exp(2 * u) - 1) * u), np.array([u0]), np.array([u0 + 12]))[0] for u0 in uxs])
bx = bu(ZS[:, None], uxs[None, :])
S5000 = bx.sum(axis=0); S2500 = bx[:2500].sum(axis=0)
Jx = Jmid(xs); lix = expi(uxs)
res5 = Jx - lix - S5000 - Kx; res2 = Jx - lix - S2500 - Kx
res5_wrong = Jx - lix + S5000 - Kx
SM = xs <= 500   # domaine du contrôle : x <= 500 (cellules de l'expérience : C <= 18). Au-delà, x*2pi/T_5000 dépasse l'espacement des sauts : mesure seulement.
check("3 formule explicite J = li + sum_paires b + K (5000 zéros), x <= 500 : résidu max", np.max(np.abs(res5[SM])) < 0.05, f"|résidu| max {np.max(np.abs(res5[SM])):.3e} ; x = {xs[SM].tolist()} ; (x=2000.5, 10000.5 : {res5[-2]:+.2e}, {res5[-1]:+.2e}, limités par la résolution, mesures)")
check("3 signe : le signe opposé (J = li - sum b + K) donne un résidu plus grand", np.max(np.abs(res5_wrong[SM])) > 3 * np.max(np.abs(res5[SM])), f"x<=500 : {np.max(np.abs(res5_wrong[SM])):.3e} contre {np.max(np.abs(res5[SM])):.3e}")
check("3 le résidu diminue de N=2500 à N=5000 (somme des |résidus|, x <= 500)", np.sum(np.abs(res5[SM])) < np.sum(np.abs(res2[SM])), f"x<=500 : {np.sum(np.abs(res2[SM])):.3e} -> {np.sum(np.abs(res5[SM])):.3e}")
# intervalles : [cellule propre, fenêtres 12/24/36 ancrées en p = plus grand premier <= C-]
prm = PR[PR <= 3000].astype(float)
def anchored(i):
    c = CM[i]
    out = {"cell": (U[i], UB[i])}
    if c >= 2:
        k = np.searchsorted(prm, c, 'right') - 1
        for m in (12, 24, 36): out[m] = (np.log(prm[k]), np.log(prm[k + m])); out[('p', m)] = (prm[k], prm[k + m])
    return out
KEYS = ["cell", 12, 24, 36]
anch = [anchored(i) for i in range(NMAX)]
# D[key] : (NMAX, NZ) = Delta b_j sur l'intervalle ancré de n
DB = {}; DLI = {}; DJ = {}; DKK = {}; VALID = {}
for key in KEYS:
    lo = np.array([anch[i][key][0] if key in anch[i] else np.nan for i in range(NMAX)])
    hi = np.array([anch[i][key][1] if key in anch[i] else np.nan for i in range(NMAX)])
    ok = np.isfinite(lo); VALID[key] = ok
    lo2 = np.where(ok, lo, 1.0); hi2 = np.where(ok, hi, 1.1)
    DB[key] = (bu(ZS[None, :], hi2[:, None]) - bu(ZS[None, :], lo2[:, None]))
    DLI[key] = dli(lo2, hi2); DKK[key] = dK(lo2, hi2)
    if key == 'cell': DJ[key] = Jmid(np.exp(hi2)) - Jmid(np.exp(lo2))
    else:  # extrémités = premiers exacts (éviter exp(log p) != p, qui change la convention du saut)
        plo = np.array([anch[i][('p', key)][0] if ok[i] else 1.0 for i in range(NMAX)]); phi_ = np.array([anch[i][('p', key)][1] if ok[i] else 1.1 for i in range(NMAX)])
        DJ[key] = Jmid(phi_) - Jmid(plo)
CS = {k: np.cumsum(DB[k], axis=1) for k in KEYS}
T3 = {}; rows3 = []
def S(key, i, a, b):  # somme des Delta b_j, rangs a..b (1-indexés, inclusifs)
    c = CS[key][i]; return (c[b - 1] if b >= 1 else 0.0) - (c[a - 2] if a >= 2 else 0.0)
for key in KEYS:
    cols = {k: [] for k in ("n", "dJ", "dli", "H", "dK", "Q", "bn", "after", "after2500", "tailtrunc", "resid")}
    for i in range(NMAX):
        if not VALID[key][i]: continue
        n = i + 1
        H = S(key, i, 1, n - 1); Q = DJ[key][i] - DLI[key][i] - H - DKK[key][i]
        bn = DB[key][i, i]; aft = S(key, i, n + 1, NZ); aft25 = S(key, i, n + 1, 2500)
        for k_, v in zip(cols, (n, DJ[key][i], DLI[key][i], H, DKK[key][i], Q, bn, aft, aft25, aft - aft25, Q - bn - aft)): cols[k_].append(v)
        rows3.append((key, n, DJ[key][i], DLI[key][i], H, DKK[key][i], Q, bn, aft, aft - aft25, Q - bn - aft))
    cols = {k: np.array(v) for k, v in cols.items()}
    T3[key] = cols
csv("e189_expected_next.csv", ["intervalle", "n", "dJ", "dli", "dH_history", "dK", "dQ_expected", "db_n", "dQ_after_5000", "tail_2500_5000", "residual"], rows3)
# contrôle : identité exacte résidu = Delta J - formule complète (queue > 5000), valeurs
# 'resid' = DeltaJ - dli - H - dK - bn - after = - (queue au-delà de 5000) ; doit être petit mais pas nul
for key in KEYS:
    c = T3[key]
    if len(c["n"]) == 0: continue
    nz = np.sum(c["dJ"] != 0)
    check(f"3 [{key}] identité de décomposition : Q - b_n - après = ΔJ - Δ(formule complète 5000) (cohérence arithmétique)", np.max(np.abs(c["resid"] - (c["dJ"] - c["dli"] - c["dK"] - np.array([CS[key][i][-1] for i in c["n"] - 1])))) < 1e-9, f"{len(c['n'])} intervalles, ΔJ≠0 sur {nz}")
for N in SCALES:
    T3[("sc", N)] = {}
    for key in KEYS:
        c = T3[key]; msk = c["n"] <= N
        if msk.sum() == 0: T3[("sc", N)][key] = None; continue
        f = lambda x: float(np.sqrt(np.mean(x[msk] ** 2)))
        T3[("sc", N)][key] = dict(cnt=int(msk.sum()), nJ=int((c["dJ"][msk] != 0).sum()), rQ=f(c["Q"]), rb=f(c["bn"]), rd=f(c["Q"] - c["bn"]), raft=f(c["after"]),
                                  rtail=f(c["tailtrunc"]), rres=f(c["resid"]), rli=f(c["dli"]), rH=f(c["H"]),
                                  medratio=med(np.abs(c["Q"] - c["bn"])[msk] / np.maximum(np.abs(c["after"])[msk], 1e-300)))
# groupes de 3/4 sur les fenêtres ancrées
T2a = {}
for key in (12, 24, 36):
    ok = VALID[key]
    for g in (3, 4):
        for N in SCALES:
            vals = []; dls = []
            for i in range(0, N - g + 1):
                if not ok[i]: continue
                vals.append(DB[key][i, i:i + g].sum()); dls.append(DLI[key][i])
            if vals: T2a[(key, g, N)] = (len(vals), float(np.sqrt(np.mean(np.square(vals)))), float(np.sqrt(np.mean(np.square(dls)))), med(np.abs(vals) / np.abs(dls)))

# ================================================================ TÂCHE 4 (corrigée) : prédicteur lié, seuil démontré
print("== Tâche 4 (prédicteur lié)", flush=True)
from scipy.integrate import quad
# --- seuil certifié : budget(T) <= 2 sum_{g>T} g^-2 <= S_up(T) = 4 int_T^inf N_up(t) t^-3 dt (Rosser 1941, certificat EXTERNE)
def N_up(t): return t / (2 * PI) * np.log(t / (2 * PI * np.e)) + 7 / 8 + 0.137 * np.log(t) + 0.443 * np.log(np.log(t)) + 1.588
f_int = lambda t: N_up(t) / t ** 3
TG0, TG1, HG = 13.0, 700.0, 0.005
tg = np.arange(TG0, TG1 + HG / 2, HG); fg = f_int(tg)
seg = (fg[1:] + fg[:-1]) / 2 * HG
tail_inf = quad(f_int, TG1, np.inf, limit=200)[0]
cum_to_end = np.concatenate([np.cumsum(seg[::-1])[::-1], [0.0]]) + tail_inf   # int_{tg[i]}^inf
def S_up(T): return 4 * np.interp(T, tg, cum_to_end)
def S_up_exact(T): return 4 * quad(f_int, T, np.inf, limit=200)[0]
errS = max(abs(S_up(t) - S_up_exact(t)) / S_up_exact(t) for t in (14.2, 30.0, 100.3, 250.0, 407.0))
check("4 S_up(T) = 4 int_T^inf N_up t^-3 : interpolation (trapèze 0,005 + queue quad) vs quad direct", errS < 1e-6, f"err rel max {errS:.1e} ; S_up(14,13)={S_up(14.13):.4e}, S_up(100)={S_up(100.0):.4e}, S_up(400)={S_up(400.0):.4e}")
S5000 = S_up_exact(ZS[-1])
# --- arithmétique : Lambda, fond trivial, R_smooth NON normalisé
LAMX = 3000; LAM = np.zeros(LAMX + 1)
for p in PR[PR <= LAMX]:
    q = int(p)
    while q <= LAMX: LAM[q] = np.log(p); q *= int(p)
LOG2PI = np.log(2 * PI); ZP_M1 = 1 / 12 - 0.2487544770337842; LD_M1 = ZP_M1 / (-1 / 12)
def R_smooth(x):   # S(x) - bg(x), S = sum_{n<x} Lambda(n)(1-n/x) (n <= ceil(x)-1), non normalisé
    x = float(x); n = np.arange(1, int(np.ceil(x)))
    S = float(np.sum(LAM[n] * (1 - n / x)))
    triv = sum(-x ** (-2 * k) / (2 * k * (2 * k - 1)) for k in range(1, 60))
    return S - (x / 2 - LOG2PI + LD_M1 / x + triv)
def ct(rho, x):    # c~(rho;x) = -2 Re(x^rho/(rho(rho+1)))
    return -2 * (np.exp(rho * np.log(x)) / (rho * (rho + 1))).real
RH5 = BETA + 1j * ZS
absq = 1.0 / np.abs(RH5 * (RH5 + 1)); bud_suffix = 2 * np.concatenate([np.cumsum(absq[::-1])[::-1], [0.0]])  # bud_suffix[j] = 2 sum_{i>=j}
# --- grille liée
DT = 0.01; TOFF = DT * np.arange(1, 1001)             # T = T_{n-1} + TOFF
BETAS = np.concatenate([np.arange(0.05, 0.4751, 0.025), [0.5]]); NB_ = len(BETAS); IB_ON = NB_ - 1
assert abs(BETAS[-2] - 0.475) < 1e-12 and NB_ == 19
CFG = ["K0", "K1", "K2", "K3"]; NPT = {"K0": 5, "K1": 5 + 13, "K2": 5 + 25, "K3": 5 + 37}
prm = PR[PR <= 3000].astype(float)
def Fcand(beta, T, xs):
    lx = np.log(xs)
    def one(bt):
        rho = bt + 1j * T
        return -2 * (np.exp(bt * lx + 1j * T * lx) / (rho * (rho + 1))).real
    out = one(beta)
    mir = (beta < 0.5 - 1e-12)
    return out + np.where(mir, one(1 - beta), 0.0)
rows4 = []; R4 = {}; anch_low = 0; WORST = []
for n in range(2, NMAX + 1):
    i_e = n - 2
    lo, hi = CM[i_e], CP[i_e]
    w0 = np.linspace(lo, hi, 5)
    if lo >= 2: k = int(np.searchsorted(prm, lo, 'right') - 1)
    else: k = 0; anch_low += 1
    pw = prm[k:k + 37]; assert len(pw) == 37
    xs = np.concatenate([w0, pw])
    Y = np.array([R_smooth(x) for x in xs]) - ct(RH5[:n - 1, None], xs[None, :]).sum(axis=0)
    Cm = ct(RH5[:, None], xs[None, :])
    Qm = Cm[n:].sum(axis=0); Ftrue = Cm[n - 1]
    Tn = ZS[n - 1]; tau_n = S_up(Tn) * xs
    resid = Y - Ftrue - Qm
    Tc = ZS[n - 2] + TOFF
    Fg = Fcand(BETAS[:, None, None], Tc[None, :, None], xs[None, None, :])
    D = Y[None, None, :] - Fg
    Sc = S_up(Tc)
    tau = Sc[:, None] * xs[None, :]
    okpt = np.abs(D) <= tau[None, :, :]
    order = np.argsort(xs, kind='stable'); pairs = [(order[a], order[a + 1]) for a in range(len(order) - 1)]
    pairs += [(0, 4), (5, 5 + 12), (5, 5 + 24), (5, 5 + 36)]
    jfail = np.zeros((NB_, len(Tc)), bool)
    for a, b in pairs:
        jfail |= np.abs(D[:, :, b] - D[:, :, a]) > Sc[None, :] * (xs[a] + xs[b])
    okc = {c: okpt[:, :, :NPT[c]].all(axis=2) for c in CFG}
    extra_joint = int((okc["K3"] & jfail).sum())
    kT = int(np.clip(round((Tn - ZS[n - 2]) / DT) - 1, 0, 999)); in_range = (Tn - ZS[n - 2]) <= 10.0 + 1e-9
    true_exact = {c: bool(np.all(np.abs(Y - Ftrue)[:NPT[c]] <= tau_n[:NPT[c]])) for c in CFG}
    bud_meas = bud_suffix[n]
    rec = {}; prev_cnt = None
    for c in CFG:
        ok = okc[c]; cnt = int(ok.sum()); Tadm = ok.any(axis=0); Tv = Tc[Tadm]
        bb, tt = np.nonzero(ok)
        if cnt:
            bet = BETAS[bb]; Ta = Tc[tt]; u = (np.arctan(Ta / bet) + n * PI) / Ta; w = PI / Ta
            Cmn, Cpl = np.exp(u), np.exp(u + w)
            Tinv = PI / (np.log(Cpl) - np.log(Cmn)); th = Tinv * np.log(Cmn) - n * PI
            binv = Tinv / np.tan(th)
            ev = np.maximum(np.abs(Tinv - Ta) / Ta, np.abs(binv - bet)); e_inv = float(np.max(ev))
            if c == "K0":
                for q_ in np.argsort(ev)[-3:]: WORST.append((float(ev[q_]), n, float(bet[q_]), float(Ta[q_])))
            thm = np.mod(th, PI); band = bool(np.all((thm > np.arctan(Ta) - 1e-9) & (thm < PI / 2 + 1e-9)))
            rec[c] = dict(cnt=cnt, Tmin=Tv.min(), Tmax=Tv.max(), Tspan=Tv.max() - Tv.min(), Tmeas=len(Tv) * DT, bmin=bet.min(), bmax=bet.max(),
                          Cmmin=Cmn.min(), Cmmax=Cmn.max(), Cpmin=Cpl.min(), Cpmax=Cpl.max(), lw=float(u.max() - u.min()), einv=e_inv, band=band)
        else:
            rec[c] = dict(cnt=0, Tmin=np.nan, Tmax=np.nan, Tspan=np.nan, Tmeas=0.0, bmin=np.nan, bmax=np.nan, Cmmin=np.nan, Cmmax=np.nan, Cpmin=np.nan, Cpmax=np.nan, lw=np.nan, einv=0.0, band=True)
        r = rec[c]; npt = NPT[c]
        r["cov_grid"] = bool(ok[IB_ON, kT]) and in_range; r["cov_exact"] = true_exact[c] and in_range
        r["red"] = (cnt / prev_cnt) if (prev_cnt and prev_cnt > 0) else np.nan; prev_cnt = cnt
        r["trunc"] = float(np.max(np.abs(Qm[:npt]) / tau_n[:npt])); r["need"] = float(np.max(np.abs(Y - Ftrue)[:npt] / tau_n[:npt]))
        oon = ok[IB_ON]; Tvo = Tc[oon]
        r["on_cnt"] = int(oon.sum()); r["on_Tmin"] = Tvo.min() if len(Tvo) else np.nan; r["on_Tmax"] = Tvo.max() if len(Tvo) else np.nan; r["on_meas"] = len(Tvo) * DT
        r["on_cov"] = bool(oon[kT]) and in_range
        rows4.append((n, c, npt, cnt, int(r["cov_grid"]), int(r["cov_exact"]), r["Tmin"], r["Tmax"], r["Tspan"], r["Tmeas"], r["bmin"], r["bmax"], r["Cmmin"], r["Cmmax"], r["Cpmin"], r["Cpmax"], r["lw"],
                      r["on_cnt"], r["on_Tmin"], r["on_Tmax"], r["on_meas"], int(r["on_cov"]), r["trunc"], r["need"], 1 / r["need"] if r["need"] > 0 else np.inf, S_up(Tn), bud_meas / S_up(Tn), extra_joint))
    R4[n] = dict(rec=rec, extra_joint=extra_joint, dom=bool(np.all(np.abs(Qm) <= tau_n)), xs=xs, bud=bud_meas, S=S_up(Tn),
                 resid_ok=bool(np.all(np.abs(resid) <= S5000 * xs)), resid_rel=float(np.max(np.abs(resid) / np.maximum(np.abs(Y), 1e-12))), maxabsres=float(np.max(np.abs(resid))),
                 resid_over_bound=float(np.max(np.abs(resid) / (S5000 * xs))), bud_ok=bool(bud_meas <= S_up(Tn)),
                 sub_ok=all(rec[CFG[j + 1]]["cnt"] <= rec[CFG[j]]["cnt"] for j in range(3)))
print(f"   prédicteur lié calculé {time.time()-T0:.1f} s", flush=True)
ranks = list(range(2, NMAX + 1))
check("4 identité Y = F(1/2,T_n) + Q_mesuré + résidu : |résidu| <= S_up(T_5000)·x (borne démontrée de la queue au-delà de 5000), 299 rangs × 42 points", all(R4[n]["resid_ok"] for n in ranks),
      f"max |résidu|/(S_up(T_5000)·x) = {max(R4[n]['resid_over_bound'] for n in ranks):.3f} ; max |résidu| = {max(R4[n]['maxabsres'] for n in ranks):.2e} ; max relatif à |Y| = {max(R4[n]['resid_rel'] for n in ranks):.2e} (tolérance = borne démontrée, non ajustée)")
check("4 τ_cert(T_n,x) = S_up(T_n)·x domine |Q_mesuré(x)| à tous les points (299 rangs)", all(R4[n]["dom"] for n in ranks), f"max |Q_mesuré|/τ_cert = {max(R4[n]['rec']['K3']['trunc'] for n in ranks):.3e}")
check("4 budget mesuré 2Σ_{n<j<=5000} 1/|ρ(ρ+1)| <= S_up(T_n)", all(R4[n]["bud_ok"] for n in ranks), f"max rapport = {max(R4[n]['bud']/R4[n]['S'] for n in ranks):.3f}")
WORST.sort(reverse=True); mp.mp.dps = 50; e_mp = 0.0
for ev_, n_, b_, T_ in WORST[:60]:
    b_m, T_m = mp.mpf(b_), mp.mpf(T_)
    um = (mp.atan(T_m / b_m) + n_ * mp.pi) / T_m; Cmm = mp.e ** um; Cpm = Cmm * mp.e ** (mp.pi / T_m)
    Ti = mp.pi / mp.log(Cpm / Cmm); thm_ = Ti * mp.log(Cmm) - n_ * mp.pi; bi = Ti / mp.tan(thm_)
    e_mp = max(e_mp, float(max(abs(Ti - T_m) / T_m, abs(bi - b_m))))
check("4 inversion tangentielle des paires admissibles : T = π/log(C+/C-), β = T cot(T log C- − nπ) restituent (β,T) (précision 50 chiffres, 60 pires paires en double précision)", e_mp < 1e-9,
      f"err mpmath max {e_mp:.1e} ; en double précision (toutes paires, K0..K3) err max {max(R4[n]['rec'][c]['einv'] for n in ranks for c in CFG):.1e} (perte de conditionnement : T·log C- ≈ nπ ≈ 10^3 et β = T/tan θ avec θ proche de π/2 pour β petit ; erreur d'arrondi, pas d'identité)")
check("4 phase θ mod π ∈ ]arctan T, π/2[ pour toutes les paires admissibles (β<1)", all(R4[n]['rec'][c]['band'] for n in ranks for c in CFG), "")
check("4 emboîtement : K3 ⊂ K2 ⊂ K1 ⊂ K0 (nombres de paires admissibles décroissants)", all(R4[n]["sub_ok"] for n in ranks), "")
check("4 critère conjoint par filtres de différences : exclut-il une paire de plus que le critère ponctuel ?", sum(R4[n]["extra_joint"] for n in ranks) == 0, f"paires exclues en plus : {sum(R4[n]['extra_joint'] for n in ranks)} (inégalité triangulaire : attendu 0)")
cov3 = sum(R4[n]['rec']['K3']['cov_grid'] for n in ranks); cov3x = sum(R4[n]['rec']['K3']['cov_exact'] for n in ranks)
check("4 couverture du vrai (1/2,T_n) à K3 (point de grille le plus proche)", cov3 == len(ranks), f"{cov3}/{len(ranks)} (exact T_n : {cov3x}/{len(ranks)}) ; T_n−T_(n−1) > 10 : {sum(1 for n in ranks if ZS[n-1]-ZS[n-2] > 10)}")
csv("e189_linked_predictor.csv", ["n", "config", "points", "paires_admissibles", "couvre_grille", "couvre_exact", "T_min", "T_max", "T_span", "T_mesure", "beta_min", "beta_max", "Cminus_min", "Cminus_max", "Cplus_min", "Cplus_max", "largeur_log_Cminus",
                                   "ON_paires", "ON_T_min", "ON_T_max", "ON_T_mesure", "ON_couvre", "troncature_fraction", "necessaire_sur_tau", "facteur_tau_sur_necessaire", "S_up_Tn", "budget_mesure_sur_S_up", "joint_exclus_en_plus"], rows4)
# --- mesure M_sup (pas un certificat)
MSUP = []
for n in (10, 50, 150, 300):
    xs = R4[n]["xs"]; Tq = ZS[n - 2]; tgrid = Tq + np.arange(0, 2000, 0.05)
    for lab, (a, b) in (("W0 extrémités", (0, 4)), ("W12 extrémités", (5, 17)), ("W36 extrémités", (5, 41)), ("W0 pas consécutifs", (0, 1))):
        best = 0.0
        for s in (0.0, 0.25, 0.5, 0.75, 1.0):
            best = max(best, np.abs(xs[b] ** (s + 1j * tgrid) - xs[a] ** (s + 1j * tgrid)).max())
        MSUP.append((n, lab, xs[a], xs[b], best, xs[a] + xs[b]))
# --- canal J : MESURE seulement
rowsJ = {}
for key in KEYS:
    rowsJ[key] = []
    for n in range(2, NMAX + 1):
        i = n - 2
        if not VALID[key][i]: continue
        H = CS[key][i][n - 2]; Yr = DJ[key][i] - DLI[key][i] - DKK[key][i] - H
        Fr = DB[key][i, n - 1]; aft = CS[key][i][-1] - CS[key][i][n - 1]
        rowsJ[key].append((n, Yr, Fr, aft, Yr - Fr - aft))
JT = {}
for N in SCALES:
    for key in KEYS:
        r = np.array([t for t in rowsJ[key] if t[0] <= N])
        if len(r) == 0: JT[(N, key)] = None; continue
        nzF = np.abs(r[:, 2]) > 1e-12
        JT[(N, key)] = dict(cnt=len(r), rY=float(np.sqrt(np.mean(r[:, 1] ** 2))), rF=float(np.sqrt(np.mean(r[:, 2] ** 2))), rA=float(np.sqrt(np.mean(r[:, 3] ** 2))), rR=float(np.sqrt(np.mean(r[:, 4] ** 2))),
                            ratio=(med(np.abs(r[nzF, 3]) / np.abs(r[nzF, 2])) if nzF.any() else float('nan')), ratmax=(float(np.max(np.abs(r[nzF, 3]) / np.abs(r[nzF, 2]))) if nzF.any() else float('nan')))
csv("e189_j_channel_next.csv", ["intervalle", "n", "Y_r", "dF_r_ON_Tn", "dQ_apres_5000", "residu"], [(key, *t) for key in KEYS for t in rowsJ[key]])
for fn in ("e189_admissible.csv", "e189_trivial_intervals.csv"):
    p = os.path.join(DATA, fn)
    if os.path.exists(p): os.remove(p)


# ================================================================ SORTIE
DUR = time.time() - T0
npass = sum(1 for c in CONTROLS if c[1]); nfail = len(CONTROLS) - npass
L = []; P_ = L.append
P_("# E189 — cellules d'étage, attendu du canal J pour le membre suivant, intervalles admissibles\n")
P_(f"Script : `e189_stage_cells_expected_next.py`, durée {DUR:.1f} s. Zéros d'Odlyzko (5000 premiers, tous supposés ON, β = 1/2), `mpmath` + `scipy` (`exp1`). Aucun fichier Lean.\n")
P_("Objets : rang n, φ_n = arctan(T_n/β), u_n = (φ_n + nπ)/T_n (étage k = n), W_n = π/T_n, C_n^- = e^{u_n}, C_n^+ = e^{u_n+W_n}, L_n = li(C^+) − li(C^-), a_n = 1/√(T_n²+1/4). Dans les rapports « L/a » et « L/a² », a désigne a_n (amplitude) ; les bornes de classe utilisent a = u_n, b = u_n + W_n. b_ρ(x) = −2 Re Ei(ρ log x) (convention E188), J = li + Σ_paires b + K, K = −log 2 + ∫_x^∞ dt/(t(t²−1) log t). J évaluée avec la convention du milieu aux sauts.\n")
P_(f"## Contrôles : {npass} PASS, {nfail} FAIL (sur {len(CONTROLS)})\n")
for nm, ok, d in CONTROLS: P_(f"- {'PASS' if ok else 'FAIL'} — {nm} — {d}")
P_("\n## Mesures\n")
P_("### Tâche 1 : cellules d'étage k = n\n")
P_("| N | avant / croisement / après | L/W min, méd, max (↑,↓) | L/a_n min, méd, max (↑,↓) | L/a_n² min, méd, max (↑,↓) | min L/(eW) | max \\|Δb_n\\|/(2 C^{-1/2} L) |\n|---|---|---|---|---|---|---|")
for N in SCALES:
    t = T1[N]; f = lambda k: f"{t[k][0]:.4g}, {t[k][1]:.4g}, {t[k][2]:.4g} ({t[k][3]}↑, {t[k][4]}↓)"
    P_(f"| {N} | {t['cls'][0]} / {t['cls'][1]} / {t['cls'][2]} | {f('L/W')} | {f('L/a_n')} | {f('L/a_n^2')} | {t['Lmin_over_eW']:.4f} | {t['bnd']:.4f} |")
P_("\n(↑, ↓ = nombre d'accroissements, de décroissements entre rangs successifs dans l'échelle ; aucune monotonie supposée.)\n")
P_("Modulation propre Δb_n sur sa cellule d'étage : min, médiane de |.|, max de |.| par échelle : " + " ; ".join(f"N={N}: {T1[N]['db'][0]:.3e}, {T1[N]['db'][1]:.3e}, {T1[N]['db'][2]:.3e}" for N in SCALES) + ". Détail par rang : `data/e189_cells.csv`.\n")
P_("### Tâche 2 : groupes de Tours consécutives\n")
P_("Cellules d'étage de n..n+g−1 (g−1 écarts) : ordonnées et disjointes en u si u_{j+1} ≥ u_j + W_j. Écart (u_{j+1} − u_j − W_j)/W_j.\n")
P_("| g | N | groupes | ordonnés/disjoints | avec chevauchement | écart/W min, méd, max |\n|---|---|---|---|---|---|")
for g in (3, 4):
    for N in SCALES:
        t = T2[(g, N)]; P_(f"| {g} | {N} | {t['tot']} | {t['ordered']} | {t['overlap']} | {t['gmin']:.3f}, {t['gmed']:.3f}, {t['gmax']:.3f} |")
P_(f"\nMesure (non contrôle) : u_(n+1) > u_n sur {UINC[0]}/{NMAX-1} paires successives (u_(n+1) < u_n sur {UINC[1]}) ; u_n n'est pas monotone en n pour n ≤ 300.\n")
P_("\nFenêtres globales non chevauchantes de m événements premiers (p > 3, p ≤ 1e5), aucune identification avec une fenêtre de hauteurs. Somme sur le groupe de Δb ; RMS sur fenêtres et groupes ; médiane de \\|ΣΔb\\|/Δli :\n")
P_("| m | g | N | fenêtres | RMS Δli | RMS ΣΔb | méd \\|ΣΔb\\|/Δli |\n|---|---|---|---|---|---|---|")
for m in (12, 24, 36):
    for g in (3, 4):
        for N in SCALES:
            q = GW[(m, g, N)]; P_(f"| {m} | {g} | {N} | {q[0]} | {q[1]:.4f} | {q[2]:.4f} | {q[3]:.3e} |")
P_("\nFenêtres ancrées en p = plus grand premier ≤ C_n^- (C_n^- ≥ 2 seulement), groupe n..n+g−1 :\n")
P_("| fenêtre | g | N | n valides | RMS ΣΔb | RMS Δli | méd \\|ΣΔb\\|/\\|Δli\\| |\n|---|---|---|---|---|---|---|")
for key in (12, 24, 36):
    for g in (3, 4):
        for N in SCALES:
            if (key, g, N) in T2a:
                q = T2a[(key, g, N)]; P_(f"| {key} | {g} | {N} | {q[0]} | {q[1]:.4f} | {q[2]:.4f} | {q[3]:.3e} |")
            else: P_(f"| {key} | {g} | {N} | 0 | — | — | — (C^- < 2 pour tous les rangs) |")
P_("\n### Tâche 3 : attendu ΔQ = ΔJ − Δli − ΔH − ΔK pour le membre suivant\n")
P_("Vérification du signe de la formule (5000 zéros) : " + "; ".join(f"x={x}: résidu {r:+.2e}" for x, r in zip(xs, res5)) + f". Avec N = 2500 : max |résidu| {np.max(np.abs(res2)):.2e} ; avec le signe opposé : {np.max(np.abs(res5_wrong)):.2e}. Contrôle restreint à x ≤ 500 (les cellules de cette expérience ont C ≤ 18) : pour x = 2000,5 et 10000,5 la résolution 2πx/T_5000 dépasse l'espacement des sauts de J, le résidu y est une mesure (non un contrôle). Tolérance 0,05 inchangée.\n")
P_("Cellule propre [C_n^-, C_n^+] : ΔJ ≠ 0 seulement si une puissance de premier tombe dans la cellule (largeur en x : C·W, très petite) ; J est constante (nulle) sur x < 2. ΔH = Σ_{j<n} Δb_j (historique ON), après = Σ_{n<j≤5000} Δb_j, queue 2500/5000 = Σ_{2500<j≤5000} Δb_j. résidu = ΔQ − Δb_n − après = ΔJ − (formule complète à 5000 zéros) = queue au-delà de 5000 (non calculée).\n")
P_("| intervalle | N | intervalles | ΔJ≠0 | RMS ΔQ | RMS Δb_n | RMS (ΔQ − Δb_n) | RMS après | RMS queue 2500→5000 | RMS résidu | RMS Δli | RMS ΔH | méd \\|ΔQ−Δb_n\\|/\\|après\\| |\n|---|---|---|---|---|---|---|---|---|---|---|---|---|")
for N in SCALES:
    for key in KEYS:
        q = T3[("sc", N)][key]
        if q is None: P_(f"| {key} | {N} | 0 | — | cellule/fenêtre sous 2 pour tous les rangs |"); continue
        P_(f"| {key} | {N} | {q['cnt']} | {q['nJ']} | {q['rQ']:.4e} | {q['rb']:.4e} | {q['rd']:.4e} | {q['raft']:.4e} | {q['rtail']:.2e} | {q['rres']:.2e} | {q['rli']:.4e} | {q['rH']:.4e} | {q['medratio']:.3f} |")
n_below = int((CP[:NMAX] < 2).sum()); n_c2 = int((CM[:NMAX] >= 2).sum())
P_(f"\nCellules entièrement sous 2 (J constante, ΔJ = 0 exactement) : {n_below}/300 ; rangs avec C_n^- ≥ 2 (fenêtres ancrées possibles) : {n_c2}/300 ; rangs ≤ 15 / ≤ 100 avec C^- ≥ 2 : {int((CM[:15]>=2).sum())} / {int((CM[:100]>=2).sum())}. Détail : `data/e189_expected_next.csv`.\n")
P_("### Tâche 4 : prédicteur lié avec seuil démontré (remplace l'ancien balayage à β = 1/2 fixé)\n")
P_("Cadre. Membre engagé = rang n−1, ON, historique j ≤ n−1 tout ON ; inconnue = la fibre suivante (rang n), candidat (β, T, m = 1) avec T ∈ ]T_{n−1}, T_{n−1}+10] (pas 0,01 ; l'historique ne donne AUCUNE borne supérieure sur T_n, 10 est une plage de travail), β ∈ {0,05, 0,075, …, 0,475} ∪ {0,5} (19 valeurs ; m = 1 seulement). Canal lissé (seul canal à représentation démontrée en Lean, `smoothedRemainder_eq_tsum_residueTerm`), reste NON normalisé R(x) = S(x) − fond(x). Contribution d'une fibre c̃(ρ;x) = −2 Re(x^ρ/(ρ(ρ+1))) ; fibre hors ligne F(β,T;x) = c̃(β+iT) + c̃(1−β+iT) (miroir inclus), fibre ON F = c̃(1/2+iT). Attendu depuis l'historique seul Y(x) = R(x) − Σ_{j≤n−1} c̃(1/2+iT_j ; x) = F(x) + Q_T(x) (identité démontrée `expected_next_fiber`), Q_T = tous les membres au-dessus de la hauteur du candidat.\n")
P_("Seuil DÉMONTRÉ (historique seul). `followingSum_norm_le_budget_linear` : |Q_T(x)| ≤ budget(T)·x, budget(T) = Σ_{γ>T} 2m/|ρ(ρ+1)| ≤ 2Σ γ⁻² ≤ S_up(T) := 4∫_T^∞ N_up(t) t⁻³ dt, avec N_up la majoration de Rosser (1941, certificat EXTERNE, non compilé, comme en E174) N_up(t) = (t/2π)log(t/2πe) + 7/8 + 0,137 log t + 0,443 log log t + 1,588. Seuil τ_cert(T,x) = S_up(T)·x : il dépend de la hauteur du candidat, jamais d'un zéro futur. Les zéros futurs (jusqu'à 5000) ne servent qu'à la VALIDATION après construction (Q_mesuré, budget mesuré, couverture). Critère : un couple lié (β,T) est admissible sur un ensemble de points si |Y(x) − F(β,T;x)| ≤ τ_cert(T,x) en CHAQUE point.\n")
P_(f"Fenêtres communes tirées de l'historique : W0 = cellule d'étage k = n−1 du membre engagé, x ∈ [C⁻, C⁺] (5 points : extrémités + 3 intérieurs) ; W12, W24, W36 = les premiers p₀, …, p₀+m-ième premier (m = 12, 24, 36 événements ; m+1 points) avec p₀ = plus grand premier ≤ C⁻_{{n−1}} si C⁻_{{n−1}} ≥ 2, sinon p₀ = 2 (cas des rangs n pour lesquels C⁻_{{n−1}} < 2 : {anch_low}/299). Configurations emboîtées K0 = {{W0}} (5 points), K1 = K0 ∪ W12 (18), K2 = K1 ∪ W24 (30), K3 = K2 ∪ W36 (42). Les trois fenêtres de premiers partagent leur ancre, elles sont emboîtées en points.\n")
P_("Domaine de l'inversion tangentielle (correction de rédaction). Pour un couple lié, C⁻(β,T) = exp((arctan(T/β) + nπ)/T), C⁺ = C⁻ e^{π/T}, et en sens inverse T = π/log(C⁺/C⁻), β = T·cot θ = T/tan θ avec θ = T log C⁻ − nπ. Cette formule est singulière aux ZÉROS de tan (θ ≡ 0 mod π, sin θ = 0) ; aux PÔLES de tan (cos θ = 0, θ ≡ π/2) elle donne β = 0, exclu puisque β > 0. Domaine : T > 0, 0 < β < 1, C⁺ > C⁻ ; pour 0 < β < 1 la phase θ mod π est dans ]arctan T, π/2[ (contrôle ci-dessus sur toutes les paires admissibles). Aucune « boîte » (rectangle de combinaisons indépendantes de C⁻, C⁺) n'est utilisée : les intervalles de contacts sont dérivés des seules paires liées admissibles, avec leurs composantes.\n")
P_(f"Plage : {sum(1 for n in ranks if ZS[n-1]-ZS[n-2] > 10)} rang(s) avec T_n − T_(n−1) > 10 sur 299.\n")
P_("#### Couverture et tailles de l'ensemble lié admissible (β non fixé)\n")
P_("Couverture = (1/2, point de grille le plus proche de T_n) admissible ; « exacte » = critère évalué en (1/2, T_n) exact. Largeur T : médiane (min, max) de max T − min T sur les T admissibles ; mesure = nombre de T distincts × 0,01 ; largeur β = max β − min β admissibles ; largeur log C⁻ = max u − min u sur les paires admissibles ; réduction = rapport des nombres de paires admissibles à la configuration précédente ; troncature = max_x |Q_mesuré|/τ_cert(T_n,x) ; nécessaire/τ = max_x |Y − F(1/2,T_n)|/τ_cert(T_n,x).\n")
P_("| N | config | rangs | paires admissibles méd. (sur 19000) | couverture grille | couverture exacte | largeur T méd. (min, max) | mesure T méd. | largeur β méd. | largeur log C⁻ méd. | réduction méd. | troncature méd. | nécessaire/τ méd. | τ/nécessaire méd. |\n|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
for N in SCALES:
    rk = [n for n in ranks if n <= N]
    for c in CFG:
        g = lambda k: np.array([R4[n]["rec"][c][k] for n in rk], float)
        sp = g("Tspan"); red = g("red"); nd = g("need")
        P_(f"| {N} | {c} | {len(rk)} | {med(g('cnt')):.0f} | {int(g('cov_grid').sum())}/{len(rk)} | {int(g('cov_exact').sum())}/{len(rk)} | {np.nanmedian(sp):.2f} ({np.nanmin(sp):.2f}, {np.nanmax(sp):.2f}) | {med(g('Tmeas')):.2f} | {np.nanmedian(g('bmax')-g('bmin')):.3f} | {np.nanmedian(g('lw')):.3e} | {(np.nanmedian(red) if c != 'K0' else float('nan')):.4f} | {med(g('trunc')):.3e} | {med(nd):.3e} | {med(1/nd):.1f} |")
P_("\nIntervalles de contacts de la fibre suivante, dérivés des paires admissibles seules (K3 ; médianes sur les rangs de l'échelle ; C⁻ et C⁺ en valeur de x) :\n")
P_("| N | C⁻ min méd. | C⁻ max méd. | C⁺ min méd. | C⁺ max méd. | β min méd. | β max méd. | T min − T_(n−1) méd. | T max − T_(n−1) méd. |\n|---|---|---|---|---|---|---|---|---|")
for N in SCALES:
    rk = [n for n in ranks if n <= N]; g = lambda k: np.array([R4[n]["rec"]["K3"][k] for n in rk], float)
    dT0 = np.array([R4[n]["rec"]["K3"]["Tmin"] - ZS[n - 2] for n in rk]); dT1 = np.array([R4[n]["rec"]["K3"]["Tmax"] - ZS[n - 2] for n in rk])
    P_(f"| {N} | {np.nanmedian(g('Cmmin')):.4g} | {np.nanmedian(g('Cmmax')):.4g} | {np.nanmedian(g('Cpmin')):.4g} | {np.nanmedian(g('Cpmax')):.4g} | {np.nanmedian(g('bmin')):.3f} | {np.nanmedian(g('bmax')):.3f} | {np.nanmedian(dT0):.2f} | {np.nanmedian(dT1):.2f} |")
P_("\n#### Contrôle ON séparé (β = 1/2 fixé, mêmes critères et mêmes fenêtres)\n")
P_("| N | config | couverture (grille) | mesure T médiane (min, max) | T min − T_(n−1) méd. | T max − T_(n−1) méd. |\n|---|---|---|---|---|---|")
for N in SCALES:
    rk = [n for n in ranks if n <= N]
    for c in CFG:
        ms = np.array([R4[n]["rec"][c]["on_meas"] for n in rk]); cv = sum(R4[n]["rec"][c]["on_cov"] for n in rk)
        a0 = np.array([R4[n]["rec"][c]["on_Tmin"] - ZS[n - 2] for n in rk]); a1 = np.array([R4[n]["rec"][c]["on_Tmax"] - ZS[n - 2] for n in rk])
        P_(f"| {N} | {c} | {cv}/{len(rk)} | {np.median(ms):.2f} ({ms.min():.2f}, {ms.max():.2f}) | {np.nanmedian(a0):.2f} | {np.nanmedian(a1):.2f} |")
nb = [R4[n]["bud"] / R4[n]["S"] for n in ranks]
P_(f"\nÉcarts entre borne certifiée et réalité. Budget mesuré (5000 zéros) / S_up(T_n) : médiane {med(nb):.3f}, min {min(nb):.3f}, max {max(nb):.3f}. Facteur τ_cert / seuil nécessaire max_x|Y − F(1/2,T_n)|/(S_up x) sur K3 : médiane {med([1/R4[n]['rec']['K3']['need'] for n in ranks]):.1f}. Fraction de la borne utilisée par la queue mesurée max_x |Q_mesuré|/τ_cert : médiane {med([R4[n]['rec']['K3']['trunc'] for n in ranks]):.3e}. La queue au-delà de 5000 (résidu) atteint au plus {max(R4[n]['resid_over_bound'] for n in ranks):.3f} de sa propre borne démontrée S_up(T_5000)·x ; |résidu| max {max(R4[n]['maxabsres'] for n in ranks):.2e}.\n")
P_("Résultat : τ_cert est très supérieur à l'amplitude de la fibre (de l'ordre de 2x^{1/2}/T²), donc l'ensemble admissible est large (voir largeurs ci-dessus) et les fenêtres supplémentaires le réduisent peu. La borne démontrée d'exposant 1 ne localise pas la fibre suivante.\n")
P_(f"Critère conjoint par filtres de différences λ = (−1 en x_a, +1 en x_b), consécutifs sur K3 trié et extrémités de fenêtres, avec M_triv = x_a + x_b (`tail_joint_functional_bound` : |Σλ(Y−F)| ≤ budget·M) : paires (β,T) admissibles ponctuellement mais exclues par un filtre conjoint = {sum(R4[n]['extra_joint'] for n in ranks)} (l'inégalité triangulaire l'implique : avec M_triv le critère conjoint n'exclut rien de plus que le ponctuel). Mesure (PAS un certificat) de M_sup = sup |Σλ x^σ|, σ = s + it, s ∈ {{0, ¼, ½, ¾, 1}}, t ∈ [T_(n−1), T_(n−1)+2000] pas 0,05 (échantillonné, non un sup sur un domaine infini) :\n")
P_("| n | filtre | x_a | x_b | M_sup échantillonné | M_triv | M_sup/M_triv |\n|---|---|---|---|---|---|---|")
for n_, lab, xa, xb, ms_, mt in MSUP: P_(f"| {n_} | {lab} | {xa:.4g} | {xb:.4g} | {ms_:.4g} | {mt:.4g} | {ms_/mt:.4f} |")
P_("\nAvec une borne d'exposant 1 et sans contrôle des hauteurs de la queue, le filtre conjoint ne gagne rien sur le ponctuel : seule une borne sur les hauteurs de la queue ou un exposant inférieur à 1 pourrait changer ce constat.\n")
P_("#### Canal J : mesure, aucun seuil démontré\n")
P_("La formule explicite de J n'est pas en Lean et aucune borne de queue démontrée n'existe dans ce canal : AUCUN prédicteur certifié, aucun balayage d'admissibilité avec seuils mesurés. Sur les fenêtres W0/W12/W24/W36 du membre engagé (rang n−1, mêmes ancrages que la Tâche 3), incréments entre extrémités : Y_r = ΔJ − Δli − ΔK − ΔH_r (ΔH_r = historique j ≤ n−1), ΔF_r = Δb_n (fibre ON en T_n), ΔQ_après,r = Σ_{n<j≤5000} Δb_j, résidu = Y_r − ΔF_r − ΔQ_après,r (queue au-delà de 5000 et résolution de J). Toutes les valeurs : mesure, aucun seuil démontré.\n")
P_("| N | fenêtre | rangs | RMS Y_r | RMS ΔF_r | RMS ΔQ_après | méd. \\|ΔQ_après\\|/\\|ΔF_r\\| | max | RMS résidu |\n|---|---|---|---|---|---|---|---|---|")
for N in SCALES:
    for key in KEYS:
        q = JT[(N, key)]
        if q is None: P_(f"| {N} | {key} | 0 | — | — | — | — | — | — |"); continue
        P_(f"| {N} | {key} | {q['cnt']} | {q['rY']:.3e} | {q['rF']:.3e} | {q['rA']:.3e} | {q['ratio']:.3f} | {q['ratmax']:.3g} | {q['rR']:.2e} |")
P_("\nDétail : `data/e189_j_channel_next.csv` ; prédicteur lié : `data/e189_linked_predictor.csv`.\n")
P_("## Portée\n")
P_("Observations sur un nombre fini (≤ 5000) de zéros publiés d'Odlyzko, supposés ON ; ce ne sont pas des dérivations et rien n'en est déduit sur RH. Les identités et bornes de cellule (Tâche 1) sont des vérifications numériques d'énoncés démontrés. Le seuil de la Tâche 4 est la borne d'exposant 1 de Lean (`followingSum_norm_le_budget_linear`) combinée à la majoration de comptage de Rosser (externe, non compilée) ; il ne lit aucun zéro futur, qui n'interviennent que pour la validation. L'inégalité exacte manquante est une borne démontrée de la queue plus fine que budget·x (exposant inférieur à 1, ou contrôle des hauteurs de la queue). Note de portée : `followingBudget → 0` est une limite dans la hauteur de coupure ; pour une coupure fixée au zéro suivant, budget·x reste d'exposant 1 en x et n'est pas une borne en √x. La formule explicite de J n'est pas formalisée ; les nombres du canal J sont des mesures. Le candidat est restreint à m = 1 et à T ∈ ]T_(n−1), T_(n−1)+10]. Aucun fichier Lean n'est modifié.")

open(os.path.join(HERE, "e189_stage_cells_expected_next_output.md"), "w").write("\n".join(L) + "\n")
print(f"\nPASS {npass} FAIL {nfail}  durée totale {DUR:.1f} s")
