# -*- coding: utf-8 -*-
"""E190 : couche grammaticale finie (transitions AA/AB/BA/BB, magnitudes, ordre) lue sur des fenetres de 12/24/36 evenements
ancrees par l'historique, filtres lineaires construits depuis historique + evenements SEULS, contrainte certifiee
|sum lambda_r (Y - F_cand)(x_r)| <= S_up(T_top) * M_triv(lambda). Zeros publies d'Odlyzko (<= 5000), observations ; aucun fichier Lean.
Deterministe ; aucun modele statistique. Voir e190_finite_grammar_layer_output.md."""
import time, os, sys
import numpy as np, mpmath as mp
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.integrate import quad
T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, "data")
ZS = np.loadtxt(os.path.join(DATA, "odlyzko_zeros1_first5000.txt"))[:5000]
NZ = len(ZS); PI = np.pi; BETA = 0.5
SCALES = (15, 100, 300); NMAX = 300; MS = (12, 24, 36); NPTS = 37; GS = (1, 3, 4)
EPS_HYP = 0.5
CONTROLS = []
def check(name, ok, detail=""):
    CONTROLS.append((name, bool(ok), detail)); print(("PASS " if ok else "FAIL ") + name + " | " + detail, flush=True)
def csvw(name, header, rows):
    with open(os.path.join(DATA, name), "w") as f:
        f.write(",".join(header) + "\n")
        for r in rows: f.write(",".join(str(v) for v in r) + "\n")
def med(x):
    x = np.asarray(x, float); x = x[np.isfinite(x)]
    return float(np.median(x)) if len(x) else float("nan")
GLX, GLW = np.polynomial.legendre.leggauss(32)
def gl(f, a, b):
    a = np.atleast_1d(a).astype(float); b = np.atleast_1d(b).astype(float)
    m = 0.5 * (a + b)[:, None]; h = 0.5 * (b - a)[:, None]
    return (f(m + h * GLX[None, :]) * GLW[None, :] * h).sum(axis=1)
def sieve(n):
    s = np.ones(n + 1, bool); s[:2] = False
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0]
PR = sieve(200000)
# ---- indices de cellule (E189) : p0 = plus grand premier <= C^-_{n-1}
n_ = np.arange(1, NZ + 1)
phi = np.arctan(ZS / BETA); U = (phi + n_ * PI) / ZS; CM = np.exp(U)
# ---- seuil certifie (E189, Tache 4) : S_up(T) = 4 int_T^inf N_up t^-3 dt (Rosser 1941, EXTERNE)
def N_up(t): return t / (2 * PI) * np.log(t / (2 * PI * np.e)) + 7 / 8 + 0.137 * np.log(t) + 0.443 * np.log(np.log(t)) + 1.588
f_int = lambda t: N_up(t) / t ** 3
TG0, TG1, HG = 13.0, 700.0, 0.005
tg = np.arange(TG0, TG1 + HG / 2, HG); fg = f_int(tg)
seg = (fg[1:] + fg[:-1]) / 2 * HG
tail_inf = quad(f_int, TG1, np.inf, limit=200)[0]
cum_to_end = np.concatenate([np.cumsum(seg[::-1])[::-1], [0.0]]) + tail_inf
def S_up(T): return 4 * np.interp(T, tg, cum_to_end)
def S_up_exact(T): return 4 * quad(f_int, T, np.inf, limit=200)[0]
errS = max(abs(S_up(t) - S_up_exact(t)) / S_up_exact(t) for t in (14.2, 30.0, 100.3, 250.0, 407.0))
check("S_up(T) interpole (trapeze 0,005 + queue quad) contre quad direct", errS < 1e-6, f"err rel max {errS:.1e} ; S_up(14,13)={S_up(14.13):.4e}, S_up(100)={S_up(100.0):.4e}, S_up(400)={S_up(400.0):.4e}")
S5000 = S_up_exact(ZS[-1])
# ---- arithmetique : R_smooth non normalise (E189)
LAMX = 3000; LAM = np.zeros(LAMX + 1)
for p in PR[PR <= LAMX]:
    q = int(p)
    while q <= LAMX: LAM[q] = np.log(p); q *= int(p)
LOG2PI = np.log(2 * PI); ZP_M1 = 1 / 12 - 0.2487544770337842; LD_M1 = ZP_M1 / (-1 / 12)
def R_smooth(x):
    x = float(x); n = np.arange(1, int(np.ceil(x)))
    S = float(np.sum(LAM[n] * (1 - n / x)))
    triv = sum(-x ** (-2 * k) / (2 * k * (2 * k - 1)) for k in range(1, 60))
    return S - (x / 2 - LOG2PI + LD_M1 / x + triv)
_RC = {}
def Rs(x):
    if x not in _RC: _RC[x] = R_smooth(x)
    return _RC[x]
def ct(rho, x): return -2 * (np.exp(rho * np.log(x)) / (rho * (rho + 1))).real
RH5 = BETA + 1j * ZS
prm = PR[PR <= 3000].astype(float)
DT = 0.01; TOFF = DT * np.arange(1, 1001)
BETAS = np.concatenate([np.arange(0.05, 0.4751, 0.025), [0.5]]); NB_ = len(BETAS); IB_ON = NB_ - 1
def Fcand(beta, T, xs):
    lx = np.log(xs)
    def one(bt):
        rho = bt + 1j * T
        return -2 * (np.exp(bt * lx + 1j * T * lx) / (rho * (rho + 1))).real
    return one(beta) + np.where(beta < 0.5 - 1e-12, one(1 - beta), 0.0)

# ================================================================ grammaire des fenetres (cache par indice de depart k)
st_ = lambda p: 'A' if int(p) % 6 == 5 else 'B'
mp.mp.dps = 30
_GC = {}
def li_(x): return float(mp.li(mp.mpf(float(x))))
def window_info(k):
    if k in _GC: return _GC[k]
    P = prm[k:k + NPTS]; ev = []
    for r in range(NPTS - 1):
        p, q = P[r], P[r + 1]; g = int(q - p)
        valid = p > 3
        tp = st_(p) + st_(q) if valid else "X"
        ev.append(dict(p=p, q=q, gap=g, a=g % 6, M=g // 6, L=float(np.log(q / p)), t=tp, valid=valid))
    # filtres
    filt = []
    for i in range(NPTS):
        v = np.zeros(NPTS); v[i] = 1; filt.append(("pw", 0, f"pt{i}", v))
    for m in MS:
        v = np.zeros(NPTS); v[m] += 1; v[0] -= 1; filt.append(("1", m, "global", v))
        for t in ("AA", "AB", "BA", "BB"):
            v = np.zeros(NPTS); c = 0
            for r in range(m):
                if ev[r]["t"] == t: v[r + 1] += 1; v[r] -= 1; c += 1
            if c: filt.append(("2", m, t, v))
            vw = np.zeros(NPTS)
            for r in range(m):
                if ev[r]["t"] == t: vw[r + 1] += ev[r]["M"]; vw[r] -= ev[r]["M"]
            if np.any(vw != 0): filt.append(("3", m, t + "|w", vw))
            for b in range(4):
                vb = np.zeros(NPTS); cb = 0
                for r in range(m):
                    if ev[r]["t"] == t and min(ev[r]["M"], 3) == b: vb[r + 1] += 1; vb[r] -= 1; cb += 1
                if cb: filt.append(("3", m, f"{t}|M{b}" if b < 3 else f"{t}|M3+", vb))
        for kk in range(1, m + 1):
            v = np.zeros(NPTS); v[kk] += 1; v[0] -= 1; filt.append(("4", m, f"prefix{kk}", v))
    reading = np.array([f[0] for f in filt]); fm = np.array([f[1] for f in filt]); names = [f[2] for f in filt]
    L = np.array([f[3] for f in filt])
    _GC[k] = dict(P=P, ev=ev, reading=reading, fm=fm, names=names, L=L)
    return _GC[k]

# ---- controles de grammaire pure par fenetre (cache par k)
GRAM_OK = {}; GRAM_FAIL = []
def gram_check(k, m):
    w = window_info(k); ev = w["ev"][:m]; P = w["P"]
    val = [e for e in ev if e["valid"]]
    cnt = {t: sum(1 for e in val if e["t"] == t) for t in ("AA", "BB", "AB", "BA")}
    lock = abs(cnt["AB"] - cnt["BA"]) <= 1
    chg = [e["t"] for e in val if e["t"] in ("AB", "BA")]
    alt = all(chg[i] != chg[i + 1] for i in range(len(chg) - 1))
    gapex = all(e["gap"] == 6 * e["M"] + e["a"] and e["a"] in (0, 2, 4) and ((e["a"] == 0) == (e["t"] in ("AA", "BB"))) and ((e["a"] == 2) == (e["t"] == "AB")) and ((e["a"] == 4) == (e["t"] == "BA")) for e in val)
    sumL = abs(sum(e["L"] for e in ev) - np.log(P[m] / P[0])) < 1e-12
    dli = gl(lambda u: np.exp(u) / u, np.log([e["p"] for e in ev]), np.log([e["q"] for e in ev])).sum()
    sumli = abs(dli - (li_(P[m]) - li_(P[0]))) < 1e-9
    return dict(cnt=cnt, lock=lock, alt=alt, gapex=gapex, sumL=sumL, sumli=sumli, ok=lock and alt and gapex and sumL and sumli, nvalid=len(val))

# ================================================================ boucle principale
print("== boucle principale", flush=True)
rows_chan = []; rows_adm = []; rows_rup = []
DVALS = (0.05, 0.1, 0.2, 0.3, 0.45)
XDENSE = np.exp(np.linspace(0, 14, 3000))
ctl = dict(ident=True, ident_event=True, tau=True, tri_extra=0, tri_extra5=0, mneed=True, cover=True, kappa=True, env=True, theta=True, gram=True,
           ident_g={}, theta_err=0.0, maxresid=0.0, maxres_ratio=0.0, maxQ_over_tau=0.0, mneed_max=0.0, cover_fail=[], kappa_fail=[], nwin=0, nfilt=0, tri_extra5a_excl=0)
INT = []
anch_low = 0
adm_store = {}      # (n) -> dict(reading -> (count, span))
for n in range(2, NMAX + 1):
    lo = CM[n - 2]
    if lo >= 2: k = int(np.searchsorted(prm, lo, 'right') - 1)
    else: k = 0; anch_low += 1
    w = window_info(k); P = w["P"]; xs = P
    for m in MS:
        Lr = np.array([e["L"] for e in w["ev"][:m]]); lg = np.log(P[m] / P[0])
        for j in range(4):
            Tj = ZS[n - 1 + j]; err = abs((Tj * Lr).sum() - Tj * lg) / (Tj * lg)
            ctl["theta_err"] = max(ctl["theta_err"], err)
        for bt in BETAS: ctl["theta_err"] = max(ctl["theta_err"], abs(((bt - 0.5) * Lr).sum() - (bt - 0.5) * lg))
        ctl["theta"] &= ctl["theta_err"] < 1e-12
        gc = gram_check(k, m)
        ctl["nwin"] += 1
        if not gc["ok"]: ctl["gram"] = False; GRAM_FAIL.append((n, m, gc))
    Lmat = w["L"]; nf = len(w["names"]); reading = w["reading"]; fm = w["fm"]
    Mtriv = np.abs(Lmat) @ xs
    Hh = ct(RH5[:n - 1, None], xs[None, :]).sum(axis=0)
    Y = np.array([Rs(float(x)) for x in xs]) - Hh
    Cm = ct(RH5[:, None], xs[None, :])
    QG = {g: Cm[n - 1 + g:].sum(axis=0) for g in GS}; FG = {g: Cm[n - 1:n - 1 + g].sum(axis=0) for g in GS}
    TN = ZS[n - 1]; Ttop = {g: ZS[n - 2 + g] for g in GS}
    resid = Y - FG[1] - QG[1]
    for g in GS:
        r_g = Y - FG[g] - QG[g]
        ctl["ident_g"][g] = max(ctl["ident_g"].get(g, 0.0), float(np.max(np.abs(r_g) / (S5000 * xs))))
        ctl["tau"] &= bool(np.all(np.abs(QG[g]) <= S_up(Ttop[g]) * xs))
        ctl["maxQ_over_tau"] = max(ctl["maxQ_over_tau"], float(np.max(np.abs(QG[g]) / (S_up(Ttop[g]) * xs))))
    ctl["ident"] &= bool(np.all(np.abs(resid) <= S5000 * xs)); ctl["maxresid"] = max(ctl["maxresid"], float(np.max(np.abs(resid))))
    ctl["ident_event"] &= bool(np.all(np.abs(np.diff(resid)) <= S5000 * (xs[1:] + xs[:-1])))   # Y_r = dF_r + dQ_r + d(resid)
    # enveloppe |c~| <= 2 sqrt(x)/(|rho||rho+1|) pour chaque membre (controle de l'enveloppe)
    envm = 2 * np.sqrt(xs)[None, :] / np.abs(RH5 * (RH5 + 1))[:n + 3, None]
    ctl["env"] &= bool(np.all(np.abs(Cm[:n + 3]) <= envm * (1 + 1e-12)))
    # ---------- filtres : M_need, rho, signal
    lamQ = {g: Lmat @ QG[g] for g in GS}; lamF = {g: Lmat @ FG[g] for g in GS}
    for g in GS:
        Mneed = np.abs(lamQ[g]) / S_up(Ttop[g]); rho = Mneed / Mtriv
        ctl["mneed"] &= bool(np.all(Mneed <= Mtriv * (1 + 1e-12))); ctl["mneed_max"] = max(ctl["mneed_max"], float(rho.max()))
        for f in range(nf):
            if reading[f] == "pw": continue
            rows_chan.append((n, g, int(fm[f]), reading[f], w["names"][f], f"{Mneed[f]:.6e}", f"{Mtriv[f]:.6e}", f"{rho[f]:.6e}", f"{abs(lamF[g][f]):.6e}", f"{lamQ[g][f]:.6e}"))
    ctl["nfilt"] += nf
    # ---------- candidat vrai (exact) : couverture sous toutes les lectures
    lamD_true = lamQ[1] + Lmat @ resid
    cov = np.abs(lamD_true) <= S_up(TN) * Mtriv
    if not bool(np.all(cov)): ctl["cover"] = False; ctl["cover_fail"].append(n)
    # ---------- grille liee
    Tc = ZS[n - 2] + TOFF; Sc = S_up(Tc)
    Fg = Fcand(BETAS[:, None, None], Tc[None, :, None], xs[None, None, :])
    D = (Y[None, None, :] - Fg).reshape(-1, NPTS)
    lamD = (D @ Lmat.T).reshape(NB_, len(Tc), nf)
    bound = Sc[None, :, None] * Mtriv[None, None, :]
    ok = np.abs(lamD) <= bound
    def sel(rd, m=None):
        mk = (reading == rd) if m is None else (reading == rd) & (fm == m)
        return np.nonzero(mk)[0]
    pwi = sel("pw"); pw = {m: ok[:, :, pwi[:m + 1]].all(axis=2) for m in MS}
    R = {}
    for m in MS:
        R[("1", m)] = pw[m] & ok[:, :, sel("1", m)].all(axis=2)
        R[("2", m)] = pw[m] & ok[:, :, sel("2", m)].all(axis=2)
        R[("3", m)] = pw[m] & ok[:, :, sel("3", m)].all(axis=2)
        R[("4", m)] = pw[m] & ok[:, :, sel("4", m)].all(axis=2)
        ctl["tri_extra"] += int((pw[m] & ~R[("1", m)]).sum() + (pw[m] & ~R[("2", m)]).sum() + (pw[m] & ~R[("3", m)]).sum() + (pw[m] & ~R[("4", m)]).sum())
    allf = np.nonzero(reading != "pw")[0]
    fall = ok[:, :, allf].all(axis=2)
    R[("5a", "all")] = pw[12] & fall; R[("5b", "all")] = pw[36] & fall
    ctl["tri_extra5"] += int((pw[36] & ~fall).sum())
    ctl["tri_extra5a_excl"] += int((pw[12] & ~R[("5a", "all")]).sum())
    # ---------- ensemble HYPOTHETIQUE : borne S_up(Tc) * M_need(1+eps) (oracle sur le complement vrai, NON un certificat)
    Mneed1 = np.abs(lamQ[1]) / S_up(TN)
    boundH = (1 + EPS_HYP) * Sc[None, :, None] * Mneed1[None, None, :]
    okh = np.abs(lamD) <= boundH
    pwh = {m: okh[:, :, pwi[:m + 1]].all(axis=2) for m in MS}
    RH = {}
    base = pwh[12] & okh[:, :, sel("1", 12)].all(axis=2); RH["1"] = base
    base = base & okh[:, :, sel("2", 12)].all(axis=2); RH["2"] = base
    base = base & okh[:, :, sel("3", 12)].all(axis=2); RH["3"] = base
    base = base & okh[:, :, sel("4", 12)].all(axis=2); RH["4"] = base
    RH["5"] = pwh[36] & okh[:, :, allf].all(axis=2)
    cov_h = {kk: bool(np.all(np.abs(lamD_true[np.nonzero(np.isin(reading, ["pw"]) | True)[0]]) <= (1 + EPS_HYP) * S_up(TN) * Mneed1)) for kk in ("all",)}
    # couverture hypothetique du vrai candidat par lecture cumulative
    def covh(idx): return bool(np.all(np.abs(lamD_true[idx]) <= (1 + EPS_HYP) * S_up(TN) * Mneed1[idx]))
    ch = {}
    ch["1"] = covh(np.concatenate([pwi[:13], sel("1", 12)]))
    ch["2"] = covh(np.concatenate([pwi[:13], sel("1", 12), sel("2", 12)]))
    ch["3"] = covh(np.concatenate([pwi[:13], sel("1", 12), sel("2", 12), sel("3", 12)]))
    ch["4"] = covh(np.concatenate([pwi[:13], sel("1", 12), sel("2", 12), sel("3", 12), sel("4", 12)]))
    ch["5"] = covh(np.arange(nf))
    def cs(mask):
        c = int(mask.sum())
        if not c: return c, float("nan")
        Tv = Tc[mask.any(axis=0)]; return c, float(Tv.max() - Tv.min())
    st = {}
    for kk, mask in R.items():
        c, sp = cs(mask); st[kk] = (c, sp)
        rows_adm.append((n, kk[0], kk[1], "demontree", c, f"{sp:.2f}", ""))
    for m in MS:
        c, sp = cs(pw[m]); st[("pw", m)] = (c, sp); rows_adm.append((n, "pw", m, "demontree", c, f"{sp:.2f}", ""))
    for kk, mask in RH.items():
        c, sp = cs(mask); st[("H" + kk, "h")] = (c, sp)
        rows_adm.append((n, kk, "12" if kk != "5" else "12|24|36", "hypothetique", c, f"{sp:.2f}", int(ch[kk])))
    # grille : couverture pour info
    kT = int(round((TN - ZS[n - 2]) / DT)) - 1
    st["gridcov"] = (0 <= kT < 1000) and bool(R[("5b", "all")][IB_ON, kT])
    st["hypcov"] = ch
    adm_store[n] = st
    # ---------- interactions du bande g=3 (m = 12) : interne a la chaine / externe / residu
    if n <= NMAX:
        mj = np.array([Cm[n - 1 + j] for j in range(3)])           # (3,37)
        dm = np.diff(mj[:, :13], axis=1); dFs = dm.sum(axis=0); dQ = np.diff(QG[3][:13])
        E = float(np.sum(dFs ** 2)); own = float(np.sum(dm ** 2)); ext = float(2 * np.sum(dFs * dQ))
        INT.append((n, abs(E - own) / E if E > 0 else np.nan, abs(ext) / E if E > 0 else np.nan, float(np.sum(dQ ** 2)) / E if E > 0 else np.nan,
                    float(np.max(np.abs(FG[3][:13]) / (2 * np.sqrt(xs[:13]) * (1 / np.abs(RH5[n - 1:n + 2] * (RH5[n - 1:n + 2] + 1)))[:, None]).sum(axis=0)))))
    # ---------- ecart de rupture et plancher de courbure
    for m in MS:
        gm = gc_m = None
        x_m = xs[:m + 1]; pE = xs[m]; p0 = xs[0]
        on = ct(0.5 + 1j * TN, x_m)
        tau1 = S_up(TN) * x_m
        for d in DVALS:
            b = 0.5 - d
            G = np.abs(ct(b + 1j * TN, x_m) + ct(1 - b + 1j * TN, x_m) - on)
            rat = G / (2 * tau1); iM = int(np.argmax(rat))
            kap_act = 2 * np.cosh(d * np.log(pE / p0)) - 2; kap_floor = (d * np.log(1 + 3 * m / p0)) ** 2
            if kap_floor > kap_act * (1 + 1e-12): ctl["kappa"] = False; ctl["kappa_fail"].append((n, m, d))
            env = 2 * np.sqrt(pE) / abs((0.5 + 1j * TN) * (1.5 + 1j * TN))
            kneed = 2 * S_up(TN) * pE / env
            Gd = np.abs(ct(b + 1j * TN, XDENSE) + ct(1 - b + 1j * TN, XDENSE) - ct(0.5 + 1j * TN, XDENSE)) / (2 * S_up(TN) * XDENSE)
            rows_rup.append((n, d, m, f"{G[iM]:.6e}", f"{2 * tau1[iM]:.6e}", f"{rat[iM]:.6e}", f"{kap_floor:.6e}", f"{kap_act:.6e}", f"{float((G > 2 * tau1).mean()):.4f}", f"{kneed:.6e}", f"{Gd.max():.6e}"))
    if n % 50 == 0: print(f"   rang {n} : {time.time()-T0:.1f} s", flush=True)

# ================================================================ controles
check("grammaire pure par fenetre (299 rangs x 3 fenetres) : comptages AA/BB/AB/BA, |#AB-#BA|<=1, alternance des changements, g=6M+a, classe<->transition, Sum L_r = log(p_fin/p0), Sum dli = li(p_fin)-li(p0) (mpmath, 1e-9), sur les evenements p>3",
      ctl["gram"], f"{ctl['nwin']} fenetres, {len(GRAM_FAIL)} echecs ; ancres p0<2 (p0=2) : {anch_low} rangs")
check("Sum_r dtheta_{j,r} = T_j log(p_fin/p0) et Sum_r dlogA_{j,r} = (beta_j - 1/2) log(p_fin/p0) (j = membres n..n+3 vrais ; candidats beta = 0,05..0,5), calcules evenement par evenement", ctl["theta"], f"ecart max relatif {ctl['theta_err']:.1e}")
for g in GS:
    check(f"identite Y = F_vrai(g={g}) + Q_mesure + residu : |residu| <= S_up(T_5000) x en tout point", ctl["ident_g"][g] <= 1.0, f"max |residu|/(S_up(T_5000) x) = {ctl['ident_g'][g]:.3f}")
check("identite par evenement Y_r = dF_r + dQ_r + d(residu), |d(residu)| <= S_up(T_5000)(x_r + x_{r+1}) (299 rangs, 36 evenements)", ctl["ident_event"], f"max |residu| = {ctl['maxresid']:.2e}")
check("tau = S_up(T_haut) x >= |Q_mesure| en tout point, g = 1, 3, 4 (T_haut = hauteur du membre de tete de la bande)", ctl["tau"], f"max |Q_mes|/tau = {ctl['maxQ_over_tau']:.3e}")
check("enveloppe |c~(rho;x)| <= 2 sqrt(x)/(|rho||rho+1|) (membres 1..n+3, tous points)", ctl["env"], "")
check("fait triangulaire : aucun candidat passant le critere ponctuel n'est exclu par un filtre des lectures 1, 2, 3, 4 (m = 12, 24, 36) : exclusions supplementaires = 0", ctl["tri_extra"] == 0, f"{ctl['tri_extra']} exclusions supplementaires")
check("fait triangulaire, lecture 5 (12 U 24 U 36) : ponctuel sur la fenetre de 36 points, tous filtres : exclusions supplementaires = 0", ctl["tri_extra5"] == 0, f"{ctl['tri_extra5']} exclusions supplementaires ; (ponctuel sur 13 points seul + filtres des fenetres larges : {ctl['tri_extra5a_excl']} exclusions, car les filtres lisent des points hors des 13)")
check("M_need <= M_triv pour chaque filtre (g = 1, 3, 4)", ctl["mneed"], f"{ctl['nfilt']} filtres x 3 ; rho max = {ctl['mneed_max']:.3f}")
check("couverture du vrai candidat (beta = 1/2, T_n exact) sous TOUTES les lectures (filtres de toutes les fenetres, borne S_up(T_n) M_triv) : 299/299", ctl["cover"], f"echecs : {ctl['cover_fail'][:5]}")
check("kappa_plancher = (d log(1+3m/p0))^2 <= kappa_reel = 2 cosh(d log(p_fin/p0)) - 2 pour toutes les fenetres (5 d, 3 m, 299 rangs)", ctl["kappa"], f"{len(ctl['kappa_fail'])} echecs {ctl['kappa_fail'][:3]}")
print(f"== boucle terminee {time.time()-T0:.1f} s", flush=True)

# ================================================================ agregation
import collections
A = np.array([(int(r[0]), int(r[1]), int(r[2]), r[3], r[4], float(r[5]), float(r[6]), float(r[7]), float(r[8]), float(r[9])) for r in rows_chan], dtype=object)
RN = np.array([r[0] for r in rows_chan]); RG = np.array([r[1] for r in rows_chan]); RM = np.array([r[2] for r in rows_chan])
RR = np.array([r[3] for r in rows_chan]); RNAME = np.array([r[4] for r in rows_chan])
RMNEED = np.array([float(r[5]) for r in rows_chan]); RMTRIV = np.array([float(r[6]) for r in rows_chan]); RRHO = np.array([float(r[7]) for r in rows_chan])
RSIG = np.array([float(r[8]) for r in rows_chan]); RQ = np.array([float(r[9]) for r in rows_chan])
def sel_rows(N, g, m, reading=None, name=None, prefix=None):
    mk = (RN <= N) & (RG == g) & (RM == m)
    if reading is not None: mk &= RR == reading
    if name is not None: mk &= RNAME == name
    if prefix is not None: mk &= np.char.startswith(RNAME.astype(str), prefix)
    return mk
CH4 = ("AA", "AB", "BA", "BB")
H1 = {}
for g in GS:
    for N in SCALES:
        for m in MS:
            H1[(g, N, m, "global")] = med(RRHO[sel_rows(N, g, m, "1", "global")])
            for t in CH4: H1[(g, N, m, t)] = med(RRHO[sel_rows(N, g, m, "2", t)])
            H1[(g, N, m, "prefix")] = med(RRHO[sel_rows(N, g, m, "4")])
            H1[(g, N, m, "magn")] = med(RRHO[sel_rows(N, g, m, "3")])
# H1 : par rang, le rho du canal (moyenne des 4 canaux) < rho global ?
def per_rank_cmp(N, g, m):
    cnt = 0; tot = 0; chm = []
    for n in range(2, N + 1):
        gl_ = RRHO[sel_rows(n, g, m, "1", "global") & (RN == n)]
        cc = RRHO[sel_rows(n, g, m, "2") & (RN == n)]
        if len(gl_) and len(cc): tot += 1; cnt += int(np.median(cc) < gl_[0])
    return cnt, tot
H1cmp = {(N, m): per_rank_cmp(N, 1, m) for N in SCALES for m in MS}
# H2 : prefix vs channels
H2 = {(N, m): (med(RRHO[sel_rows(N, 1, m, "4")]), med(RRHO[sel_rows(N, 1, m, "2")]), med(RRHO[sel_rows(N, 1, m, "1")])) for N in SCALES for m in MS}
# H4 : signal / (S M_triv) et signal / |lam Q|
def sTop(g, n): return S_up(ZS[n - 2 + g])
H4 = {}
for g in GS:
    Sarr = np.array([sTop(g, n) for n in RN])
    s2b = RSIG / (Sarr * RMTRIV); s2q = RSIG / np.maximum(np.abs(RQ), 1e-300)
    for key in ("global",) + CH4:
        rd = "1" if key == "global" else "2"
        mk = (RN <= 300) & (RG == g) & (RM == 12) & (RR == rd) & (RNAME == key)
        H4[(g, key)] = (med(s2b[mk]), med(s2q[mk]), med(RRHO[mk]))
# admissibles
ADM = collections.defaultdict(list)
for n, st in adm_store.items():
    for kk, v in st.items():
        if isinstance(kk, tuple): ADM[kk].append((n, v[0], v[1]))
def adm_med(kk, N):
    L_ = [v for v in ADM[kk] if v[0] <= N]
    return med([v[1] for v in L_]), med([v[2] for v in L_])
ADMS = {}
for N in SCALES:
    for m in MS:
        for rd in ("pw", "1", "2", "3", "4"):
            if (rd, m) in ADM: ADMS[(N, rd, m)] = adm_med((rd, m), N)
    ADMS[(N, "5a", "all")] = adm_med(("5a", "all"), N); ADMS[(N, "5b", "all")] = adm_med(("5b", "all"), N)
    for kk in ("1", "2", "3", "4", "5"): ADMS[(N, "H" + kk, "h")] = adm_med(("H" + kk, "h"), N)
hypcov = {kk: np.mean([adm_store[n]["hypcov"][kk] for n in adm_store]) for kk in ("1", "2", "3", "4", "5")}
gridcov = np.mean([adm_store[n]["gridcov"] for n in adm_store])
# rupture
RU = np.array([(r[0], r[1], r[2], float(r[3]), float(r[4]), float(r[5]), float(r[6]), float(r[7]), float(r[8]), float(r[9]), float(r[10])) for r in rows_rup])
def ru_stat(N, d, m=None):
    mk = (RU[:, 0] <= N) & (np.isclose(RU[:, 1], d)) & ((RU[:, 2] == m) if m else True)
    return dict(med=float(np.median(RU[mk, 5])), mx=float(RU[mk, 5].max()), frac=float(np.mean(RU[mk, 8])), dense=float(RU[mk, 10].max()), kfl=float(np.median(RU[mk, 6] / RU[mk, 9])), kac=float(np.median(RU[mk, 7] / RU[mk, 9])), kne=float(np.median(RU[mk, 9])))
RUS = {(N, d): ru_stat(N, d) for N in SCALES for d in DVALS}
first_hold = [(N, d) for N in SCALES for d in DVALS if RUS[(N, d)]["mx"] > 1 or RUS[(N, d)]["dense"] > 1]

# ================================================================ CSV
csvw("e190_channels.csv", ["n", "g", "m", "reading", "channel", "M_need", "M_triv", "rho", "signal_small_set", "Q_channel"], rows_chan)
csvw("e190_rupture_gap.csv", ["n", "d", "m", "G_max", "2tau", "ratio", "kappa_floor", "kappa_actual", "frac_G_gt_2tau", "kappa_needed", "ratio_dense_sup_x_ge_1"], rows_rup)
csvw("e190_admissible.csv", ["n", "reading", "m", "bound", "count", "T_span", "true_covered_hyp"], rows_adm)

# ================================================================ FIGURES
plt.rcParams.update({"font.size": 9})
# (1) geometrie d'une bande de 3 Tours
nn = 10; kk0 = max(int(np.searchsorted(prm, CM[nn - 2], 'right') - 1), 0) if CM[nn - 2] >= 2 else 0; wi = window_info(kk0); Pw = wi["P"][:13]
fig, ax = plt.subplots(figsize=(7.5, 7.5))
uu = np.linspace(0, np.log(Pw[-1]) * 1.0, 800)
def Gam(rho, u): return np.exp(u * (rho - 0.5)) / rho
cols = ["#1b6ca8", "#2a9d5c", "#8a5cc2"]
for j in range(3):
    rho = 0.5 + 1j * ZS[nn - 1 + j]; z = Gam(rho, uu) * 1e3
    ax.plot(z.real, z.imag, color=cols[j], lw=1.6, label=f"Tour ON, rang {nn + j} (T={ZS[nn - 1 + j]:.2f})")
Tn_ = ZS[nn - 1]; d = 0.2
for sgn, ls, lab in ((-1, "--", f"spirale basse β=0,3 (d=0,2), T={Tn_:.2f}"), (1, ":", "spirale miroir haute β=0,7")):
    rho = 0.5 + sgn * d + 1j * Tn_; z = Gam(rho, uu) * 1e3
    ax.plot(z.real, z.imag, color="#c0392b", lw=1.6, ls=ls, label=lab)
tc = {"AA": "#e67e22", "AB": "#2c3e50", "BA": "#16a085", "BB": "#f1c40f", "X": "#7f8c8d"}
rho = 0.5 + 1j * Tn_
for r, e in enumerate(wi["ev"][:12]):
    z = Gam(rho, np.log(e["p"])) * 1e3
    ax.scatter([z.real], [z.imag], s=46, color=tc[e["t"]], edgecolor="k", zorder=5)
for t in tc: ax.scatter([], [], color=tc[t], edgecolor="k", label=f"point d'échantillon, transition {t}" if t != "X" else "point (p ≤ 3, hors canaux)")
ax.scatter([], [], s=0)
ax.set_aspect("equal"); ax.set_xlabel("Re(x^{ρ−1/2}/ρ) × 10³  (normalisé par √x)"); ax.set_ylabel("Im × 10³")
ax.set_title(f"Fig. 1 — Bande de 3 Tours ON (rangs {nn}–{nn + 2}) et paire basse hypothétique d=0,2,\nnormalisées par √x ; points de la fenêtre de 12 événements (p₀={int(Pw[0])})")
ax.legend(fontsize=7, loc="upper right"); ax.grid(alpha=.3); fig.tight_layout(); fig.savefig(os.path.join(HERE, "e190_fig1_geometrie_bande.png"), dpi=130); plt.close(fig)
# (2) boxplots rho par canal
fig, axs = plt.subplots(1, 3, figsize=(13, 4.6), sharey=True)
for ax, m in zip(axs, MS):
    data = []; labs = []
    for key in ("global",) + CH4:
        rd = "1" if key == "global" else "2"
        data.append(RRHO[sel_rows(300, 1, m, rd, key)]); labs.append(key)
    data.append(RRHO[sel_rows(300, 1, m, "4")]); labs.append("préfixes")
    ax.boxplot(data, tick_labels=labs, showfliers=True, flierprops=dict(markersize=2))
    ax.set_title(f"m = {m}"); ax.set_xlabel("filtre"); ax.grid(alpha=.3)
axs[0].set_ylabel("ρ(λ) = M_besoin / M_triv  (g=1, N=300)")
fig.suptitle("Fig. 2 — Rapport ρ(λ) par canal de transition (global, AA, AB, BA, BB, préfixes)"); fig.tight_layout(); fig.savefig(os.path.join(HERE, "e190_fig2_rho_canaux.png"), dpi=130); plt.close(fig)
# (3) rupture
fig, ax = plt.subplots(figsize=(7.5, 5))
for N, c in zip(SCALES, ("#1b6ca8", "#2a9d5c", "#8a5cc2")):
    ax.plot(DVALS, [RUS[(N, d)]["mx"] for d in DVALS], "o-", color=c, label=f"N={N} : max sur points de fenêtre")
    ax.plot(DVALS, [RUS[(N, d)]["dense"] for d in DVALS], "s--", color=c, alpha=.6, label=f"N={N} : sup sur x ≥ 1 (grille dense)")
ax.axhline(1, color="r", lw=1.2); ax.set_yscale("log"); ax.set_xlabel("d = 1/2 − β"); ax.set_ylabel("G / (2τ),  τ = S_up(T_n) x")
ax.set_title("Fig. 3 — Écart de rupture G/(2τ) contre d (la ligne y = 1 : discernabilité démontrée)"); ax.legend(fontsize=7); ax.grid(alpha=.3, which="both")
fig.tight_layout(); fig.savefig(os.path.join(HERE, "e190_fig3_ecart_rupture.png"), dpi=130); plt.close(fig)
# (4) admissible
fig, axs = plt.subplots(1, 2, figsize=(11, 4.6))
labs = ["1 global", "2 canaux", "3 magnit.", "4 ordre", "5a (13 pts +\nfiltres 12∪24∪36)", "5b (37 pts +\nfiltres)"]
for N, c in zip(SCALES, ("#1b6ca8", "#2a9d5c", "#8a5cc2")):
    spans = [ADMS[(N, rd, 12)][1] for rd in ("1", "2", "3", "4")] + [ADMS[(N, "5a", "all")][1], ADMS[(N, "5b", "all")][1]]
    cnts = [ADMS[(N, rd, 12)][0] for rd in ("1", "2", "3", "4")] + [ADMS[(N, "5a", "all")][0], ADMS[(N, "5b", "all")][0]]
    axs[0].plot(range(6), spans, "o-", color=c, label=f"N={N}"); axs[1].plot(range(6), cnts, "o-", color=c, label=f"N={N}")
for a, yl in zip(axs, ("étendue admissible en T (médiane des rangs)", "nombre de couples (β,T) admissibles (médiane)")):
    a.set_xticks(range(6)); a.set_xticklabels(labs, fontsize=7); a.set_ylabel(yl); a.grid(alpha=.3); a.legend(); a.set_ylim(bottom=0)
fig.suptitle("Fig. 4 — Admissible sous la borne démontrée selon la lecture (m=12 pour 1–4) : plat attendu (inégalité triangulaire)")
fig.tight_layout(); fig.savefig(os.path.join(HERE, "e190_fig4_admissible_lectures.png"), dpi=130); plt.close(fig)

# ================================================================ RAPPORT
dur = time.time() - T0
nP = sum(1 for c in CONTROLS if c[1]); nF = len(CONTROLS) - nP
def f3(x): return "nan" if not np.isfinite(x) else f"{x:.3f}"
def f2e(x): return "nan" if not np.isfinite(x) else f"{x:.2e}"
O = []; P_ = O.append
P_("# E190 — Couche grammaticale finie : transitions, magnitudes, ordre, lus par des filtres linéaires sur fenêtres de 12/24/36 événements"); P_("")
P_(f"Observations sur les zéros publiés d'Odlyzko (≤ 5000), tous ON dans les données ; la méthode ne suppose pas ON l'ensemble étudié. Canal lissé non normalisé (E189 `R_smooth`). Déterministe, aucun modèle statistique. Durée {dur:.1f} s. Aucun fichier Lean. Contrôles : {nP} PASS, {nF} FAIL.")
P_("")
P_("## Cadre")
P_("")
P_("Historique : rangs j ≤ n−1 (ON, acquis). Y = R − H = F + Q (identité démontrée). Complément Q (membres au-dessus du sommet de la bande) : |Q(x)| ≤ τ(x) = S_up(T_haut)·x (borne linéaire Lean + Rosser externe) ; borne conjointe démontrée |Σλ_r Q(x_r)| ≤ S_up(T_haut)·M_triv(λ), M_triv = Σ|λ_r| x_r. Fenêtres ancrées en p₀ = plus grand premier ≤ C⁻_{n−1} (p₀ = 2 si C⁻ < 2 : "
    f"{anch_low} rangs), m = 12, 24, 36 événements, 37 points d'échantillon. Grille de candidats : 19 valeurs de β (miroir inclus pour β < 1/2) × 1000 hauteurs T ∈ ]T_{{n−1}}, T_{{n−1}}+10], pas 0,01. Construction : candidat seul (g = 1), rangs au-dessus dans le complément, borne S_up(T_candidat)·x. Validation : bande vraie de g = 3, 4 membres dans F, T_haut = hauteur du membre de tête (rang n+g−1). Le fait mathématique attendu et vérifié (contrôle) : sous M_triv, toute contrainte de filtre est conséquence de la contrainte ponctuelle (inégalité triangulaire) ; les lectures 2–5 n'excluent donc rien au-delà de la lecture 1 sur les mêmes points.")
P_("")
P_("## Contrôles"); P_("")
for lab, ok, det in CONTROLS: P_(f"- {'PASS' if ok else 'FAIL'} : {lab} — {det}")
P_("")
P_("## Mesures"); P_("")
P_("### ρ(λ) = M_besoin / M_triv par canal (médianes sur les rangs ≤ N ; g = 1)"); P_("")
P_("| N | m | global | AA | AB | BA | BB | magnitudes (tous) | préfixes (tous) |"); P_("|---|---|---|---|---|---|---|---|---|")
for N in SCALES:
    for m in MS:
        P_(f"| {N} | {m} | {f2e(H1[(1,N,m,'global')])} | " + " | ".join(f2e(H1[(1, N, m, t)]) for t in CH4) + f" | {f2e(H1[(1,N,m,'magn')])} | {f2e(H1[(1,N,m,'prefix')])} |")
P_(""); P_("Mêmes médianes pour g = 3 et g = 4 (N = 300, m = 12) :"); P_("")
P_("| g | global | AA | AB | BA | BB | préfixes |"); P_("|---|---|---|---|---|---|---|")
for g in (3, 4): P_(f"| {g} | {f2e(H1[(g,300,12,'global')])} | " + " | ".join(f2e(H1[(g, 300, 12, t)]) for t in CH4) + f" | {f2e(H1[(g,300,12,'prefix')])} |")
P_(""); P_("Comparaison par rang (médiane des quatre canaux < ρ global ?) : " + " ; ".join(f"N={N}, m={m} : {H1cmp[(N,m)][0]}/{H1cmp[(N,m)][1]}" for N in SCALES for m in MS))
P_(""); P_("### Signal de la petite bande contre borne et contre complément (N = 300, m = 12, fenêtre de 12 événements)"); P_("")
P_("| g | canal | |λΔF_vrai|/(S_up M_triv) | |λΔF_vrai|/|λQ_vrai| | ρ |"); P_("|---|---|---|---|---|")
for g in GS:
    for key in ("global",) + CH4: P_(f"| {g} | {key} | {f2e(H4[(g,key)][0])} | {f2e(H4[(g,key)][1])} | {f2e(H4[(g,key)][2])} |")
IA = np.array(INT, float)
P_(""); P_(f"Interactions de la bande g = 3 sur 12 événements (médianes, 299 rangs) : part interne à la chaîne |Σ_{{j≠k}}ΔF_jΔF_k|/Σ(ΔF)² = {f3(med(IA[:,1]))} ; terme externe |2ΣΔFΔQ|/Σ(ΔF)² = {f3(med(IA[:,2]))} ; énergie du complément Σ(ΔQ)²/Σ(ΔF)² = {f3(med(IA[:,3]))} ; max_x |F|/enveloppe (somme des enveloppes 2√x/(|ρ||ρ+1|)) médian = {f3(med(IA[:,4]))}.")
P_(""); P_("### Ensembles admissibles (médiane des rangs ≤ N : nombre de couples ; étendue en T)"); P_("")
P_("| N | ponctuel 12 | lect. 1 (12) | lect. 2 (12) | lect. 3 (12) | lect. 4 (12) | ponctuel 36 | lect. 5a | lect. 5b |"); P_("|---|---|---|---|---|---|---|---|---|")
def cell(v): return f"{v[0]:.0f} ; {f2e(v[1]) if not np.isfinite(v[1]) else f'{v[1]:.2f}'}"
for N in SCALES:
    P_(f"| {N} | {cell(ADMS[(N,'pw',12)])} | " + " | ".join(cell(ADMS[(N, rd, 12)]) for rd in ("1", "2", "3", "4")) + f" | {cell(ADMS[(N,'pw',36)])} | {cell(ADMS[(N,'5a','all')])} | {cell(ADMS[(N,'5b','all')])} |")
P_(""); P_("Lectures 1–4 pour m = 24 et 36 (nombre ; étendue) :"); P_("")
P_("| N | m | ponctuel | lect. 1 | lect. 2 | lect. 3 | lect. 4 |"); P_("|---|---|---|---|---|---|---|")
for N in SCALES:
    for m in (24, 36): P_(f"| {N} | {m} | " + " | ".join(cell(ADMS[(N, rd, m)]) for rd in ("pw", "1", "2", "3", "4")) + " |")
P_(""); P_(f"HYPOTHÉTIQUE (borne S_up(T)·M_besoin·(1+ε), ε = {EPS_HYP}, M_besoin lu sur le complément VRAI : un oracle, NON un certificat), lectures cumulatives (1 : points + global ; 2 : + canaux ; 3 : + magnitudes ; 4 : + préfixes, m = 12 ; 5 : toutes fenêtres) :"); P_("")
P_("| N | 1 | 2 | 3 | 4 | 5 |"); P_("|---|---|---|---|---|---|")
for N in SCALES: P_(f"| {N} | " + " | ".join(cell(ADMS[(N, 'H' + kk, 'h')]) for kk in "12345") + " |")
P_(""); P_("Couverture hypothétique du vrai candidat (fraction de rangs) : " + " ; ".join(f"lecture {kk} : {hypcov[kk]:.3f}" for kk in "12345") + f". Couverture du point de grille le plus proche du vrai candidat (borne démontrée, lecture 5b, info) : {gridcov:.3f}.")
P_(""); P_("### Écart de rupture G/(2τ), τ = S_up(T_n)·x (paire basse β = 1/2 − d et miroir contre profil ON à la hauteur T_n)"); P_("")
P_("| N | d | médiane du max sur les points de fenêtre | max (rangs, m) | fraction de points G > 2τ | sup sur x ≥ 1 (grille dense) | κ_plancher / κ_nécessaire (méd.) | κ_réel / κ_nécessaire (méd.) | κ_nécessaire = 2τ/enveloppe (méd.) |"); P_("|---|---|---|---|---|---|---|---|---|")
for N in SCALES:
    for d in DVALS:
        s = RUS[(N, d)]; P_(f"| {N} | {d} | {f2e(s['med'])} | {f2e(s['mx'])} | {s['frac']:.4f} | {f2e(s['dense'])} | {f2e(s['kfl'])} | {f2e(s['kac'])} | {f2e(s['kne'])} |")
P_("")
P_("## Hypothèses H1–H5 : critère, résultat, verdict (positif/négatif/non testable sous la borne démontrée)"); P_("")
# H1
g12 = {t: H1[(1, 300, 12, t)] for t in CH4}; gg = H1[(1, 300, 12, "global")]
P_(f"**H1 (transitions séparées contre somme globale).** Critère : médiane de ρ des filtres de canal (lecture 2) < ρ du filtre global. Résultat (g = 1, N = 300, m = 12) : AA {f2e(g12['AA'])}, AB {f2e(g12['AB'])}, BA {f2e(g12['BA'])}, BB {f2e(g12['BB'])} ; global {f2e(gg)}. Par rang, médiane des quatre canaux < global : {H1cmp[(300,12)][0]}/{H1cmp[(300,12)][1]} (m = 12), {H1cmp[(300,24)][0]}/{H1cmp[(300,24)][1]} (m = 24), {H1cmp[(300,36)][0]}/{H1cmp[(300,36)][1]} (m = 36). Verdict : "
   + ("POSITIF sur la mesure ρ" if all(g12[t] < gg for t in CH4) else "NÉGATIF ou mixte sur la mesure ρ") + " ; NON TESTABLE comme exclusion sous la borne démontrée (avec M_triv, le canal ne retire aucun candidat de plus que le ponctuel).")
P_("")
P_(f"**H2 (ordre au-delà des comptages).** Critère : ρ des filtres de préfixe (lecture 4) contre ρ des canaux (lecture 2). Résultat (g = 1, N = 300) : m = 12 préfixes {f2e(H2[(300,12)][0])}, canaux {f2e(H2[(300,12)][1])}, global {f2e(H2[(300,12)][2])} ; m = 24 : {f2e(H2[(300,24)][0])} / {f2e(H2[(300,24)][1])} ; m = 36 : {f2e(H2[(300,36)][0])} / {f2e(H2[(300,36)][1])}. Verdict : "
   + ("POSITIF (ρ préfixes < ρ canaux) mais " if H2[(300,12)][0] < H2[(300,12)][1] else "NÉGATIF (ρ préfixes ≥ ρ canaux) ; ") + "les préfixes sont les différences ponctuelles à l'ancre : équivalents au critère ponctuel sous la borne démontrée (NON TESTABLE comme gain).")
P_("")
a1 = ADMS[(300, '1', 12)]; a5a = ADMS[(300, '5a', 'all')]; a5b = ADMS[(300, '5b', 'all')]; pw12 = ADMS[(300, 'pw', 12)]; pw36 = ADMS[(300, 'pw', 36)]
P_(f"**H3 (plusieurs fenêtres : enveloppes admissibles réduites).** Critère : taille de l'ensemble admissible, m = 12 contre 12 ∪ 24 ∪ 36. Résultat sous la borne démontrée (N = 300, médianes) : ponctuel 12 : {pw12[0]:.0f} couples, lecture 1–4 (m=12) : {a1[0]:.0f}/{ADMS[(300,'2',12)][0]:.0f}/{ADMS[(300,'3',12)][0]:.0f}/{ADMS[(300,'4',12)][0]:.0f} ; lecture 5a (ponctuel 13 points + filtres de toutes fenêtres) : {a5a[0]:.0f} ; ponctuel 36 : {pw36[0]:.0f} ; lecture 5b : {a5b[0]:.0f}. Les filtres n'ajoutent rien au ponctuel de leurs propres points (exclusions supplémentaires : {ctl['tri_extra']} + {ctl['tri_extra5']}) ; la réduction de 12 à 36 vient uniquement de points de plus, pas de la lecture conjointe. HYPOTHÉTIQUE (ε = {EPS_HYP}, oracle) : lecture 1 {ADMS[(300,'H1','h')][0]:.0f}, lecture 4 {ADMS[(300,'H4','h')][0]:.0f}, lecture 5 {ADMS[(300,'H5','h')][0]:.0f} couples ; couverture du vrai candidat {hypcov['1']:.3f}/{hypcov['4']:.3f}/{hypcov['5']:.3f}. Verdict : NON TESTABLE sous la borne démontrée (égalité attendue et vérifiée) ; l'ensemble hypothétique n'est pas un certificat.")
P_("")
P_(f"**H4 (signal de la petite bande conservé, majoration du complément réduite).** Critère : |λΔF_vrai|/(S_up M_triv) significatif et |λΔF_vrai|/|λQ_vrai| par canal. Résultat (g = 3, N = 300, m = 12) : signal/borne AA {f2e(H4[(3,'AA')][0])}, AB {f2e(H4[(3,'AB')][0])}, BA {f2e(H4[(3,'BA')][0])}, BB {f2e(H4[(3,'BB')][0])}, global {f2e(H4[(3,'global')][0])} ; signal/complément AA {f2e(H4[(3,'AA')][1])}, AB {f2e(H4[(3,'AB')][1])}, BA {f2e(H4[(3,'BA')][1])}, BB {f2e(H4[(3,'BB')][1])}, global {f2e(H4[(3,'global')][1])}. "
   + "Verdict : " + ("NÉGATIF" if max(H4[(3, t)][0] for t in CH4) < 1 else "MIXTE") + f" sur le signal contre la borne démontrée (signal/borne < 1 : la borne certifiée est plus grande que la réponse de la petite bande) ; le rapport signal/complément mesure ce que la petite bande explique de Y, sans lien avec une exclusion certifiée.")
P_("")
gx = RUS[(300, 0.2)]; gx45 = RUS[(300, 0.45)]
P_(f"**H5 (séparation suffisante pour la conservation).** Critère : G(x) > 2·S_up(T_n)·x en un point d'échantillon (discernabilité démontrée à ajouter dans Lean : `rupture_discriminable`). Résultat : à d = 0,2, N = 300 : médiane du maximum de G/(2τ) {f2e(gx['med'])}, maximum {f2e(gx['mx'])}, sup sur tout x ≥ 1 {f2e(gx['dense'])}, fraction de points G > 2τ {gx['frac']:.4f} ; à d = 0,45 : maximum {f2e(gx45['mx'])}, sup dense {f2e(gx45['dense'])}. Plus petit d avec G > 2τ : "
   + ("aucun parmi {0,05; 0,1; 0,2; 0,3; 0,45} sur les points de fenêtre ni sur la grille dense x ∈ [1, e^14]" if not first_hold else f"{first_hold}") + f". Plancher grammatical : κ_plancher/κ_nécessaire médian à d = 0,2 (N = 300) {f2e(gx['kfl'])}, κ_réel/κ_nécessaire {f2e(gx['kac'])} (κ_nécessaire = 2τ/enveloppe ON au sommet de la fenêtre). Verdict : "
   + ("NÉGATIF" if not first_hold else "POSITIF à partir des couples indiqués") + " sur ces hauteurs et horizons : l'écart de rupture est très en dessous de 2τ ; la discernabilité ne se déclenche pas.")
P_("")
P_("## Portée"); P_("")
P_("Observations sur des zéros publiés (≤ 5000) ; la borne du complément est l'exposant 1 (Lean `followingSum_norm_le_budget_linear`) combinée à la majoration de comptage de Rosser (externe, non compilée). Aucune dérivation, rien sur RH. La borne conjointe démontrée avec M_triv = Σ|λ_r| x_r est la conséquence directe de la borne ponctuelle (inégalité triangulaire) : elle ne gagne rien, quel que soit le filtre (canaux, magnitudes, ordre, fenêtres réunies) ; les écarts mesurés ρ(λ) < 1 indiquent seulement la place disponible. Pour qu'une lecture grammaticale exclue davantage, il faudrait une borne démontrée M(λ) < M_triv(λ), c'est-à-dire un contrôle des sommes de ΔQ le long d'un canal (annulation entre événements de même transition sur des plages de battement des hauteurs du complément) qui n'est pas dérivé ; les valeurs de ρ donnent l'ordre de grandeur de la réduction nécessaire. Les ensembles « hypothétiques » utilisent le complément vrai (oracle) et ne sont pas des certificats. Les fenêtres lisent des premiers petits (x ≲ 200) : la grille de 1000 hauteurs et 19 parties réelles n'est pas la fermeture de l'espace des candidats.")
open(os.path.join(HERE, "e190_finite_grammar_layer_output.md"), "w").write("\n".join(O) + "\n")
print(f"E190 : {nP} PASS, {nF} FAIL, {dur:.1f} s")
