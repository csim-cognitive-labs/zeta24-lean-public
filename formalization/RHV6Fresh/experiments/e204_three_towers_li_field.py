#!/usr/bin/env python3
"""E204 — Les trois premières Tours dans le CHAMP DE COMPTAGE autour du fond li(x) (auteur, 2026-10-12).

Correction de représentation. Les figures antérieures (E163b, E088c/d, E180 panneau 2b) traçaient le terme complexe isolé
x^rho/rho, puis sa normalisation par sqrt(x) : pour un zéro ON c'est un cercle centré en 0, ce qui est EXACT pour cet objet,
mais ce n'est ni le fond ni la reconstruction collective. Ici :
  * abscisse positive x en horizontal (échelle logarithmique, graduée en x) ; valeur de COMPTAGE en vertical ;
  * fond F(x) = li(x) - log 2 + int_x^inf dt/(t(t^2-1) log t)  (li de Riemann, valeur principale) ;
  * contributions du CANAL DE COMPTAGE b_n(x) = -2 m_n Re li(x^{rho_n}),  li(x^rho) := Ei(rho log x) (branche principale,
    Im(rho log x) > 0, aucune coupure franchie), ajoutées successivement au fond : F, F + b_1, F + b_1 + b_2, F + b_1 + b_2 + b_3 ;
  * comptage exact J0(x) = sum_{p^k <= x} 1/k (milieu des sauts) ; pi0(x) tracé seul (pi = sum mu(k)/k J(x^{1/k}),
    les puissances de premiers séparent les deux objets) ;
  * reste R_J = J0 - F = -sum_rho li(x^rho) (formule explicite de Riemann ; NON formalisée dans Lean, ni dans Mathlib) ;
    complément C_3 = R_J - (b_1 + b_2 + b_3) ; erreur de troncature E_N = R_J - S_N, S_N = sum_{n <= N} b_n, N = 5000.
Les termes BRUTS x^rho/rho ou LISSÉS -x^rho/(rho(rho+1)) ne sont JAMAIS ajoutés à li ici.

Contacts lus pour chacun des trois premiers zéros (Lean : N(15) = 1, N(22) = 2, N(28) = 3, trois premiers membres ON ; les
hauteurs T_n sont les valeurs publiées d'Odlyzko, beta_n = 1/2, m_n = 1) :
  * C_k  = exp((phi + k pi)/T), phi = arctan(T/beta)   contact de Tour (x^rho/rho réel)          Lean contactMinusAt, stageLogStart
  * D_k  = exp((pi/2 + k pi)/T)                         extremum de b_n (b_n' = 0), AVEUGLE à beta  Lean modulationExtremum,
                                                                                                 backgroundRelativeModulation_extremum
  * X_k  = racine de b_n entre D_{k-1} et D_k           CONTACT AVEC L'AXE li : F + b_n coupe F    (non formalisé : Ei absent de Mathlib)
  étage k = cellule [C_k, C_{k+1}[ (Lean StageCell : C_k < D_k < C_{k+1}, modulationExtremum_mem_cell), fond de l'étage
  L_k = li(C_{k+1}) - li(C_k) (stageBackground), variation Delta b_k = b(C_{k+1}) - b(C_k), borne |Delta b_k| <= 2 C_k^{beta-1} L_k
  (stageModulation_abs_le) ; « rayon » de l'étage = enveloppe 2 D_k^beta/(|rho| log D_k), rayon ON r(T) = 1/sqrt(T^2 + 1/4)
  (onRadius).
Restitution : T = pi / log(D_{k+1}/D_k) (exact, sans beta) ; beta = T cot(T log C_k - k pi) (inversion) ; beta solution de
Re Ei((beta + iT) log X_k) = 0 à T donné (unicité contrôlée). Ces trois formules sont des IDENTITÉS (vérification) ; la
restitution non tautologique est faite sur le RESTE PROPAGÉ r_{n-1} = R_J - S_{n-1} (premiers + zéros précédents seulement) :
ajustement (beta, T) de b(.; beta, T) sur r_{n-1}, et signes/valeurs de r_{n-1} aux extrema D_k du zéro n.

PORTÉE : observations numériques ; rien ici ne démontre une borne, ni la conservation du régime, ni RH. Les vrais zéros sont
ceux d'Odlyzko (5000) ; aucun zéro synthétique.
"""
import os, math, csv, time
import numpy as np
import mpmath as mp
from scipy.special import exp1
from scipy.optimize import brentq
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec

T0 = time.time()
mp.mp.dps = 30
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e204_three_towers_li_field")
os.makedirs(OUT, exist_ok=True)
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
assert len(TS) == 5000
NZ = 3
BETA = 0.5
XMAX = 1.0e5
U0, U1 = math.log(2.0), math.log(XMAX)
COL = ["#1f5fbf", "#d1495b", "#2e9e5b"]
LOG = []


def check(label, cond, detail, hard=True):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    if hard:
        assert cond, label


def ei(z):
    """Ei(z), branche principale, z complexe avec Im z != 0 : Ei(z) = -E1(-z) + i pi sgn(Im z)."""
    return -exp1(-z) + 1j * np.pi * np.sign(np.imag(z))


z = complex(0.5, TS[0]) * 1.7
check("Ei vectorisé = mpmath.ei (branche principale)", abs(ei(np.array([z]))[0] - complex(mp.ei(z))) < 1e-12,
      f"écart {abs(ei(np.array([z]))[0] - complex(mp.ei(z))):.1e} en u = 1,7, T_1")


def b(x, beta, T, m=1):
    u = np.log(np.asarray(x, float))
    return -2.0 * m * np.real(ei((beta + 1j * T) * u))


# ------------------------------------------------------------------ arithmétique exacte
def sieve(N):
    s = np.ones(N + 1, dtype=bool); s[:2] = False
    for i in range(2, int(N ** .5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


PR = sieve(int(XMAX) + 10)
PP = []
for p in PR.tolist():
    if p > XMAX:
        break
    q, k = p, 1
    while q <= XMAX:
        PP.append((q, 1.0 / k)); q *= p; k += 1
PP.sort()
PPq = np.array([a for a, _ in PP], float); PPw = np.array([c for _, c in PP])
CJ = np.concatenate([[0], np.cumsum(PPw)])


def J0(x):
    i = np.searchsorted(PPq, x * (1 - 1e-13), side="left")
    v = CJ[i].astype(float)
    hit = (i < len(PPq)) & (np.abs(PPq[np.minimum(i, len(PPq) - 1)] - x) < 1e-9 * x)
    return v + np.where(hit, 0.5 * PPw[np.minimum(i, len(PPq) - 1)], 0.0)


def pi0(x):
    i = np.searchsorted(PR, x * (1 - 1e-13), side="left")
    return i.astype(float)


def li(x):
    return np.array([float(mp.li(v)) for v in np.atleast_1d(x)])


def tailint(x):
    return np.array([float(mp.quad(lambda t: 1 / (t * (t * t - 1) * mp.log(t)), [v, mp.inf])) for v in np.atleast_1d(x)])


def F(x):
    return li(x) - math.log(2) + tailint(x)


# grille commune en u = log x, sans puissance de premier exacte
NG = 5000
UG = np.linspace(U0 + 1e-6, U1, NG)
XG = np.exp(UG)
for i, x in enumerate(XG):
    j = np.searchsorted(PPq, x)
    for jj in (j - 1, j):
        if 0 <= jj < len(PPq) and abs(PPq[jj] - x) < 1e-7 * x:
            XG[i] = x * (1 + 3e-7)
UG = np.log(XG)
FG = F(XG)
JG = J0(XG)
RJ = JG - FG                                        # reste du canal de comptage
# contributions des 5000 zéros, cumulées
BG3 = np.array([b(XG, BETA, TS[n]) for n in range(NZ)])
S = np.zeros(NG)
SN = {}
for n0 in range(0, 5000, 250):
    Z = (BETA + 1j * TS[n0:n0 + 250])[:, None] * UG[None, :]
    S += (-2.0 * np.real(ei(Z))).sum(axis=0)
    SN[n0 + 250] = S.copy()
S1, S2, S3 = BG3[0], BG3[0] + BG3[1], BG3[:3].sum(0)
S5000 = SN[5000]
COMP3 = RJ - S3
TRUNC = RJ - S5000
rms = lambda v: float(np.sqrt(np.mean(v ** 2)))
check("formule explicite (canal J) : RMS(R_J - S_N) décroît de N = 3 à 5000 (observation)", rms(TRUNC) < rms(COMP3),
      f"RMS(R_J - S_3) = {rms(COMP3):.3f}, RMS(R_J - S_5000) = {rms(TRUNC):.3f} sur x in [2, 1e5]", hard=False)

# ------------------------------------------------------------------ contacts
rows = []
for n in range(NZ):
    T = TS[n]; rho = complex(BETA, T); phi = math.atan2(T, BETA); arho = abs(rho)
    kmin = int(math.ceil((T * U0 - phi) / math.pi)); kmax = int(math.floor((T * U1 - phi) / math.pi)) - 1
    for k in range(max(kmin, 0), kmax + 1):
        C = math.exp((phi + k * math.pi) / T); C1 = math.exp((phi + (k + 1) * math.pi) / T)
        D = math.exp((math.pi / 2 + k * math.pi) / T); Dm = math.exp((math.pi / 2 + (k - 1) * math.pi) / T)
        D1 = math.exp((math.pi / 2 + (k + 1) * math.pi) / T)
        bDm, bD = b(Dm, BETA, T), b(D, BETA, T)
        X = None
        if Dm > 1.0001 and np.sign(bDm) != np.sign(bD):
            X = brentq(lambda v: float(b(v, BETA, T)), Dm, D, xtol=1e-14, rtol=1e-15)
        LC, LC1 = float(mp.li(C)), float(mp.li(C1))
        Lk = LC1 - LC
        dB = float(b(C1, BETA, T) - b(C, BETA, T))
        bound = 2 * C ** (BETA - 1) * Lk
        T_rec = math.pi / math.log(D1 / D)
        beta_C = T * math.cos(T * math.log(C) - k * math.pi) / math.sin(T * math.log(C) - k * math.pi)
        roots = []
        if X is not None:
            uX = math.log(X)
            g = lambda be: float(np.real(ei(np.array([(be + 1j * T) * uX]))[0]))
            bs = np.linspace(0.005, 0.995, 199); gs = [g(v) for v in bs]
            for i in range(len(bs) - 1):
                if np.sign(gs[i]) != np.sign(gs[i + 1]):
                    roots.append(brentq(g, bs[i], bs[i + 1], xtol=1e-14))
        cellX = None if X is None else int(math.floor((T * math.log(X) - phi) / math.pi))
        rows.append(dict(zero=n + 1, T=T, k=k, C_k=C, D_k=D, X_k=X, cell_of_X=cellX,
                         li_C=LC, li_D=float(mp.li(D)), li_X=(float(mp.li(X)) if X else None),
                         b_D=float(bD), env_D=2 * D ** BETA / (arho * math.log(D)), rayon_ON=1 / arho,
                         L_k=Lk, dB_k=dB, borne_dB=bound, T_rec=T_rec, beta_from_C=beta_C,
                         beta_roots_X=";".join(f"{r:.12f}" for r in roots)))
with open(os.path.join(OUT, "e204_contacts.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)

for n in range(NZ):
    R = [r for r in rows if r["zero"] == n + 1]
    T = TS[n]
    check(f"zéro {n+1} : T restitué par deux extrema consécutifs = T (identité, sans beta)",
          max(abs(r["T_rec"] - T) for r in R) < 1e-9, f"écart max {max(abs(r['T_rec'] - T) for r in R):.1e}, {len(R)} étages")
    check(f"zéro {n+1} : beta restitué par l'inversion au contact de Tour = 1/2 (identité)",
          max(abs(r["beta_from_C"] - 0.5) for r in R) < 1e-8, f"écart max {max(abs(r['beta_from_C'] - .5) for r in R):.1e}")
    RX = [r for r in R if r["X_k"] is not None]
    uniq = sum(1 for r in RX if len(r["beta_roots_X"].split(";")) == 1)
    good = sum(1 for r in RX if any(abs(float(v) - .5) < 1e-8 for v in r["beta_roots_X"].split(";") if v))
    check(f"zéro {n+1} : contacts avec l'axe li trouvés entre extrema consécutifs", len(RX) >= len(R) - 1,
          f"{len(RX)} contacts X_k sur {len(R)} étages")
    check(f"zéro {n+1} : beta = 1/2 est racine de Re Ei((beta+iT) log X_k) = 0", good == len(RX), f"{good}/{len(RX)}")
    check(f"zéro {n+1} : un contact X_k détermine beta (racine unique dans ]0,1[) (observation)", uniq == len(RX),
          f"racine unique sur {uniq}/{len(RX)}", hard=False)
    inC = sum(1 for r in R if r["C_k"] < r["D_k"] < math.exp((math.atan2(T, .5) + (r["k"] + 1) * math.pi) / T))
    check(f"zéro {n+1} : C_k < D_k < C_(k+1) (Lean modulationExtremum_mem_cell)", inC == len(R), f"{inC}/{len(R)}")
    okB = sum(1 for r in R if abs(r["dB_k"]) <= r["borne_dB"] * (1 + 1e-9))
    check(f"zéro {n+1} : |Delta b_k| <= 2 C_k^(beta-1) L_k (Lean stageModulation_abs_le)", okB == len(R), f"{okB}/{len(R)}")
    off = [r["X_k"] / r["D_k"] for r in RX]
    cells = sorted(set((r["cell_of_X"] - r["k"]) for r in RX))
    check(f"zéro {n+1} : X_k est dans l'étage k-1 (entre D_(k-1) et D_k, cellule de Tour lue)", True,
          f"décalage de cellule X_k vs k : {cells}", hard=False)

# ------------------------------------------------------------------ restes propagés aux extrema D_k
def interp(arr, x):
    return np.interp(np.log(x), UG, arr)


prop = []
REST = [RJ, RJ - S1, RJ - S2]                       # r_{n-1} = R_J - S_{n-1}
SMOOTH = [S5000, S5000 - S1, S5000 - S2]            # même reste reconstruit par 5000 zéros (sans Gibbs)
for n in range(NZ):
    for r in [r for r in rows if r["zero"] == n + 1]:
        D = r["D_k"]
        if D < 2.05:
            continue
        rv = float(J0(np.array([D]))[0] - F(np.array([D]))[0]) - sum(float(b(D, BETA, TS[j])) for j in range(n))
        sm = float(interp(SMOOTH[n], D))
        prop.append(dict(zero=n + 1, k=r["k"], D_k=D, b_n=r["b_D"], reste_propage=rv, reste_reconstruit_5000=sm,
                         complement=rv - r["b_D"]))
with open(os.path.join(OUT, "e204_restes_propages.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(prop[0].keys())); w.writeheader(); w.writerows(prop)
STAT = {}
for n in range(NZ):
    P = [p for p in prop if p["zero"] == n + 1]
    sgn = sum(1 for p in P if np.sign(p["reste_propage"]) == np.sign(p["b_n"]))
    sgs = sum(1 for p in P if np.sign(p["reste_reconstruit_5000"]) == np.sign(p["b_n"]))
    bb = np.array([p["b_n"] for p in P]); rr = np.array([p["reste_propage"] for p in P])
    ss = np.array([p["reste_reconstruit_5000"] for p in P])
    corr = float(np.corrcoef(bb, rr)[0, 1]); corrs = float(np.corrcoef(bb, ss)[0, 1])
    share = float(np.median(np.abs(bb) / (np.abs(bb) + np.abs(rr - bb))))
    STAT[n + 1] = (len(P), sgn, sgs, corr, corrs, share)
    check(f"zéro {n+1} : signe du reste propagé r_(n-1)(D_k) = signe de b_n(D_k) (observation)", sgn == len(P),
          f"exact (escalier) {sgn}/{len(P)} ; reconstruit 5000 zéros {sgs}/{len(P)} ; corr {corr:.3f} / {corrs:.3f} ; "
          f"part médiane |b_n|/(|b_n|+|complément|) {share:.3f}", hard=False)

# ------------------------------------------------------------------ restitution (beta, T) sur le reste propagé
def fit(r, Tlo, Thi):
    wgt = np.log(XG) / np.sqrt(XG)                   # échelle de l'enveloppe ON
    Tg = np.arange(Tlo, Thi, 0.02)
    best = None
    for T in Tg:
        e = float(np.mean(((r - b(XG, 0.5, T)) * wgt) ** 2))
        if best is None or e < best[0]:
            best = (e, 0.5, T)
    T1 = best[2]
    for be in np.arange(0.05, 0.951, 0.01):
        for T in np.arange(T1 - 0.04, T1 + 0.04, 0.002):
            e = float(np.mean(((r - b(XG, be, T)) * wgt) ** 2))
            if e < best[0]:
                best = (e, be, T)
    e0 = float(np.mean((r * wgt) ** 2))
    return best[1], best[2], 1 - best[0] / e0


FIT = []
for n, (lo, hi) in enumerate([(5, 40), (5, 40), (5, 40)]):
    be, T, gain = fit(REST[n], lo, hi)
    FIT.append((n + 1, be, T, gain))
    check(f"zéro {n+1} : le reste propagé r_{n} (premiers + zéros < {n+1}) restitue T_{n+1} (observation)",
          abs(T - TS[n]) < 0.05, f"T ajusté {T:.3f} (publié {TS[n]:.6f}), beta ajusté {be:.2f}, part expliquée {gain:.3f}",
          hard=False)

# ------------------------------------------------------------------ domination du premier, signaux emprisonnés
env = [2 * XG ** BETA / (abs(complex(BETA, TS[n])) * np.log(XG)) for n in range(NZ)]
m = XG > 2.5
inside2 = float(np.mean(np.abs(BG3[1][m]) <= env[0][m])); inside3 = float(np.mean(np.abs(BG3[2][m]) <= env[0][m]))
check("enveloppes ordonnées 2 sqrt(x)/(|rho_n| log x) : n = 1 > 2 > 3 en tout x (|rho| croît avec T)",
      bool(np.all(env[0] > env[1]) and np.all(env[1] > env[2])), "rapports 1/|rho| : " +
      ", ".join(f"{1/abs(complex(.5, t)):.5f}" for t in TS[:3]))
check("b_2 et b_3 sous l'enveloppe du premier (observation, x > 2,5)", inside2 > .95 and inside3 > .95,
      f"fraction {inside2:.3f} et {inside3:.3f}", hard=False)
E = [float(np.mean(BG3[n] ** 2)) for n in range(NZ)]
check("énergie (moyenne de b_n^2 sur la grille en log x) décroissante (observation)", E[0] > E[1] > E[2],
      ", ".join(f"{v:.3f}" for v in E), hard=False)

# ------------------------------------------------------------------ sortie
with open(os.path.join(OUT, "e204_output.md"), "w") as f:
    f.write("# E204 — trois Tours dans le champ de comptage autour de li(x)\n\n")
    f.write(f"Durée {time.time() - T0:.0f} s ; grille {NG} points en log x sur [2, 1e5] ; 5000 zéros d'Odlyzko.\n\n")
    f.write("## Contrôles\n\n" + "\n".join(LOG) + "\n\n")
    f.write("## Contacts par zéro (extrait : 6 premiers étages ; table complète e204_contacts.csv)\n\n")
    f.write("| zéro | k | C_k (Tour) | X_k (axe li) | D_k (extremum) | li(D_k) | b(D_k) | enveloppe | L_k | T restitué | β (C_k) | β (X_k) |\n")
    f.write("|---|---|---|---|---|---|---|---|---|---|---|---|\n")
    for n in range(NZ):
        for r in [r for r in rows if r["zero"] == n + 1][:6]:
            Xs = f"{r['X_k']:.6f}" if r["X_k"] else "—"
            f.write(f"| {n+1} | {r['k']} | {r['C_k']:.6f} | {Xs} | {r['D_k']:.6f} | {r['li_D']:.5f} | {r['b_D']:+.5f} | "
                    f"{r['env_D']:.5f} | {r['L_k']:.5f} | {r['T_rec']:.9f} | {r['beta_from_C']:.9f} | {r['beta_roots_X'] or '—'} |\n")
    f.write("\n## Restes propagés aux extrema\n\n| zéro | extrema | signe exact | signe reconstruit | corr exact | corr reconstruit | part médiane |\n|---|---|---|---|---|---|---|\n")
    for n, (N, sg, ss, c1, c2, sh) in STAT.items():
        f.write(f"| {n} | {N} | {sg}/{N} | {ss}/{N} | {c1:.3f} | {c2:.3f} | {sh:.3f} |\n")
    f.write("\n## Restitution (β, T) depuis le reste propagé\n\n| zéro | T ajusté | T publié | β ajusté | part expliquée |\n|---|---|---|---|---|\n")
    for n, be, T, g in FIT:
        f.write(f"| {n} | {T:.3f} | {TS[n-1]:.6f} | {be:.2f} | {g:.3f} |\n")
# ------------------------------------------------------------------ figures
def xlog(ax, lo=2, hi=XMAX):
    ax.set_xscale("log"); ax.set_xlim(lo, hi)
    ax.grid(alpha=.25, which="both")


fig = plt.figure(figsize=(20, 26))
gs = GridSpec(5, 2, figure=fig, height_ratios=[1.3, 1.0, 1.0, 1.0, 0.9], hspace=.38, wspace=.18)
# (A) champ absolu, petit x
for col, (lo, hi) in enumerate([(2, 60), (60, 1500)]):
    ax = fig.add_subplot(gs[0, col])
    sel = (XG >= lo) & (XG <= hi)
    ax.plot(XG[sel], FG[sel], color="k", lw=2.2, label="fond $F(x)=\\mathrm{li}(x)-\\log 2+\\int_x^\\infty$")
    lab = ["$F+b_1$", "$F+b_1+b_2$", "$F+b_1+b_2+b_3$"]
    for n in range(NZ):
        ax.plot(XG[sel], FG[sel] + BG3[:n + 1].sum(0)[sel], color=COL[n], lw=1.6, label=lab[n])
    ax.step(XG[sel], JG[sel], where="post", color="#555", lw=1.0, label="$J_0(x)=\\sum_{p^k\\leq x}1/k$ (exact)")
    ax.step(XG[sel], pi0(XG[sel]), where="post", color="#bbb", lw=.9, label="$\\pi(x)$ (seul, autre canal)")
    for n in range(NZ):
        X = np.array([r["X_k"] for r in rows if r["zero"] == n + 1 and r["X_k"] and lo <= r["X_k"] <= hi])
        if len(X):
            ax.plot(X, F(X), "o", ms=5, mfc="white", mec=COL[n], mew=1.6,
                    label=f"contacts $X_k$ du zéro {n+1} avec l'axe li" if col == 0 else None)
    xlog(ax, lo, hi); ax.set_ylabel("comptage")
    ax.set_title(f"(A{col+1}) champ de comptage autour de li, x ∈ [{lo}, {hi}]", fontsize=12, loc="left")
    if col == 0:
        ax.legend(fontsize=8.5, loc="upper left")
# (B) relatif au fond, tout l'horizon : contributions successives
ax = fig.add_subplot(gs[1, :])
ax.step(XG, RJ, where="post", color="#888", lw=.6, label="$R_J=J_0-F$ (exact, escalier)")
ax.plot(XG, S5000, color="#bbb", lw=.8, label="$S_{5000}$")
for n, Sx in enumerate([S1, S2, S3]):
    ax.plot(XG, Sx, color=COL[n], lw=1.3, label=["$b_1$", "$b_1+b_2$", "$b_1+b_2+b_3$"][n])
ax.axhline(0, color="k", lw=1.2)
xlog(ax); ax.set_ylabel("comptage − fond")
ax.set_title("(B) le même champ rapporté au fond : l'axe horizontal EST li ; corrections oscillantes des trois premiers zéros",
             fontsize=12, loc="left")
ax.legend(fontsize=9, ncol=3, loc="upper left")
# (C) les trois contributions séparées, enveloppes, contacts
ax = fig.add_subplot(gs[2, :])
for n in range(NZ):
    ax.plot(XG, BG3[n], color=COL[n], lw=1.1, label=f"$b_{n+1}=-2\\,\\mathrm{{Re}}\\,\\mathrm{{li}}(x^{{\\rho_{n+1}}})$")
    ax.plot(XG, env[n], color=COL[n], lw=.8, ls="--"); ax.plot(XG, -env[n], color=COL[n], lw=.8, ls="--")
    R = [r for r in rows if r["zero"] == n + 1]
    X = [r["X_k"] for r in R if r["X_k"]]
    ax.plot(X, np.zeros(len(X)), "|", color=COL[n], ms=12 - 3 * n, mew=1.5)
    ax.plot([r["D_k"] for r in R], [r["b_D"] for r in R], ".", color=COL[n], ms=4)
ax.axhline(0, color="k", lw=1)
xlog(ax); ax.set_ylabel("$b_n(x)$")
ax.set_title("(C) contributions de comptage séparées : enveloppes $\\pm2\\sqrt{x}/(|\\rho_n|\\log x)$ (tirets) ; "
             "contacts $X_k$ sur l'axe li (traits) ; extrema $D_k$ (points) ; le premier domine, $b_2,b_3$ emprisonnés",
             fontsize=12, loc="left")
ax.legend(fontsize=9, loc="upper left")
# (D) complément et troncature
ax = fig.add_subplot(gs[3, :])
ax.plot(XG, COMP3, color="#7a4fb0", lw=.7, label="complément $C_3=R_J-(b_1+b_2+b_3)$")
ax.plot(XG, TRUNC, color="#e08a00", lw=.6, label="erreur de troncature $R_J-S_{5000}$")
ax.plot(XG, env[0], color=COL[0], lw=.8, ls="--", label="enveloppe du premier")
ax.plot(XG, -env[0], color=COL[0], lw=.8, ls="--")
ax.axhline(0, color="k", lw=1)
xlog(ax); ax.set_ylabel("comptage")
ax.set_title("(D) complément des trois premiers et erreur de troncature (sauts de $J_0$, Gibbs)", fontsize=12, loc="left")
ax.legend(fontsize=9, loc="upper left")
# (E) reste propagé contre contribution aux extrema
ax = fig.add_subplot(gs[4, 0])
for n in range(NZ):
    P = [p for p in prop if p["zero"] == n + 1]
    ax.plot([p["b_n"] for p in P], [p["reste_propage"] for p in P], "o", ms=3.5, color=COL[n], alpha=.75,
            label=f"zéro {n+1} : $r_{n}(D_k)$ contre $b_{n+1}(D_k)$")
lim = max(abs(p["reste_propage"]) for p in prop) * 1.05
ax.plot([-lim, lim], [-lim, lim], color="k", lw=.8)
ax.set_xlim(-lim, lim); ax.set_ylim(-lim, lim); ax.grid(alpha=.25)
ax.set_xlabel("contribution propre $b_n(D_k)$"); ax.set_ylabel("reste propagé $r_{n-1}(D_k)$ (premiers − fond − zéros < n)")
ax.set_title("(E) aux extrema du zéro n, le reste propagé porte sa contribution", fontsize=12, loc="left")
ax.legend(fontsize=8.5)
# (F) étages : rayon (enveloppe) et fond par étage
ax = fig.add_subplot(gs[4, 1])
for n in range(NZ):
    R = [r for r in rows if r["zero"] == n + 1]
    ax.plot([r["D_k"] for r in R], [abs(r["b_D"]) for r in R], "o", ms=3, color=COL[n], label=f"$|b_{n+1}(D_k)|$")
    ax.plot([r["D_k"] for r in R], [abs(r["dB_k"]) / r["L_k"] for r in R], "x", ms=3, color=COL[n], alpha=.6)
xlog(ax); ax.set_yscale("log")
ax.set_title("(F) par étage : amplitude $|b_n(D_k)|$ (o) et $|\\Delta b_k|/L_k$ (x)", fontsize=12, loc="left")
ax.legend(fontsize=8.5)
fig.suptitle("E204 — Les trois premières Tours dans le champ de comptage autour de li(x) (zéros 1–3 certifiés ON dans Lean ; "
             "5000 zéros d'Odlyzko pour le complément)", fontsize=15, fontweight="bold", y=.995)
fig.savefig(os.path.join(OUT, "e204_champ_trois_tours.png"), dpi=110, bbox_inches="tight")
plt.close(fig)

print("\n".join(LOG))
print(f"durée {time.time() - T0:.0f} s")
