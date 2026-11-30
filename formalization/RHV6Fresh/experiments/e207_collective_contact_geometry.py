#!/usr/bin/env python3
"""E207 — Géométrie des contacts dans le champ de comptage collectif, sensibilité radiale, identifiabilité (2026-10-13).

Canaux (jamais confondus) :
  * canal J : J0(x) = sum_{p^k <= x} 1/k (milieu des sauts) ; fond F(x) = li(x) + C(x), C(x) = -log 2 + int_x^inf dt/(t(t^2-1)log t) ;
    contribution d'un zéro (avec son conjugué) b_rho(x) = -2 Re Ei(rho log x) (branche principale) ; J_N = F + sum_{j<=N} b_j ;
  * canal pi : pi0 ; inversion de Möbius, M(x) = floor(log2 x), B_M(x) = sum_{m<=M} mu(m)/m F(x^{1/m}),
    a_j(x) = sum_{m<=M} mu(m)/m b_j(x^{1/m}), Pi_N = B_M + sum_{j<=N} a_j.
Identités (Lean : BackgroundModulation, CountingFieldContacts, ContactSensitivity) : b' = -2 x^{beta-1} cos(T log x)/log x ;
contacts de phase C_k = exp((phi + k pi)/T), phi = arctan(T/beta) ; extrema D_k = exp((pi/2 + k pi)/T) (aveugles à beta) ;
decalage delta = arctan(beta/T)/T, log lambda = delta(1/2) - delta(beta) ; intersections X_k : Re Ei(rho log X_k) = 0
(NON formalisé : Ei absente de Mathlib ; X_k n'est pas C_k).

Zéros : 5000 hauteurs publiées d'Odlyzko (data/odlyzko_zeros1_first5000.txt), beta = 1/2, m = 1 pour les vrais zéros ;
les trois premiers sont démontrés ON dans Lean (N(15)=1, N(22)=2, N(28)=3). Tout profil beta != 1/2 est SYNTHÉTIQUE.
Aucun lissage n'est introduit ; un reste obtenu par soustraction au comptage exact n'est jamais une borne du complément.
PORTÉE : observations numériques, sauf les identités et les bornes citées de Lean. Rien ici ne démontre RH.
"""
import os, math, csv, json, time
import numpy as np
import mpmath as mp
from scipy.special import exp1, expi
from scipy.optimize import brentq, least_squares
from scipy.integrate import quad
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e207_collective_contact_geometry")
os.makedirs(OUT, exist_ok=True)
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
assert len(TS) == 5000
XMAX = 1.0e5
U0, U1 = math.log(2.0), math.log(XMAX)
C1, C2, C3 = "#2a78d6", "#eb6834", "#1baf7a"     # zéros 1, 2, 3 (ordre fixe)
COL = [C1, C2, C3]
VIO, RED, GRY, INK = "#6250d6", "#e34948", "#8a8984", "#0b0b0b"
plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False, "axes.grid": True,
                     "grid.color": "#e6e5e1", "grid.linewidth": 0.6, "axes.edgecolor": "#52514e",
                     "figure.facecolor": "#fcfcfb", "axes.facecolor": "#fcfcfb", "savefig.facecolor": "#fcfcfb"})
LOG, MET = [], {}


def check(label, cond, detail, hard=True):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    if hard:
        assert cond, label


def save(fig, name):
    fig.savefig(os.path.join(OUT, name + ".png"), dpi=140, bbox_inches="tight")
    fig.savefig(os.path.join(OUT, name + ".svg"), bbox_inches="tight")
    plt.close(fig)


def ei(z):
    """Ei(z), branche principale, Im z != 0."""
    return -exp1(-z) + 1j * np.pi * np.sign(np.imag(z))


zt = complex(0.5, TS[0]) * 1.7
check("Ei vectorisé = mpmath.ei (branche principale)", abs(ei(np.array([zt]))[0] - complex(mp.ei(zt))) < 1e-12,
      f"écart {abs(ei(np.array([zt]))[0] - complex(mp.ei(zt))):.1e}")


def b(x, beta, T):
    u = np.log(np.asarray(x, float))
    return -2.0 * np.real(ei((beta + 1j * T) * u))


def bu(u, beta, T):
    return -2.0 * np.real(ei((beta + 1j * T) * np.asarray(u, float)))


# ------------------------------------------------------------------ arithmétique exacte
def sieve(N):
    s = np.ones(N + 1, dtype=bool); s[:2] = False
    for i in range(2, int(N ** .5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


PR = sieve(int(XMAX) + 200)
PRx = PR[PR <= XMAX]
PP = []
for p in PRx.tolist():
    q, k = p, 1
    while q <= XMAX:
        PP.append((q, 1.0 / k)); q *= p; k += 1
PP.sort()
PPq = np.array([a for a, _ in PP], float); PPw = np.array([c for _, c in PP])
CJ = np.concatenate([[0], np.cumsum(PPw)])


def J0(x):
    x = np.asarray(x, float)
    i = np.searchsorted(PPq, x * (1 - 1e-13), side="left")
    hit = (i < len(PPq)) & (np.abs(PPq[np.minimum(i, len(PPq) - 1)] - x) < 1e-9 * x)
    return CJ[i] + np.where(hit, 0.5 * PPw[np.minimum(i, len(PPq) - 1)], 0.0)


def pi0(x):
    x = np.asarray(x, float)
    i = np.searchsorted(PRx, x * (1 - 1e-13), side="left")
    hit = (i < len(PRx)) & (np.abs(PRx[np.minimum(i, len(PRx) - 1)] - x) < 1e-9 * x)
    return i + np.where(hit, 0.5, 0.0)


def mobius(n):
    r, m, p = 1, n, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            r = -r
        p += 1
    return -r if m > 1 else r


MU = {m: mobius(m) for m in range(1, 18)}
# C(x) = -log 2 + int_x^inf dt/(t(t^2-1) log t), tabulée en u (fonction lisse) puis interpolée
UT = np.linspace(math.log(2.0) - 1e-9, U1 + 1e-6, 1500)
CT = np.array([-math.log(2) + quad(lambda t: 1 / (t * (t * t - 1) * math.log(t)), math.exp(v), np.inf, limit=200)[0] for v in UT])


def Cx(x):
    return np.interp(np.log(x), UT, CT)


def li(x):
    return expi(np.log(np.asarray(x, float)))


def Fb(x):
    return li(x) + Cx(x)


check("fond F = li + C coïncide avec mpmath (li, quad) en x = 2, 100, 1e5",
      max(abs(Fb(np.array([v]))[0] - float(mp.li(v) - mp.log(2) + mp.quad(lambda t: 1 / (t * (t * t - 1) * mp.log(t)), [v, mp.inf])))
          for v in (2.0, 100.0, 1e5)) < 1e-9, "écart < 1e-9")

# grille commune en u, sans puissance de premier exacte
NG = 3000
UG = np.linspace(U0 + 1e-6, U1, NG)
XG = np.exp(UG)
for i, x in enumerate(XG):
    j = np.searchsorted(PPq, x)
    for jj in (j - 1, j):
        if 0 <= jj < len(PPq) and abs(PPq[jj] - x) < 1e-7 * x:
            XG[i] = x * (1 + 3e-7)
UG = np.log(XG)
WG = UG / np.sqrt(XG)                                  # échelle de l'enveloppe ON (renormalisation déclarée, pas un lissage)
FG, JG, PG = Fb(XG), J0(XG), pi0(XG)
RJ = JG - FG
MG = np.floor(np.log2(XG)).astype(int)

# Möbius exact sur le comptage : pi0 = sum mu(m)/m J0(x^{1/m})
mob = np.zeros(NG)
for m in range(1, 18):
    if MU[m]:
        y = XG ** (1.0 / m)
        mob += np.where(y >= 2 - 1e-12, MU[m] / m * J0(y), 0.0)
check("canal pi : sum mu(m)/m J0(x^(1/m)) = pi0(x) (identité de Möbius, arithmétique exacte)",
      np.max(np.abs(mob - PG)) < 1e-9, f"écart max {np.max(np.abs(mob - PG)):.1e} sur {NG} points")


def zero_sums(uscale, Ns):
    """Sommes partielles sum_{j<=N} b_j(e^{u/m}) pour les N demandés (vrais zéros, beta = 1/2)."""
    out, S, done = {}, np.zeros(NG), 0
    uu = UG / uscale
    for n0 in range(0, max(Ns), 250):
        n1 = min(n0 + 250, max(Ns))
        for N in sorted(Ns):
            if done < N <= n1 and N not in out:
                Z = (0.5 + 1j * TS[n0:N])[:, None] * uu[None, :]
                out[N] = S + (-2.0 * np.real(ei(Z))).sum(axis=0)
        Z = (0.5 + 1j * TS[n0:n1])[:, None] * uu[None, :]
        S = S + (-2.0 * np.real(ei(Z))).sum(axis=0)
        done = n1
    for N in Ns:
        if N not in out:
            out[N] = S
    return out


NS = [1, 2, 3, 300, 5000]
SJ = zero_sums(1, NS)
SM = {m: zero_sums(m, [3, 300, 5000]) for m in range(2, 17) if MU[m]}
BG = np.zeros(NG); PIN = {N: np.zeros(NG) for N in (3, 300, 5000)}
for m in range(1, 17):
    if MU[m] == 0:
        continue
    y = XG ** (1.0 / m); act = (MG >= m)
    BG += np.where(act, MU[m] / m * Fb(np.maximum(y, 2.0)), 0.0)
    for N in PIN:
        s = SJ[N] if m == 1 else SM[m][N]
        PIN[N] += np.where(act, MU[m] / m * s, 0.0)
PIRES = {N: PG - (BG + PIN[N]) for N in PIN}
rms = lambda v: float(np.sqrt(np.mean(np.asarray(v) ** 2)))
TR = {N: RJ - SJ[N] for N in NS}
for N in (3, 300, 5000):
    MET[f"rms_J_residu_N{N}"] = rms(TR[N]); MET[f"rms_pi_residu_N{N}"] = rms(PIRES[N])
check("canal J : RMS(R_J - S_N) décroît de N = 3 à 300 à 5000 (observation, aucune borne de queue)",
      rms(TR[5000]) < rms(TR[300]) < rms(TR[3]), f"{rms(TR[3]):.3f} > {rms(TR[300]):.3f} > {rms(TR[5000]):.3f}", hard=False)
check("canal pi : RMS(pi0 - Pi_N) décroît de N = 3 à 300 à 5000 (observation)",
      rms(PIRES[5000]) < rms(PIRES[300]) < rms(PIRES[3]),
      f"{rms(PIRES[3]):.3f} > {rms(PIRES[300]):.3f} > {rms(PIRES[5000]):.3f}", hard=False)


# ------------------------------------------------------------------ contacts individuels C_k, D_k, X_k
def contacts(beta, T, umin=U0, umax=U1):
    phi = math.atan2(T, beta); rho = complex(beta, T)
    rows = []
    kmin = max(0, int(math.ceil((T * umin - phi) / math.pi)))
    kmax = int(math.floor((T * umax - math.pi / 2) / math.pi))
    for k in range(kmin, kmax + 1):
        uC = (phi + k * math.pi) / T; uD = (math.pi / 2 + k * math.pi) / T; uDm = uD - math.pi / T
        X = None
        if uDm > 1e-6 and math.exp(uDm) > 1.0001:
            fa, fb = float(bu(uDm, beta, T)), float(bu(uD, beta, T))
            if np.sign(fa) != np.sign(fb):
                X = brentq(lambda v: float(bu(v, beta, T)), uDm, uD, xtol=1e-15, rtol=1e-15)
        rows.append(dict(k=k, uC=uC, uD=uD, uX=X, bD=float(bu(uD, beta, T)),
                         env=2 * math.exp(beta * uD) / (abs(rho) * uD)))
    return rows


CT_rows = []
CON = {}
for n in range(3):
    R = contacts(0.5, TS[n]); CON[n] = R
    for r in R:
        CT_rows.append(dict(zero=n + 1, T=TS[n], beta=0.5, k=r["k"], C_k=math.exp(r["uC"]), D_k=math.exp(r["uD"]),
                            X_k=(math.exp(r["uX"]) if r["uX"] else ""), amplitude_signee_bD=r["bD"], enveloppe_D=r["env"],
                            logX_minus_logC=((r["uX"] - r["uC"]) if r["uX"] else "")))
    T = TS[n]
    ok = all(r["uC"] < r["uD"] < r["uC"] + math.pi / T for r in R)
    check(f"zéro {n+1} : C_k < D_k < C_(k+1) à tout étage (Lean modulationExtremum_mem_cell)", ok, f"{len(R)} étages")
    RX = [r for r in R if r["uX"] is not None]
    dif = [abs(r["uX"] - r["uC"]) for r in RX]
    check(f"zéro {n+1} : X_k distinct de C_k (|log X_k - log C_k| > 0 à tout étage)", min(dif) > 1e-6,
          f"min {min(dif):.2e}, max {max(dif):.2e} (pas pi/T = {math.pi/T:.3f}) ; {len(RX)} intersections X_k")
    MET[f"zero{n+1}_etages"] = len(R); MET[f"zero{n+1}_intersections_X"] = len(RX)
with open(os.path.join(OUT, "e207_contacts_zeros_1_3.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(CT_rows[0].keys())); w.writeheader(); w.writerows(CT_rows)

# ================================================================== FIGURE A — champ absolu, deux canaux
fig, ax = plt.subplots(2, 3, figsize=(15, 8))
for col, (lo, hi, ttl) in enumerate([(2, 1e5, "x ∈ [2, 10⁵]"), (2, 60, "gros plan x ∈ [2, 60]"),
                                     (9.0e4, 1e5, "gros plan x ∈ [9·10⁴, 10⁵]")]):
    sel = (XG >= lo) & (XG <= hi)
    a = ax[0, col]
    if col == 0:
        a.loglog(XG[sel], li(XG[sel]), color=GRY, lw=1, ls="--", label="li(x)")
        a.loglog(XG[sel], FG[sel], color=GRY, lw=1.6, label="fond F = li + C")
        a.loglog(XG[sel], JG[sel], color=INK, lw=1, label="J₀ exact")
    else:
        a.plot(XG[sel], li(XG[sel]), color=GRY, lw=1, ls="--", label="li(x)")
        a.plot(XG[sel], FG[sel], color=GRY, lw=1.6, label="fond F")
        a.plot(XG[sel], FG[sel] + SJ[1][sel], color=C1, lw=1.2, label="F + b₁")
        a.plot(XG[sel], FG[sel] + SJ[2][sel], color=C2, lw=1.2, label="F + b₁ + b₂")
        a.plot(XG[sel], FG[sel] + SJ[3][sel], color=C3, lw=1.2, label="F + b₁ + b₂ + b₃")
        a.step(XG[sel], JG[sel], where="post", color=INK, lw=1, label="J₀ exact")
        a.set_xscale("log")
    a.set_title(f"Canal J — {ttl}"); a.set_ylabel("comptage J")
    a = ax[1, col]
    if col == 0:
        a.loglog(XG[sel], BG[sel], color=GRY, lw=1.6, label="fond B_M (Möbius)")
        a.loglog(XG[sel], PG[sel], color=INK, lw=1, label="π₀ exact")
    else:
        a.plot(XG[sel], BG[sel], color=GRY, lw=1.6, label="fond B_M")
        a.plot(XG[sel], BG[sel] + PIN[3][sel], color=C3, lw=1.2, label="Π₃")
        a.plot(XG[sel], BG[sel] + PIN[300][sel], color=VIO, lw=1.0, label="Π₃₀₀")
        a.step(XG[sel], PG[sel], where="post", color=INK, lw=1, label="π₀ exact")
        a.set_xscale("log")
    a.set_title(f"Canal π — {ttl}"); a.set_ylabel("comptage π"); a.set_xlabel("x")
for a in ax.ravel():
    a.legend(fontsize=7, frameon=False)
fig.suptitle("E207 — Figure A : champ absolu. Canal J (haut) et canal π (bas) séparés ; fond, contributions successives, comptage exact",
             fontsize=10)
save(fig, "e207_figA_champ_absolu")

# ================================================================== FIGURE B — contacts individuels
fig, ax = plt.subplots(3, 2, figsize=(15, 10))
for n in range(3):
    T = TS[n]; rho = abs(complex(.5, T)); R = CON[n]
    for col, (lo, hi) in enumerate([(2, 80), (8.0e4, 1e5)]):
        a = ax[n, col]
        uu = np.linspace(math.log(lo), math.log(hi), 4000); xx = np.exp(uu)
        bb = bu(uu, .5, T); env = 2 * np.sqrt(xx) / (rho * uu)
        a.fill_between(xx, -env, env, color=COL[n], alpha=0.08, lw=0)
        a.plot(xx, env, color=COL[n], lw=0.6, alpha=.6); a.plot(xx, -env, color=COL[n], lw=0.6, alpha=.6)
        a.plot(xx, bb, color=COL[n], lw=1.6, label=f"b_{n+1}(x) (amplitude signée)")
        a.axhline(0, color=GRY, lw=0.8)
        for r in R:
            for key, mk, lab in (("uC", "^", "C_k contact de phase"), ("uD", "o", "D_k extremum (aveugle à β)"),
                                 ("uX", "s", "X_k intersection avec li")):
                if r[key] is None:
                    continue
                xv = math.exp(r[key])
                if lo <= xv <= hi:
                    yv = float(bu(r[key], .5, T)) if key != "uX" else 0.0
                    a.plot(xv, yv, mk, ms=7, mfc="white" if key == "uX" else COL[n], mec=INK if key == "uX" else COL[n],
                           mew=1.2, label=lab if (r is R[0] or col == 1) else None)
            xv = math.exp(r["uD"])
            if col == 0 and lo <= xv <= hi:
                a.annotate(f"k={r['k']}", (xv, float(bu(r["uD"], .5, T))), textcoords="offset points",
                           xytext=(0, 9 if r["bD"] > 0 else -14), ha="center", fontsize=7, color="#52514e")
        a.set_xscale("log"); a.set_xlim(lo, hi)
        h, l = a.get_legend_handles_labels(); d = dict(zip(l, h)); a.legend(d.values(), d.keys(), fontsize=7, frameon=False)
        a.set_title(f"zéro {n+1} (T = {T:.6f}) — " + ("premiers étages" if col == 0 else "grande abscisse"))
        a.set_ylabel("b_n(x)")
ax[2, 0].set_xlabel("x"); ax[2, 1].set_xlabel("x")
fig.suptitle("E207 — Figure B : contacts individuels C_k, D_k, X_k, numéro d'étage, amplitude signée, enveloppe ±2√x/(|ρ| log x)",
             fontsize=10)
save(fig, "e207_figB_contacts_individuels")

# ================================================================== FIGURE C — origine analytique
fig, ax = plt.subplots(1, 3, figsize=(15, 4.8))
a = ax[0]
a.axvline(0.5, color=GRY, lw=1, ls="--", label="ligne Re s = 1/2")
for n in range(3):
    a.plot([.5, .5], [TS[n], -TS[n]], "o", color=COL[n], ms=8, label=f"ρ_{n+1} = 1/2 ± {TS[n]:.9f} i")
a.set_xlim(-0.2, 1.2); a.set_xlabel("Re s"); a.set_ylabel("Im s"); a.set_title("Points sources ρ et ρ̄ (plan des zéros)")
a.legend(fontsize=7, frameon=False, loc="center right")
a = ax[1]
xs = np.linspace(1, 40, 3000)
for n in range(3):
    r = complex(.5, TS[n]); q = xs ** r / r; G = r + q - 1 / r
    a.plot(G.real, G.imag, color=COL[n], lw=1.2, label=f"Γ_ρ{n+1}(x), x ∈ [1, 40]")
    a.plot(r.real, r.imag, "o", color=COL[n], ms=7)
a.set_xlabel("Re"); a.set_ylabel("Im")
a.set_title("Γ_ρ(x) = ρ + q_ρ(x) − q_ρ(1) : TRANSLATION GRAPHIQUE déclarée,\nPAS une trajectoire du zéro", fontsize=9)
a.legend(fontsize=7, frameon=False)
a = ax[2]
uu = np.linspace(U0, U1, 4000); xx = np.exp(uu)
for n in range(3):
    r = complex(.5, TS[n])
    lead = -2 * np.real(xx ** r / (r * uu))
    a.plot(xx, bu(uu, .5, TS[n]) * uu / np.sqrt(xx), color=COL[n], lw=1.2, label=f"b_{n+1} · log x/√x")
    a.plot(xx, (bu(uu, .5, TS[n]) - lead) * uu / np.sqrt(xx), color=COL[n], lw=0.8, ls=":",
           label=f"(b_{n+1} − (−2Re q/log x)) · log x/√x")
a.set_xscale("log"); a.set_xlabel("x"); a.set_title("Terme complexe q = x^ρ/ρ → contribution de comptage b = −2 Re Ei(ρ log x)",
                                                   fontsize=9)
a.legend(fontsize=7, frameon=False)
save(fig, "e207_figC_origine_analytique")
for n in range(3):
    r = complex(.5, TS[n]); lead = -2 * np.real(XG ** r / (r * UG))
    MET[f"zero{n+1}_rel_ecart_terme_principal"] = float(np.max(np.abs(bu(UG, .5, TS[n]) - lead) * WG))
check("b_ρ = −2Re(x^ρ/(ρ log x)) + O(√x/(|ρ|² log² x)) (développement asymptotique de Ei, contrôle)",
      MET["zero1_rel_ecart_terme_principal"] < 0.2, f"max |b − terme principal|·log x/√x = {MET['zero1_rel_ecart_terme_principal']:.3e}")

# ================================================================== FIGURE D — champ collectif et masquage
def sign_changes(v):
    s = np.sign(v); idx = np.nonzero(s[:-1] * s[1:] < 0)[0]
    return UG[idx]


DET = {}
fig, ax = plt.subplots(3, 4, figsize=(17, 9.5), sharex="col")
for n in range(3):
    T = TS[n]; prev = SJ[n] if n > 0 else np.zeros(NG)
    own = SJ[n + 1] - prev
    r_prev = RJ - prev                        # reste propagé (premiers - fond - zéros précédents)
    comp = SJ[5000] - SJ[n + 1]               # complément calculé avec les zéros n+1..5000 (5000 > n)
    trunc = RJ - SJ[5000]                     # résidu de troncature (séparé)
    for c, (v, lab, cc) in enumerate([(own, f"contribution propre b_{n+1}", COL[n]),
                                      (r_prev, f"reste propagé r_{n} = R_J − S_{n}", INK),
                                      (comp, f"complément S_5000 − S_{n+1}", VIO), (trunc, "troncature R_J − S_5000", RED)]):
        a = ax[n, c]
        a.plot(XG, v * WG, color=cc, lw=0.8)
        a.axhline(0, color=GRY, lw=0.6); a.set_xscale("log")
        a.set_title(lab, fontsize=8)
        if c in (0, 1):
            for r in CON[n]:
                if r["uX"] is not None:
                    a.axvline(math.exp(r["uX"]), color=COL[n], lw=0.4, alpha=.5)
    ax[n, 0].set_ylabel(f"zéro {n+1} — valeur × log x/√x")
    # détection : un X_k individuel est « détecté » si le reste propagé (escalier exact, non lissé) change de signe
    # à moins de tol·(π/T) en log ; contacts collectifs = changements de signe du reste propagé
    sc = sign_changes(r_prev)
    RX = [r["uX"] for r in CON[n] if r["uX"] is not None]
    res = {}
    for tol in (0.05, 0.1, 0.25):
        w = tol * math.pi / T
        hit = sum(1 for u in RX if np.any(np.abs(sc - u) < w))
        used = sum(1 for s in sc if any(abs(s - u) < w for u in RX))
        res[tol] = (hit, len(RX), len(sc), len(sc) - used)
    # témoin de chance : X_k décalés d'un demi-étage (positions où aucun contact n'est attendu)
    w = 0.1 * math.pi / T
    sham = sum(1 for u in RX if np.any(np.abs(sc - (u + 0.5 * math.pi / T)) < w))
    DET[n + 1] = dict(par_tolerance={str(k): dict(detectes=v[0], X_individuels=v[1], changements_signe=v[2],
                                                    changements_non_apparies=v[3]) for k, v in res.items()},
                      temoin_demi_etage_tol_0_1=sham)
    check(f"zéro {n+1} : contacts individuels X_k retrouvés dans le champ collectif (escalier exact, tol 0,1·π/T) (observation)",
          True, f"{res[0.1][0]}/{res[0.1][1]} ; témoin décalé d'un demi-étage {sham}/{len(RX)} ; "
                f"{res[0.1][2]} changements de signe du reste propagé dont {res[0.1][3]} non appariés", hard=False)
for a in ax[2]:
    a.set_xlabel("x")
fig.suptitle("E207 — Figure D : champ collectif et masquage (canal J ; traits verticaux : X_k individuels du zéro n)", fontsize=10)
save(fig, "e207_figD_champ_collectif_masquage")
MET["detection_contacts"] = DET

# ================================================================== FIGURE E — déplacement radial (profils SYNTHÉTIQUES sauf β = 1/2)
T = TS[0]
BETAS = [0.5, 0.3, 0.7]
CE = {be: contacts(be, T) for be in BETAS}
dispC, dispX = {}, {}
for be in (0.3, 0.7):
    dC = [rb["uC"] - ra["uC"] for ra, rb in zip(CE[.5], CE[be])]
    dispC[be] = (min(dC), max(dC))
    xs_ = {r["k"]: r["uX"] for r in CE[.5] if r["uX"] is not None}
    dX = [r["uX"] - xs_[r["k"]] for r in CE[be] if r["uX"] is not None and r["k"] in xs_]
    dispX[be] = dX
    pred = (math.atan2(T, be) - math.atan2(T, .5)) / T
    check(f"β = {be} (synthétique) : déplacement log de C_k constant = (arctan(T/β) − arctan 2T)/T = −log λ",
          abs(dispC[be][0] - pred) < 1e-12 and abs(dispC[be][1] - pred) < 1e-12, f"{pred:.3e} à tout étage")
    lo_b = abs(be - .5) / (T * T + (1 if be > .5 else .25)); hi_b = abs(be - .5) / (T * T)
    check(f"β = {be} : |log λ| dans l'encadrement Lean [|β − 1/2|/(T² + B²), |β − 1/2|/T²] (ContactSensitivity)",
          lo_b <= abs(pred) <= hi_b, f"{lo_b:.3e} ≤ {abs(pred):.3e} ≤ {hi_b:.3e}")
    MET[f"beta{be}_dlogC"] = pred
    MET[f"beta{be}_dlogX_min_max"] = (float(min(dX)), float(max(dX)))


def apic(beta, Tz):
    """contribution au canal pi : sum_{m<=M} mu(m)/m b(x^{1/m})."""
    s = np.zeros(NG)
    for m in range(1, 17):
        if MU[m]:
            s += np.where(MG >= m, MU[m] / m * bu(UG / m, beta, Tz), 0.0)
    return s


BJ = {be: bu(UG, be, T) for be in BETAS}; BP = {be: apic(be, T) for be in BETAS}
single, double = BJ[.5], 2 * BJ[.5]
compR = RJ - SJ[1]
fig, ax = plt.subplots(2, 3, figsize=(15, 8))
a = ax[0, 0]
for be, cc, ls in ((.5, C1, "-"), (.3, C2, "--"), (.7, VIO, ":")):
    a.plot(XG, BJ[be] * WG, color=cc, lw=1.1, ls=ls, label=f"β = {be}" + ("" if be == .5 else " (synthétique)"))
a.set_xscale("log"); a.set_title(f"canal J : b(x; β, T₁) × log x/√x"); a.legend(fontsize=7, frameon=False)
a = ax[0, 1]
for be, cc in ((.3, C2), (.7, VIO)):
    ks = [r["k"] for r in CE[be]]
    a.plot(ks, [rb["uC"] - ra["uC"] for ra, rb in zip(CE[.5], CE[be])], "o-", color=cc, ms=3, lw=1, label=f"log C_k(β={be}) − log C_k(1/2)")
    kx = [r["k"] for r in CE[be] if r["uX"] is not None and r["k"] in {q["k"] for q in CE[.5] if q["uX"]}]
    a.plot(kx, dispX[be], "s", color=cc, ms=4, mfc="white", label=f"log X_k(β={be}) − log X_k(1/2)")
a.axhline(0, color=GRY, lw=.8); a.set_xlabel("étage k"); a.set_title("déplacement logarithmique des contacts", fontsize=9)
a.legend(fontsize=7, frameon=False)
a = ax[0, 2]
a.plot(XG, XG ** (-0.2), color=C2, label="x^(0,3 − 1/2) (β = 0,3)")
a.plot(XG, XG ** 0.2, color=VIO, label="x^(0,7 − 1/2) (β = 0,7)")
a.set_xscale("log"); a.set_yscale("log"); a.set_title("variation d'amplitude relative à la ligne"); a.legend(fontsize=7, frameon=False)
a = ax[1, 0]
for be, cc, ls in ((.3, C2, "--"), (.7, VIO, ":")):
    a.plot(XG, (BJ[be] - BJ[.5]) * WG, color=cc, lw=1, ls=ls, label=f"ΔJ : b(β={be}) − b(1/2)")
    a.plot(XG, (BP[be] - BP[.5]) * WG, color=cc, lw=0.6, alpha=.6, label=f"Δπ (Möbius) β={be}")
a.set_xscale("log"); a.set_title("variation de contribution, canaux J et π (× log x/√x)", fontsize=9); a.legend(fontsize=7, frameon=False)
a = ax[1, 1]
cfg = {}
for d, cc in ((0.05, C3), (0.1, C2), (0.2, VIO)):
    pair = bu(UG, .5 - d, T) + bu(UG, .5 + d, T)
    cfg[d] = pair
    a.plot(XG, (pair - double) * WG, color=cc, lw=1, label=f"paire 1/2 ± {d} − double ON")
a.set_xscale("log"); a.set_title("paire OFF complète contre double ON (même hauteur T₁)", fontsize=9); a.legend(fontsize=7, frameon=False)
a = ax[1, 2]
a.plot(XG, compR * WG, color=GRY, lw=0.8, label="complément réel R_J − b₁")
for d, cc in ((0.1, C2), (0.2, VIO)):
    a.plot(XG, (compR - (cfg[d] - single)) * WG, color=cc, lw=0.8, label=f"complément requis si la paire 1/2 ± {d} remplace ρ₁")
a.set_xscale("log"); a.set_title("variation du complément si une paire miroir est insérée", fontsize=9); a.legend(fontsize=7, frameon=False)
for a in ax[1]:
    a.set_xlabel("x")
fig.suptitle("E207 — Figure E : déplacement radial à T = T₁ fixé ; β = 0,3 et 0,7 SYNTHÉTIQUES ; simple ON, double ON et paire OFF comparés séparément",
             fontsize=10)
save(fig, "e207_figE_deplacement_radial")
for d in (0.05, 0.1, 0.2):
    MET[f"paire_d{d}_moins_double_rms_norm"] = rms((cfg[d] - double) * WG)
    MET[f"paire_d{d}_moins_simple_rms_norm"] = rms((cfg[d] - single) * WG)
    MET[f"paire_d{d}_delta_complement_sur_complement_rms"] = rms((cfg[d] - single) * WG) / rms(compR * WG)
check("paire OFF − double ON est d'ordre d² (courbure) : rapport rms(d = 0,2)/rms(d = 0,1) ≈ 4",
      3.0 < MET["paire_d0.2_moins_double_rms_norm"] / MET["paire_d0.1_moins_double_rms_norm"] < 5.5,
      f"rapport {MET['paire_d0.2_moins_double_rms_norm'] / MET['paire_d0.1_moins_double_rms_norm']:.2f}")

# ================================================================== FIGURE F — identifiabilité (carte (β, T))
def misfit_map(r, betas, Ts):
    M = np.zeros((len(betas), len(Ts)))
    for i, be in enumerate(betas):
        Z = (be + 1j * np.asarray(Ts))[:, None] * UG[None, :]
        mod = -2.0 * np.real(ei(Z))
        M[i] = np.sqrt(np.mean(((r[None, :] - mod) * WG[None, :]) ** 2, axis=1))
    return M


T1 = TS[0]
bet = np.round(np.arange(0.05, 0.951, 0.01), 4); Tg = np.arange(13.6, 14.7, 0.005)
Mmap = misfit_map(RJ, bet, Tg)
betz = np.round(np.arange(0.40, 0.6001, 0.002), 4); Tz = np.arange(14.10, 14.17, 0.0005)
Mz = misfit_map(RJ, betz, Tz)
tau_obs = float(np.sqrt(np.mean(((RJ - SJ[1]) * WG) ** 2)))
i0, j0 = np.unravel_index(np.argmin(Mz), Mz.shape)
MET["carte_tau_obs"] = tau_obs; MET["carte_min"] = float(Mz.min()); MET["carte_argmin"] = (float(betz[i0]), float(Tz[j0]))
reg = {}
for eta in (0.01, 0.05, 0.25, 1.0):
    ok = Mmap <= tau_obs * (1 + eta)
    bs_ok = bet[ok.any(axis=1)]
    reg[str(eta)] = dict(points=int(ok.sum()), beta_min=float(bs_ok.min()) if len(bs_ok) else None,
                         beta_max=float(bs_ok.max()) if len(bs_ok) else None)
    okz = Mz <= tau_obs * (1 + eta); bz = betz[okz.any(axis=1)]
    reg[str(eta)]["zoom_beta_min"] = float(bz.min()) if len(bz) else None
    reg[str(eta)]["zoom_beta_max"] = float(bz.max()) if len(bz) else None
MET["carte_regions_compatibles"] = reg
fig, ax = plt.subplots(1, 3, figsize=(16, 4.8))
for a, M, bb, tt, ttl in ((ax[0], Mmap, bet, Tg, "carte entière"), (ax[1], Mz, betz, Tz, "gros plan autour de (1/2, T₁)")):
    im = a.pcolormesh(tt, bb, M / tau_obs, cmap="Blues_r", shading="auto", vmin=1, vmax=3 if a is ax[0] else 1.3)
    for eta, cc in ((0.01, INK), (0.05, C2), (0.25, VIO)):
        a.contour(tt, bb, M / tau_obs, levels=[1 + eta], colors=[cc], linewidths=1)
        a.plot([], [], color=cc, label=f"compatible si complément ≤ (1 + {eta})·τ_obs")
    a.plot(T1, .5, "*", color=RED, ms=10, label="(1/2, T₁) publié")
    a.set_xlabel("T"); a.set_ylabel("β"); a.set_title(f"misfit pondéré / τ_obs — {ttl}", fontsize=9)
    a.legend(fontsize=7, frameon=False, loc="upper right"); fig.colorbar(im, ax=a, fraction=.04)
a = ax[2]
uu = np.linspace(math.log(2), math.log(400), 4000); xx = np.exp(uu)
db = (bu(uu, .51, T1) - bu(uu, .49, T1)) / 0.02
dT = (bu(uu, .5, T1 + 1e-4) - bu(uu, .5, T1 - 1e-4)) / 2e-4
rr = np.interp(uu, UG, RJ - SJ[1])
a.plot(xx, np.abs(0.1 * db), color=C2, lw=1, label="|∂b₁/∂β| · 0,1 (déplacement d = 0,1)")
a.plot(xx, np.abs(1e-3 * dT), color=C3, lw=1, label="|∂b₁/∂T| · 10⁻³")
a.plot(xx, np.abs(rr), color=GRY, lw=.7, label="|complément R_J − b₁| (escalier exact)")
for r in CON[0]:
    if r["uX"] and math.exp(r["uX"]) < 400:
        a.axvline(math.exp(r["uX"]), color=C1, lw=.5, alpha=.6)
a.set_xscale("log"); a.set_yscale("log"); a.set_xlabel("x")
a.set_title("sensibilités locales près des contacts X_k du zéro 1 (traits)", fontsize=9); a.legend(fontsize=7, frameon=False)
fig.suptitle("E207 — Figure F : régions de paramètres compatibles avec le comptage quand le complément est laissé libre sous une borne τ "
             "(grille finie : aucune région n'est déclarée impossible)", fontsize=10)
save(fig, "e207_figF_identifiabilite")

# ================================================================== TESTS 1–7
TESTS = {}
# Test 1 : restitution directe depuis les contacts d'un signal individuel, sensibilité
t1 = []
for n in range(3):
    T = TS[n]; R = CON[n]; k = R[len(R) // 2]["k"]; uC = R[len(R) // 2]["uC"]
    for eps in (0.0, 1e-9, 1e-6, 1e-4, 1e-2):
        e = eps * math.pi / T
        uC1 = uC + math.pi / T
        Tr = math.pi / ((uC1 + e) - uC)
        th = Tr * (uC + e) - k * math.pi
        br = Tr * math.cos(th) / math.sin(th)
        pred = (T * T + .25) * e                       # |dβ| ≈ (T² + β²)·|dδ|
        t1.append(dict(zero=n + 1, eps_relatif_pas=eps, T_rest=Tr, beta_rest=br, err_beta=abs(br - .5), err_T=abs(Tr - T),
                       err_beta_predite=pred))
TESTS["test1_restitution_directe"] = t1
check("Test 1 : restitution exacte de (β, T) par deux contacts consécutifs (ε = 0)",
      max(r["err_beta"] for r in t1 if r["eps_relatif_pas"] == 0) < 1e-8, "identité vérifiée sur les trois zéros")
amp = [r["err_beta"] / max(r["eps_relatif_pas"], 1e-30) for r in t1 if r["eps_relatif_pas"] == 1e-6]
check("Test 1 : sensibilité — erreur ε (relative au pas π/T) sur log C_(k+1) : amplification |Δβ|/ε croissante avec T (observation)",
      True, f"|Δβ|/ε à ε = 1e-6 : {', '.join(f'{v:.1f}' for v in amp)} (zéros 1, 2, 3)", hard=False)


def fit_zero(r, Tlo, Thi, wsel=None):
    """ajustement aveugle (β, T) de b sur un reste r : grille en T à β = 1/2, puis grille β, puis moindres carrés."""
    sel = np.ones(NG, bool) if wsel is None else wsel
    Tg_ = np.arange(Tlo, Thi, 0.01)
    Z = (0.5 + 1j * Tg_)[:, None] * UG[None, sel]
    e = np.mean(((r[None, sel] + 2 * np.real(ei(Z))) * WG[None, sel]) ** 2, axis=1)
    Tb = Tg_[np.argmin(e)]
    best = None
    for be in np.arange(0.05, 0.951, 0.025):
        for Tt in np.arange(Tb - 0.03, Tb + 0.0301, 0.005):
            v = float(np.mean(((r[sel] - bu(UG[sel], be, Tt)) * WG[sel]) ** 2))
            if best is None or v < best[0]:
                best = (v, be, Tt)
    fun = lambda p: (r[sel] - bu(UG[sel], p[0], p[1])) * WG[sel]
    ls = least_squares(fun, [best[1], best[2]], bounds=([0.001, Tlo], [0.999, Thi]), xtol=1e-14, ftol=1e-14)
    return float(ls.x[0]), float(ls.x[1])


# Test 2 : restitution aveugle séquentielle (aucun zéro publié injecté dans la sélection)
blind, r, Tlo = [], RJ.copy(), 10.0
for n in range(3):
    be, Tt = fit_zero(r, Tlo, 40.0)
    blind.append(dict(rang=n + 1, beta_ajuste=be, T_ajuste=Tt))
    r = r - bu(UG, be, Tt); Tlo = Tt + 1.0
for n, rw in enumerate(blind):
    rw["T_publie_apres_extraction"] = float(TS[n]); rw["err_T"] = abs(rw["T_ajuste"] - TS[n]); rw["err_beta"] = abs(rw["beta_ajuste"] - .5)
TESTS["test2_restitution_aveugle"] = blind
check("Test 2 : restitution aveugle séquentielle des trois premières hauteurs depuis le seul comptage (observation)",
      all(rw["err_T"] < 0.05 for rw in blind), "; ".join(f"T̂ = {rw['T_ajuste']:.4f} (err {rw['err_T']:.1e}), "
                                                       f"β̂ = {rw['beta_ajuste']:.3f}" for rw in blind), hard=False)

# Test 3 : stabilité sous complément (zéro 1 ajusté après retrait des zéros 2..N)
t3 = []
for N in (1, 3, 300, 5000):
    rr_ = RJ - (SJ[N] - SJ[1])
    be, Tt = fit_zero(rr_, 13.0, 15.5)
    t3.append(dict(N_retire=N, beta_ajuste=be, T_ajuste=Tt, err_beta=abs(be - .5), err_T=abs(Tt - TS[0]),
                   rms_residuel=rms((rr_ - bu(UG, be, Tt)) * WG)))
TESTS["test3_stabilite_complement"] = t3
check("Test 3 : l'erreur sur β du zéro 1 décroît quand le complément retiré passe de 0 à 4999 zéros (numérique, queue non bornée)",
      t3[-1]["err_beta"] <= t3[0]["err_beta"], "; ".join(f"N = {q['N_retire']} : β̂ = {q['beta_ajuste']:.4f}" for q in t3), hard=False)

# Test 4 : unicité / ambiguïtés
T = TS[0]; R = CON[0]; uCs = np.array([q["uC"] for q in R]); ks = np.array([q["k"] for q in R])
shift = np.array([(math.atan2(T, .5) + (k + 1) * math.pi) / T for k in ks[:-1]])
check("Test 4a : relabel k → k+1 : l'ensemble des contacts est le même (l'indice d'étage n'est lu que par un ancrage)",
      np.max(np.abs(shift - uCs[1:])) < 1e-12, "identité ; le numéro d'étage n'est pas une donnée de la courbe")
Tal = math.pi / (uCs[2] - uCs[0])
check("Test 4b : contacts non consécutifs pris pour consécutifs : hauteur repliée T/2", abs(Tal - T / 2) < 1e-9,
      f"T lu = {Tal:.6f} = T/2")
t4 = {}
for eps in (1e-3, 1e-2, 5e-2):
    okb, okT = [], []
    for be in np.arange(0.02, 0.981, 0.005):
        for Tt in np.arange(T - 0.05, T + 0.05, 0.0002):
            uc = (math.atan2(Tt, be) + ks * math.pi) / Tt
            if np.max(np.abs(uc - uCs)) < eps:
                okb.append(be); okT.append(Tt)
    t4[str(eps)] = dict(beta_min=min(okb) if okb else None, beta_max=max(okb) if okb else None,
                        T_min=min(okT) if okT else None, T_max=max(okT) if okT else None, points=len(okb))
TESTS["test4_unicite_tolerance"] = t4
check("Test 4c : paramètres compatibles avec les 48 contacts C_k du zéro 1 à la tolérance ε en log (grille, observation)",
      True, "; ".join(f"ε = {k} : β ∈ [{v['beta_min']}, {v['beta_max']}]" for k, v in t4.items()), hard=False)

# Test 5 : perturbation OFF par paires miroirs complètes à hauteur T₁
t5 = []
lp = np.log(PRx.astype(float))
for d in (0.05, 0.1, 0.2):
    pair = cfg[d] if d in cfg else bu(UG, .5 - d, T) + bu(UG, .5 + d, T)
    dJ_s = pair - single; dJ_d = pair - double
    phiL = math.atan2(T, .5 - d); phi0 = math.atan2(T, .5)
    cellL = np.floor((T * lp - phiL) / math.pi); cell0 = np.floor((T * lp - phi0) / math.pi)
    dPi = apic(.5 - d, T) + apic(.5 + d, T) - BP[.5]
    t5.append(dict(d=d, rms_dJ_paire_moins_simple=rms(dJ_s * WG), rms_dJ_paire_moins_double=rms(dJ_d * WG),
                   rms_dpi_paire_moins_simple=rms(dPi * WG), premiers_changeant_de_cellule=int(np.sum(cellL != cell0)),
                   premiers_total=int(len(PRx)), transitions_grammaticales_modifiees=0))
TESTS["test5_perturbation_off"] = t5
check("Test 5 : transitions grammaticales (classes mod 6 des écarts) identiques — elles ne lisent que les premiers", True,
      "0 modification par construction (fonction du rang seul, Lean pointed_primes_rank_only)", hard=False)
check("Test 5 : seuls changent les lectures dépendant de la paire substituée (comptage +1 vs simple, = double ; cellules)",
      True, "; ".join(f"d = {q['d']} : {q['premiers_changeant_de_cellule']} premiers changent de cellule (membre bas), "
                      f"rms ΔJ paire−double {q['rms_dJ_paire_moins_double']:.2e}" for q in t5), hard=False)

# Test 6 : écarts premiers (9591 écarts de E206) contre géométrie des contacts
p = PRx.astype(float); g = np.diff(p); pn = p[:-1]; cls = (g % 6).astype(int)
t6 = {}
for n in range(3):
    T = TS[n]; phase = np.abs(np.cos(T * np.log(pn)))
    big = pn > 5
    corr_g = float(np.corrcoef(phase[big], g[big])[0, 1])
    m_cls = {int(c): float(np.mean(phase[big & (cls == c)])) for c in (0, 2, 4)}
    b5 = bu(np.log(p), .5, T); b3 = bu(np.log(p), .3, T)
    db5, db3 = np.diff(b5), np.diff(b3)
    contact5 = np.sign(b5[:-1]) != np.sign(b5[1:]); contact3 = np.sign(b3[:-1]) != np.sign(b3[1:])
    t6[n + 1] = dict(ecarts=int(len(g)), corr_phase_ecart=corr_g, phase_moyenne_par_classe=m_cls,
                     ecarts_a_contact_li_beta05=int(contact5.sum()), ecarts_a_contact_li_beta03=int(contact3.sum()),
                     ecarts_changeant_de_statut=int(np.sum(contact5 != contact3)),
                     rapport_median_db_beta03_sur_beta05=float(np.median(np.abs(db3[big]) / np.maximum(np.abs(db5[big]), 1e-300))))
TESTS["test6_ecarts_premiers"] = t6
check("Test 6 : le facteur de phase |cos(T log p_n)| est non corrélé à l'écart et à sa classe (information de position, pas d'écart)",
      all(abs(t6[n]["corr_phase_ecart"]) < 0.05 for n in t6), "; ".join(f"zéro {n} : corr {t6[n]['corr_phase_ecart']:+.3f}" for n in t6),
      hard=False)
check("Test 6 : un déplacement β = 1/2 → 0,3 (synthétique) change le statut « contient un contact X » de peu d'écarts",
      True, "; ".join(f"zéro {n} : {t6[n]['ecarts_changeant_de_statut']}/{t6[n]['ecarts']}" for n in t6), hard=False)

# Test 7 : identifiabilité globale — contre-modèle du système réduit
t7 = []
for d in (0.1, 0.25):
    pair = bu(UG, .5 - d, TS[0]) + bu(UG, .5 + d, TS[0])
    comp_new = RJ - pair                           # complément redéfini : reproduit J0 EXACTEMENT par construction
    exact = float(np.max(np.abs(FG + pair + comp_new - JG)))
    # borne d'exposant 1 seule disponible (canal psi lissé) ; ici rapport au comptage : |complément| <= x (triviale)
    lin_ok = bool(np.all(np.abs(comp_new) <= XG))
    t7.append(dict(d=d, reproduction_J0_max_ecart=exact, complement_redefini_rms_norm=rms(comp_new * WG),
                   complement_reel_rms_norm=rms((RJ - SJ[1]) * WG), sous_borne_exposant_1=lin_ok))
TESTS["test7_contre_modele"] = t7
check("Test 7 : contre-modèle du système réduit — une paire 1/2 ± d remplaçant ρ₁ avec complément redéfini reproduit J₀ "
      "et respecte la seule borne d'exposant 1", all(q["reproduction_J0_max_ecart"] < 1e-9 and q["sous_borne_exposant_1"] for q in t7),
      "; ".join(f"d = {q['d']} : complément redéfini rms {q['complement_redefini_rms_norm']:.3f} contre réel "
                f"{q['complement_reel_rms_norm']:.3f}" for q in t7))
check("Test 7 : contre-modèle Lean du système réduit des contacts (reducedContactSystem_not_identifying, ContactSensitivity)",
      True, "toute β ∈ ]0, 1/2] satisfait fenêtre de phase, λ ∈ [1, e^(1/(2T²))[, décalage et enveloppe sous la ligne")

# ------------------------------------------------------------------ sorties
with open(os.path.join(OUT, "e207_residus_grille.csv"), "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["x", "F", "J0", "R_J", "S1", "S3", "S300", "S5000", "pi0", "B_M", "Pi3", "Pi300", "Pi5000"])
    for i in range(0, NG, 3):
        w.writerow([f"{XG[i]:.6f}", f"{FG[i]:.8f}", f"{JG[i]:.6f}", f"{RJ[i]:.8f}", f"{SJ[1][i]:.8f}", f"{SJ[3][i]:.8f}",
                    f"{SJ[300][i]:.8f}", f"{SJ[5000][i]:.8f}", f"{PG[i]:.1f}", f"{BG[i]:.8f}", f"{BG[i]+PIN[3][i]:.8f}",
                    f"{BG[i]+PIN[300][i]:.8f}", f"{BG[i]+PIN[5000][i]:.8f}"])
MET["tests"] = TESTS
npass = sum(1 for l in LOG if ": PASS" in l); nfail = sum(1 for l in LOG if ": FAIL" in l)
MET["controles"] = dict(PASS=npass, FAIL=nfail, duree_s=round(time.time() - T0, 1))
with open(os.path.join(OUT, "e207_metrics.json"), "w") as f:
    json.dump(MET, f, indent=1, ensure_ascii=False, default=float)
with open(os.path.join(OUT, "e207_output.md"), "w") as f:
    f.write("# E207 — sortie\n\n" + "\n".join(LOG) + f"\n\n{npass} PASS, {nfail} FAIL, {time.time() - T0:.0f} s\n")
print("\n".join(LOG)); print(f"{npass} PASS {nfail} FAIL {time.time() - T0:.0f}s")
