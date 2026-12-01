#!/usr/bin/env python3
"""E206 — Registre d'un écart de premiers dans le canal de comptage : enveloppe de chaque contribution, contacts sur li,
partage du reste entre zéros précédents, zéro suivant et zéros au-dessus (auteur, 2026-10-12).

Questions de l'auteur :
  (1) relier les contacts sur li de chaque zéro à leur contribution à l'enveloppe des écarts ;
  (2) relier le reste d'un écart laissé au prochain zéro au reste déjà comblé par les zéros précédents et par ceux qui le
      suivent.

Objets (canal de comptage, vrais zéros d'Odlyzko, 5000, beta = 1/2, m = 1) :
  * écart n : [p_n, p_{n+1}] entre deux premiers consécutifs, x <= XMAX ; valeurs aux premiers au MILIEU des sauts (J0) ;
  * fond F = li - log 2 + int_x^inf dt/(t(t^2-1) log t) ; reste R_J = J0 - F ; contribution b_j = -2 Re Ei(rho_j log x) ;
  * pour le passage vers le zéro l = n (départ e = n-1) :
      dP   = incrément de S_{n-1}   (déjà comblé par les zéros PRÉCÉDENTS),
      dfib = incrément de b_n       (part du ZÉRO SUIVANT),
      dQ   = dR - dS_n              (zéros AU-DESSUS + troncature au-delà de 5000),
      U    = dR - dP                (reste NON comblé par le passé = dfib + dQ, identité) ;
  * enveloppe de l'écart (Lean PrimeGapLedger, gap_modulation_le_envelope) : |dfib| <= 2 p_n^{beta-1} g_n / log p_n,
    g_n = 6 m_n + a_n (gapCountingEnvelope_grammar) ;
  * contacts de b_n dans l'écart : extrema D_k = exp((pi/2 + k pi)/T) (aveugles à beta) et contacts avec l'axe li X_k
    (racines de b_n ; changement de signe de b_n entre p_n et p_{n+1} = nombre impair de contacts) ;
  * fenêtres de 12/24/36 écarts consécutifs (incréments télescopés, Lean prime_gap_ledger_window) ;
  * rupture HYPOTHÉTIQUE (jamais un vrai zéro) : zéro n remplacé par la paire beta = 1/2 - d et 1/2 + d à la même hauteur ;
    défaut sur l'écart = dfib_hyp - dfib, comparé à |dQ| et à l'enveloppe.
  * Lean §3 : Delta(pi - li_2) sur l'écart encadré par 1 - g/log p_n et 1 - g/log p_{n+1}.

Le canal lissé psi (seule représentation démontrée dans Lean) porte la même identité de partage (prime_gap_ledger) ;
la formule explicite du canal J n'est PAS dans Lean : tout ce qui suit est observation numérique.
"""
import os, math, json, time
import numpy as np
import mpmath as mp
from scipy.special import exp1
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

T0 = time.time()
mp.mp.dps = 20
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e206_prime_gap_ledger")
os.makedirs(OUT, exist_ok=True)
TS = np.loadtxt(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt"))
assert len(TS) == 5000
XMAX = 1.0e5
NL = 12                      # passages étudiés : zéro suivant l = 1..12
BETA = 0.5
LOG, MEAS = [], {}


def check(label, cond, detail, hard=True):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    if hard:
        assert cond, label


def ei(z):
    return -exp1(-z) + 1j * np.pi * np.sign(np.imag(z))


def bvals(u, beta, T):
    return -2.0 * np.real(ei((beta + 1j * T) * u))


# ------------------------------------------------------------------ arithmétique exacte
def sieve(N):
    s = np.ones(N + 1, dtype=bool); s[:2] = False
    for i in range(2, int(N ** .5) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


PR = sieve(int(XMAX))
P = PR.astype(float)
NPR = len(P)
U = np.log(P)
# J0 aux premiers, milieu des sauts
PP = []
for p in PR.tolist():
    q, k = p, 1
    while q <= XMAX:
        PP.append((q, 1.0 / k)); q *= p; k += 1
PP.sort()
PPq = np.array([a for a, _ in PP], float); PPw = np.array([c for _, c in PP])
CJ = np.concatenate([[0], np.cumsum(PPw)])
idx = np.searchsorted(PPq, P - 1e-9)
J0 = CJ[idx] + 0.5 * PPw[idx]
assert np.all(np.abs(PPq[idx] - P) < 1e-9)
LI = np.array([float(mp.li(v)) for v in P])
TAIL = np.array([float(mp.quad(lambda t: 1 / (t * (t * t - 1) * mp.log(t)), [v, mp.inf])) for v in P])
FB = LI - math.log(2) + TAIL
RJ = J0 - FB
G = np.diff(P)                                   # écarts g_n
pn, pn1 = P[:-1], P[1:]
dR = np.diff(RJ)
ENV = 2 * pn ** (BETA - 1) * G / np.log(pn)      # Lean gapCountingEnvelope (beta = 1/2)

# contributions individuelles des NL+1 premiers zéros, et somme des 5000 (par blocs)
BIND = np.array([bvals(U, BETA, TS[j]) for j in range(NL + 1)])
S5000 = np.zeros(NPR)
envmax = 0.0
for j0 in range(0, 5000, 200):
    Bk = -2.0 * np.real(ei((BETA + 1j * TS[j0:j0 + 200])[:, None] * U[None, :]))
    S5000 += Bk.sum(0)
    envmax = max(envmax, float(np.max(np.abs(np.diff(Bk, axis=1)) / ENV[None, :])))
check("Lean gap_modulation_le_envelope : |Delta b_j| <= 2 p_n^{-1/2} g_n / log p_n, 5000 zéros x tous les écarts",
      envmax <= 1 + 1e-9, f"rapport max {envmax:.4f} sur {NPR - 1} écarts x 5000 zéros (x <= {XMAX:.0e})")
MEAS["rapport_enveloppe_max_5000"] = envmax
TRUNC = RJ - S5000
check("formule explicite du canal J tronquée à 5000 zéros (observation)", True,
      f"RMS(R_J - S_5000) aux premiers = {np.sqrt(np.mean(TRUNC ** 2)):.3f} ; RMS(R_J) = {np.sqrt(np.mean(RJ ** 2)):.3f}",
      hard=False)

# grammaire : magnitude et classe
mag = (G // 6).astype(int); cls = (G % 6).astype(int)
ok = np.all(G == 6 * mag + cls)
check("Lean gapCountingEnvelope_grammar : g = 6 m + a sur tous les écarts", bool(ok), f"{len(G)} écarts")
big = pn > 3
floor = np.where(cls == 0, 6, cls)
check("Lean primeGap_ge_classFloor : g >= plancher(a) pour p_n > 3", bool(np.all(G[big] >= floor[big])),
      f"classes présentes {sorted(set(cls[big].tolist()))}")

# Lean §3 : déficit pi - li_2 sur l'écart
li2 = LI - float(mp.li(2))
pic = np.arange(1, NPR + 1, dtype=float)
dDef = np.diff(pic - li2)
lo = 1 - G / np.log(pn); hi = 1 - G / np.log(pn1)
check("Lean countingDeficit_gap_bounds : 1 - g/log p_n <= Delta(pi - li_2) <= 1 - g/log p_{n+1}",
      bool(np.all((dDef >= lo - 1e-9) & (dDef <= hi + 1e-9))), f"{len(G)} écarts")

# ------------------------------------------------------------------ registre par passage
rows, summary = [], []
CUM = np.cumsum(BIND, axis=0)
for n in range(1, NL + 1):
    T = TS[n - 1]
    SP = CUM[n - 2] if n >= 2 else np.zeros(NPR)        # zéros précédents 1..n-1
    bn = BIND[n - 1]
    dP = np.diff(SP); dfib = np.diff(bn); dQ = dR - dP - dfib; Un = dR - dP
    # identité (vérification) : U = dfib + dQ
    assert np.max(np.abs(Un - dfib - dQ)) < 1e-12
    # contacts dans l'écart
    nD = np.floor((T * U[1:] - math.pi / 2) / math.pi) - np.floor((T * U[:-1] - math.pi / 2) / math.pi)
    xsign = np.sign(bn[1:]) != np.sign(bn[:-1])            # nombre impair de contacts X_k
    m = np.abs(dfib) > 1e-12
    # intérieur de l'écart (sauts aux extrémités exclus) : la somme des zéros est continue entre p_n et p_{n+1}
    dRo = (CJ[idx[1:]] - CJ[idx[:-1] + 1]) - np.diff(FB)
    Uo = dRo - dP; dQo = Uo - dfib
    sauts = dR - dRo
    # relation contact / enveloppe : |Delta b_n|/env ~ |cos(T log p_n)| (b_n' proportionnelle à cos(T log x))
    ccos = float(np.corrcoef(np.abs(dfib) / ENV, np.abs(np.cos(T * np.log(pn))))[0, 1])
    sgn = float(np.mean(np.sign(Un[m]) == np.sign(dfib[m])))
    corr = float(np.corrcoef(Un, dfib)[0, 1])
    rQ = np.median(np.abs(dQ[m]) / np.abs(dfib[m]))
    rE = float(np.median(np.abs(dfib) / ENV)); rEmax = float(np.max(np.abs(dfib) / ENV))
    fill = float(np.sum(dfib * Un) / np.sum(dfib * dfib))   # coefficient de régression de U sur la fibre
    withD, noD = nD > 0, nD == 0
    sh = lambda msk: float(np.median(np.abs(dfib[msk]) / ENV[msk])) if msk.any() else float("nan")
    rec = dict(zero=n, T=float(T), ecarts=int(len(G)), signe_U_fibre=sgn, corr_U_fibre=corr,
               mediane_Q_sur_fibre=float(rQ), mediane_fibre_sur_env=rE, max_fibre_sur_env=rEmax,
               regression_U_sur_fibre=fill,
               ecarts_avec_extremum=int(withD.sum()), ecarts_avec_contact_li=int(xsign.sum()),
               fibre_sur_env_avec_extremum=sh(withD), fibre_sur_env_sans_extremum=sh(noD),
               fibre_sur_env_avec_contact_li=sh(xsign), fibre_sur_env_sans_contact_li=sh(~xsign),
               corr_fibre_env_cos=ccos,
               sauts_mediane=float(np.median(sauts)), U_moins_sauts_mediane_abs=float(np.median(np.abs(Uo))),
               signe_U_fibre_interieur=float(np.mean(np.sign(Uo[m]) == np.sign(dfib[m]))),
               corr_U_fibre_interieur=float(np.corrcoef(Uo, dfib)[0, 1]),
               mediane_Q_sur_fibre_interieur=float(np.median(np.abs(dQo[m]) / np.abs(dfib[m]))),
               mediane_Q_sur_fibre_interieur_sur_sqrtp=float(np.median(np.abs(dQo[m]) / np.abs(dfib[m]) / np.sqrt(pn[m]))))
    # fenêtres 12/24/36 (télescopées)
    for w in (12, 24, 36):
        K = (len(G) // w) * w
        Uw = Un[:K].reshape(-1, w).sum(1); fw = dfib[:K].reshape(-1, w).sum(1); Qw = dQ[:K].reshape(-1, w).sum(1)
        Ew = ENV[:K].reshape(-1, w).sum(1)
        mm = np.abs(fw) > 1e-12
        # télescopage (Lean prime_gap_ledger_window)
        tel = np.max(np.abs(fw - (bn[w:K + 1:w] - bn[0:K:w])))
        assert tel < 1e-9
        rec[f"signe_U_fibre_w{w}"] = float(np.mean(np.sign(Uw[mm]) == np.sign(fw[mm])))
        rec[f"corr_U_fibre_w{w}"] = float(np.corrcoef(Uw, fw)[0, 1])
        rec[f"mediane_Q_sur_fibre_w{w}"] = float(np.median(np.abs(Qw[mm]) / np.abs(fw[mm])))
        rec[f"mediane_fibre_sur_env_w{w}"] = float(np.median(np.abs(fw) / Ew))
    # rupture hypothétique
    for d in (0.1, 0.25):
        bh = bvals(U, 0.5 - d, T) + bvals(U, 0.5 + d, T)
        dh = np.diff(bh)
        defect = dh - dfib
        rec[f"rupture_d{d}_defaut_sur_Q_med"] = float(np.median(np.abs(defect) / np.maximum(np.abs(dQ), 1e-15)))
        rec[f"rupture_d{d}_part_ecarts_defaut_gt_Q"] = float(np.mean(np.abs(defect) > np.abs(dQ)))
        rec[f"rupture_d{d}_defaut_sur_env_med"] = float(np.median(np.abs(defect) / ENV))
        low = bvals(U, 0.5 - d, T); envlow = 2 * pn ** (0.5 - d - 1) * G / np.log(pn)
        rec[f"rupture_d{d}_membre_bas_sous_env_ON"] = bool(np.all(np.abs(np.diff(low)) <= ENV * (1 + 1e-9)))
        rec[f"rupture_d{d}_membre_bas_sous_env_propre"] = bool(np.all(np.abs(np.diff(low)) <= envlow * (1 + 1e-9)))
    summary.append(rec)
    if n <= 3:
        for i in range(len(G)):
            if pn[i] <= 3000:
                rows.append(dict(zero=n, p_n=int(pn[i]), p_n1=int(pn1[i]), g=int(G[i]), magnitude=int(mag[i]), classe=int(cls[i]),
                                 dR=dR[i], dP_passe=dP[i], U_non_comble=Un[i], dfibre=dfib[i], dQ_futur=dQ[i],
                                 enveloppe=ENV[i], extrema_D=int(nD[i]), contact_li=bool(xsign[i])))
    globals()[f"_dat{n}"] = (dP, dfib, dQ, Un, nD, xsign)

for rec in summary:
    check(f"zéro {rec['zero']} : |Delta b_n| <= enveloppe de l'écart (Lean)", rec["max_fibre_sur_env"] <= 1 + 1e-9,
          f"max {rec['max_fibre_sur_env']:.3f}, médiane {rec['mediane_fibre_sur_env']:.3f}")
    for d in (0.1, 0.25):
        check(f"zéro {rec['zero']}, d = {d} : membre bas hypothétique sous l'enveloppe ON (Lean gap_envelope_le_onLine_of_low)",
              rec[f"rupture_d{d}_membre_bas_sous_env_ON"], "tous les écarts")

import csv
with open(os.path.join(OUT, "e206_registre_ecarts_z1_z3.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)
with open(os.path.join(OUT, "e206_resume_passages.json"), "w") as f:
    json.dump(dict(mesures=MEAS, passages=summary), f, indent=1)

# ------------------------------------------------------------------ figures
COL = ["#1f5fbf", "#d1495b", "#2e9e5b"]
fig, axs = plt.subplots(3, 1, figsize=(13, 11), sharex=True)
for n in (1, 2, 3):
    dP, dfib, dQ, Un, nD, xs = globals()[f"_dat{n}"]
    msk = pn <= 3000
    ax = axs[n - 1]
    ax.fill_between(pn[msk], -ENV[msk], ENV[msk], color="0.88", step="post", label="enveloppe de l'écart ±2p^{-1/2}g/log p (Lean)")
    ax.plot(pn[msk], Un[msk], ".", ms=3, color="0.35", label="U = reste non comblé par les zéros précédents")
    ax.plot(pn[msk], dfib[msk], "-", lw=1.1, color=COL[n - 1], label=f"part du zéro suivant Δb_{n}")
    ax.plot(pn[msk], dQ[msk], ".", ms=2, color="#e69f00", alpha=.6, label="part des zéros au-dessus ΔQ")
    xc = pn[msk][xs[msk]]
    ax.plot(xc, np.zeros_like(xc), "|", ms=9, color="k", label="écart contenant un contact sur li (X_k)")
    ax.set_xscale("log"); ax.set_ylabel("incrément sur l'écart")
    ax.set_title(f"passage vers le zéro {n} (T = {TS[n-1]:.3f})", loc="left", fontsize=11)
    if n == 1:
        ax.legend(fontsize=8, ncol=2, loc="upper right")
axs[-1].set_xlabel("p_n (écart [p_n, p_{n+1}])")
fig.suptitle("E206 (1) — registre de chaque écart : reste non comblé = part du zéro suivant + part des zéros au-dessus", fontsize=12)
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e206_fig1_registre_ecarts.png"), dpi=130); plt.close(fig)

fig, axs = plt.subplots(1, 3, figsize=(15, 5))
for n in (1, 2, 3):
    dP, dfib, dQ, Un, nD, xs = globals()[f"_dat{n}"]
    ax = axs[n - 1]
    ax.plot(dfib[~xs] / ENV[~xs], Un[~xs] / ENV[~xs], ".", ms=2, color="0.6", label="écart sans contact sur li")
    ax.plot(dfib[xs] / ENV[xs], Un[xs] / ENV[xs], ".", ms=3, color=COL[n - 1], label="écart avec contact sur li")
    lim = np.percentile(np.abs(Un / ENV), 99)
    ax.plot([-1, 1], [-1, 1], "k--", lw=.8)
    ax.set_xlim(-1.05, 1.05); ax.set_ylim(-lim, lim)
    ax.set_xlabel(f"Δb_{n} / enveloppe"); ax.set_ylabel("U / enveloppe")
    ax.set_title(f"zéro {n}", loc="left"); ax.legend(fontsize=8)
fig.suptitle("E206 (2) — reste non comblé par le passé contre part du zéro suivant, rapportés à l'enveloppe de l'écart", fontsize=12)
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e206_fig2_non_comble_contre_fibre.png"), dpi=130); plt.close(fig)

fig, axs = plt.subplots(1, 2, figsize=(14, 5))
ns = [r["zero"] for r in summary]
ax = axs[0]
ax.plot(ns, [r["mediane_Q_sur_fibre"] for r in summary], "o-", label="écart")
for w in (12, 24, 36):
    ax.plot(ns, [r[f"mediane_Q_sur_fibre_w{w}"] for r in summary], "o-", label=f"fenêtre {w} écarts")
ax.set_yscale("log"); ax.set_xlabel("zéro suivant n"); ax.set_ylabel("médiane |ΔQ| / |Δb_n|")
ax.set_title("part des zéros au-dessus rapportée à la part du zéro suivant", loc="left", fontsize=10); ax.legend(fontsize=8)
ax = axs[1]
ax.plot(ns, [r["signe_U_fibre"] for r in summary], "o-", label="écart")
for w in (12, 24, 36):
    ax.plot(ns, [r[f"signe_U_fibre_w{w}"] for r in summary], "o-", label=f"fenêtre {w}")
ax.axhline(.5, color="k", lw=.7, ls=":")
ax.set_xlabel("zéro suivant n"); ax.set_ylabel("part des signes communs (U, Δb_n)")
ax.set_title("le reste non comblé porte-t-il le signe du zéro suivant ?", loc="left", fontsize=10); ax.legend(fontsize=8)
fig.suptitle("E206 (3) — partage du reste par passage, écart et fenêtres 12/24/36", fontsize=12)
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e206_fig3_partage_par_passage.png"), dpi=130); plt.close(fig)

fig, axs = plt.subplots(1, 2, figsize=(14, 5))
ax = axs[0]
for d, c in ((0.1, "#7b3294"), (0.25, "#c2a5cf")):
    ax.plot(ns, [r[f"rupture_d{d}_part_ecarts_defaut_gt_Q"] for r in summary], "o-", color=c, label=f"d = {d}")
ax.set_xlabel("zéro n remplacé (hypothèse)"); ax.set_ylabel("part des écarts où |défaut| > |ΔQ|")
ax.set_title("une rupture hypothétique se lit-elle au-dessus de la part des zéros au-dessus ?", loc="left", fontsize=10)
ax.legend(fontsize=8)
ax = axs[1]
dP, dfib, dQ, Un, nD, xs = _dat1
for d, c in ((0.1, "#7b3294"), (0.25, "#c2a5cf")):
    bh = bvals(U, 0.5 - d, TS[0]) + bvals(U, 0.5 + d, TS[0])
    ax.plot(pn, np.abs(np.diff(bh) - dfib) / ENV, ".", ms=1.5, color=c, label=f"|défaut|/enveloppe, d = {d}")
ax.plot(pn, np.abs(dQ) / ENV, ".", ms=1.2, color="#e69f00", alpha=.5, label="|ΔQ|/enveloppe")
ax.set_xscale("log"); ax.set_yscale("log"); ax.set_xlabel("p_n"); ax.legend(fontsize=8)
ax.set_title("zéro 1 : défaut d'une paire hypothétique contre part des zéros au-dessus", loc="left", fontsize=10)
fig.suptitle("E206 (4) — rupture HYPOTHÉTIQUE (paire 1/2 ± d à la hauteur du zéro n), jamais un vrai zéro", fontsize=12)
fig.tight_layout(); fig.savefig(os.path.join(OUT, "e206_fig4_rupture_hypothetique.png"), dpi=130); plt.close(fig)

# ------------------------------------------------------------------ sortie
with open(os.path.join(OUT, "e206_output.md"), "w") as f:
    f.write(f"# E206 — registre des écarts de premiers (canal de comptage)\n\n{NPR - 1} écarts, x <= {XMAX:.0e}, 5000 zéros, "
            f"durée {time.time() - T0:.0f} s.\n\n## Contrôles\n\n" + "\n".join(LOG) + "\n\n## Passages\n\n")
    keys = ["zero", "signe_U_fibre", "corr_U_fibre", "mediane_Q_sur_fibre", "signe_U_fibre_interieur",
            "corr_U_fibre_interieur", "mediane_Q_sur_fibre_interieur", "mediane_Q_sur_fibre_interieur_sur_sqrtp",
            "mediane_fibre_sur_env", "corr_fibre_env_cos",
            "ecarts_avec_contact_li", "fibre_sur_env_avec_contact_li", "fibre_sur_env_sans_contact_li",
            "signe_U_fibre_w36", "mediane_Q_sur_fibre_w36", "rupture_d0.1_part_ecarts_defaut_gt_Q",
            "rupture_d0.25_part_ecarts_defaut_gt_Q"]
    f.write("| " + " | ".join(keys) + " |\n|" + "---|" * len(keys) + "\n")
    for r in summary:
        f.write("| " + " | ".join(f"{r[k]:.3f}" if isinstance(r[k], float) else str(r[k]) for k in keys) + " |\n")
print("\n".join(LOG))
print(json.dumps(summary[:3], indent=1))
print(f"durée {time.time() - T0:.0f} s")
