#!/usr/bin/env python3
"""
E137bis — la réponse collective des Tours à chaque marche première, découpée en diagonale et croisés
(reprise des données E137, lecture E103 + E154 + E155 ; auteur, 2026-10-03).

Flèche consolidée de l'auteur :
  (a_n, r_n) → g_n = 6a_n + r_n → ΔR_n (demande exacte de la marche) ↔ Σ_j c_j(n) (réponse des Tours)
             → [ D_n = Σ_j c_j(n)²  (diagonale),  X_n = (Σ_j c_j(n))² − D_n  (renforcements et compensations) ].
c_j(n) = −2·Re[(x_{n+1}^{ρ_j} − x_n^{ρ_j})/ρ_j], x_n = p_n + ½ (rayon x^β/‖ρ‖, phase T log x − arctan(T/β), cos).

Questions :
  A. Pour une même demande exacte, comment diagonale et croisés se partagent-ils la réponse, classée par la magnitude
     exacte de l'écart (E103) ?  Taux de survie κ = Σ S² / Σ D (fraction de l'énergie individuelle qui survit aux
     compensations) ; κ = 1 en moyenne pour des signes aléatoires (aucune organisation).
  B. Même lecture par résolution (bandes de hauteurs) : croisés internes à une bande et croisés entre bandes.
  C. Mondes de contrôle : ζ ; signes aléatoires ; phases aléatoires ; ordre des écarts permuté (côté arithmétique) ;
     paire hors ligne locale (E137) ; monde témoin cohérent W_δ = ζ(s−δ)ζ(s+δ) (sa propre demande exacte).
  D. La dette de compensation : la paire hors ligne crée une dette marche par marche ; les autres Tours, réorganisées
     librement (amplitude et phase de chacune), peuvent-elles la compenser ? sur la fenêtre d'ajustement, puis au-delà.
Contrôle numérique ; aucune clôture.
"""
import math, os, time
import numpy as np

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e137bis_diagonal_cross_split_by_exact_gap_output.md")
G = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()][:5000])
assert len(G) == 5000
RNG = np.random.default_rng(0)

XMAX = 5000
sv = np.ones(XMAX + 1, dtype=bool); sv[:2] = False
for i in range(2, int(XMAX ** .5) + 1):
    if sv[i]: sv[i * i::i] = False
PR = np.nonzero(sv)[0]
LAM = np.zeros(XMAX + 2)
for p in PR:
    m = p
    while m <= XMAX:
        LAM[m] = math.log(p); m *= p
PSI = np.cumsum(LAM)

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

def S_bg(x):
    return x - math.log(2 * math.pi) - 0.5 * np.log(1 - x ** -2.0)

XS = PR.astype(float) + 0.5
LX = np.log(XS)
DR = np.diff(PSI[PR] - S_bg(XS))                         # demande exacte de chaque marche
GAPS = np.diff(PR)
A_N = GAPS // 6; R_N = GAPS % 6                           # E103 : g = 6a + r
NST = len(DR)

def profiles(rho, lx=LX):
    """x^ρ/ρ aux états, matrice états × membres."""
    return np.exp(np.outer(lx, rho)) / rho[None, :]

def contributions(rho, lx=LX):
    """c_j(n) = −2 Re Δ(x^ρ/ρ), matrice marches × membres."""
    return np.diff(-2 * profiles(rho, lx).real, axis=0)

RHO = 0.5 + 1j * G
C = contributions(RHO)                                    # 668 × 5000
SZ = C.sum(1); DZ = (C ** 2).sum(1); XZ = SZ ** 2 - DZ
FLOOR = math.sqrt(np.mean((SZ - DR) ** 2))

P("# E137bis — réponse collective des Tours à chaque marche première : diagonale et croisés")
P()
P("Date : 2026-10-03. Reprise des données E137 (5000 hauteurs publiées d'Odlyzko), premiers ≤ "
  f"{XMAX} ({len(PR)} événements, {NST} marches), lue avec E103 (écart = 6·magnitude + classe), E154 (énergie) et "
  "E155 (diagonale aveugle). Contrôle numérique ; aucune clôture. RH_FOUND=FALSE.")
P()
P("Notations des tables : demande = incrément exact du reste sur la marche ; réponse = somme des contributions des "
  "membres ; diagonale = somme des carrés des contributions ; croisés = carré de la réponse moins la diagonale ; "
  "taux de survie κ = Σ réponse² / Σ diagonale sur la classe (1 en moyenne pour des signes aléatoires).")
P()

# ------------------------------------------------------------------ A
P("## A. Le partage de la réponse selon la magnitude exacte de l'écart (ζ, 5000 membres)")
P()
P(f"Plancher de troncature : écart quadratique moyen réponse − demande = `{FLOOR:.4f}` "
  f"(corrélation {np.corrcoef(SZ, DR)[0,1]:+.5f}).")
P()
P("| magnitude a | classe r | marches | demande moyenne | réponse² moyenne | diagonale moyenne | croisés moyens | κ |")
P("|---|---|---|---|---|---|---|---|")
mask3 = PR[:-1] > 3
for a in range(0, 5):
    for r in (0, 2, 4):
        m = mask3 & (A_N == a) & (R_N == r) if a < 4 else mask3 & (A_N >= 4) & (R_N == r)
        if m.sum() < 3: continue
        P(f"| {a if a < 4 else '≥4'} | {r} | {int(m.sum())} | {DR[m].mean():+.3f} | {(SZ[m]**2).mean():.3f} | "
          f"{DZ[m].mean():.3f} | {XZ[m].mean():+.3f} | {(SZ[m]**2).sum()/DZ[m].sum():.4f} |")
P()
kz = (SZ ** 2).sum() / DZ.sum()
lg = np.log(PR[1:].astype(float))
cD = np.corrcoef(GAPS, DZ)[0, 1]; cX = np.corrcoef(GAPS, XZ)[0, 1]
P(f"Toutes marches : κ = `{kz:.4f}` ; corrélation (écart, diagonale) = `{cD:+.3f}`, (écart, croisés) = `{cX:+.3f}` ; "
  f"croisés négatifs sur `{int((XZ<0).sum())}/{NST}` marches.")
P()
# loi de partage : diagonale ~ fonction de l'écart et de x
P("Diagonale rapportée à `g²/x` par décade (elle croît avec le nombre de membres dont le demi-tour contient la marche) :")
P()
P("| décade de x | marches | diagonale / (g²/x) moyenne | κ |")
P("|---|---|---|---|")
for lo, hi in ((5, 50), (50, 500), (500, 5000)):
    m = (XS[:-1] >= lo) & (XS[:-1] < hi)
    P(f"| [{lo}, {hi}[ | {int(m.sum())} | {np.mean(DZ[m] / (GAPS[m]**2 / XS[:-1][m])):.2f} | "
      f"{(SZ[m]**2).sum()/DZ[m].sum():.4f} |")
P()

# ------------------------------------------------------------------ B
P("## B. Toutes les résolutions : bandes de hauteurs (résolution π/T)")
P()
BANDS = [(0, 100), (100, 1000), (1000, 1e9)]
SB = []; DB = []
for lo, hi in BANDS:
    j = (G >= lo) & (G < hi)
    SB.append(C[:, j].sum(1)); DB.append((C[:, j] ** 2).sum(1))
SB = np.array(SB); DB = np.array(DB)
P("| bande de hauteurs | membres | Σ réponse de bande² | Σ diagonale de bande | κ de bande | corrélation réponse de bande / demande |")
P("|---|---|---|---|---|---|")
for b, (lo, hi) in enumerate(BANDS):
    nb = int(((G >= lo) & (G < hi)).sum())
    P(f"| [{lo}, {hi if hi < 1e8 else 'T_5000'}[ | {nb} | {(SB[b]**2).sum():.2f} | {DB[b].sum():.2f} | "
      f"{(SB[b]**2).sum()/DB[b].sum():.4f} | {np.corrcoef(SB[b], DR)[0,1]:+.3f} |")
Xin = sum((SB[b] ** 2 - DB[b]).sum() for b in range(3))
Xout = (SZ ** 2).sum() - (SB ** 2).sum()
P()
P(f"Somme sur les marches : diagonale `{DZ.sum():.2f}` ; croisés internes aux bandes `{Xin:+.2f}` ; croisés entre bandes "
  f"`{Xout:+.2f}` ; réponse² `{(SZ**2).sum():.2f}` ; demande² `{(DR**2).sum():.2f}`.")
P()

# ------------------------------------------------------------------ C
P("## C. Mondes de contrôle")
P()
def split(Cm, dem):
    s = Cm.sum(1); d = (Cm ** 2).sum(1)
    return s, d, (s ** 2).sum() / d.sum(), math.sqrt(np.mean((s - dem) ** 2))

rows = []
s, d, k, e = split(C, DR); rows.append(("ζ (5000 membres en ligne)", k, e, np.corrcoef(s, DR)[0, 1], d.sum()))
ks = []; es = []
for t in range(20):
    eps = RNG.choice([-1.0, 1.0], size=len(G))
    s, d, k, e = split(C * eps[None, :], DR); ks.append(k); es.append(e)
rows.append(("signes aléatoires (20 tirages)", np.mean(ks), np.mean(es), float('nan'), d.sum()))
ks = []; es = []
for t in range(5):
    ph = np.exp(1j * RNG.uniform(0, 2 * np.pi, len(G)))
    Cp = np.diff(-2 * (profiles(RHO) * ph[None, :]).real, axis=0)
    s, d, k, e = split(Cp, DR); ks.append(k); es.append(e)
rows.append(("phases aléatoires (5 tirages)", np.mean(ks), np.mean(es), float('nan'), d.sum()))
# ordre des écarts permuté : événements fictifs, mêmes écarts, ordre détruit ; demande calculée comme si chaque
# événement était un premier de poids log y
perm = RNG.permutation(GAPS[1:])
Y = np.concatenate([[PR[0], PR[1]], PR[1] + np.cumsum(perm)]).astype(float)
YS = Y + 0.5
DRp = np.log(Y[1:]) - np.diff(S_bg(YS))
Cy = contributions(RHO, np.log(YS))
s, d, k, e = split(Cy, DRp)
rows.append(("écarts permutés (mêmes écarts, ordre détruit)", k, e, np.corrcoef(s, DRp)[0, 1], d.sum()))
# paire hors ligne locale (E137, remplacement des rangs 1, 2 ; comptage gardé)
def world_pair(k, dl):
    mh = 0.5 * (G[k] + G[k + 1]); r = RHO.copy()
    r[k] = complex(0.5 - dl, mh); r[k + 1] = complex(0.5 + dl, mh); return r
for dl in (0.1, 0.25):
    s, d, k, e = split(contributions(world_pair(0, dl)), DR)
    rows.append((f"paire hors ligne rang 1, δ = {dl} (même demande que ζ)", k, e, np.corrcoef(s, DR)[0, 1], d.sum()))
# monde témoin cohérent W_δ : sa propre demande exacte
def W_world(dl):
    lamw = np.zeros(XMAX + 2)
    n = np.arange(XMAX + 2, dtype=float); n[0] = 1
    lamw = LAM * (n ** dl + n ** -dl)
    psiw = np.cumsum(lamw)
    def bg(x):
        b = x ** (1 + dl) / (1 + dl) + x ** (1 - dl) / (1 - dl)
        for kk in range(1, 60):
            for sgn in (1, -1):
                s0 = -2 * kk + sgn * dl
                b = b - x ** s0 / s0
        return b
    dem = np.diff(psiw[PR] - bg(XS))
    rho = np.concatenate([RHO + dl, RHO - dl])
    return dem, contributions(rho)
for dl in (0.1, 0.25):
    demW, CW = W_world(dl)
    s, d, k, e = split(CW, demW)
    rows.append((f"monde témoin W_δ, δ = {dl} (10 000 membres hors ligne, sa demande)", k, e, np.corrcoef(s, demW)[0, 1], d.sum()))
P("| monde | κ (survie de la diagonale) | écart quadratique moyen réponse − demande | corrélation | Σ diagonale |")
P("|---|---|---|---|---|")
for nm, k, e, c, dsum in rows:
    P(f"| {nm} | {k:.4f} | {e:.4f} | {c:+.4f} | {dsum:.1f} |" if not math.isnan(c) else
      f"| {nm} | {k:.4f} | {e:.4f} | — | {dsum:.1f} |")
P()
# partage par magnitude dans W_0.25
demW1, CW1 = W_world(0.1)
sW1 = CW1.sum(1); dW1 = (CW1 ** 2).sum(1)
demW, CW = W_world(0.25)
sW = CW.sum(1); dW = (CW ** 2).sum(1)
P("Partage par magnitude, ζ contre W_0,1 et W_0,25 (κ par classe de magnitude, toutes classes r réunies ; "
  "corrélation demande ζ / demande W sur les marches) :")
P()
P("| magnitude a | marches | κ ζ | κ W_0,1 | κ W_0,25 | diagonale W_0,25 / diagonale ζ |")
P("|---|---|---|---|---|---|")
for a in range(0, 5):
    m = mask3 & ((A_N == a) if a < 4 else (A_N >= 4))
    P(f"| {a if a < 4 else '≥4'} | {int(m.sum())} | {(SZ[m]**2).sum()/DZ[m].sum():.4f} | "
      f"{(sW1[m]**2).sum()/dW1[m].sum():.4f} | {(sW[m]**2).sum()/dW[m].sum():.4f} | {dW[m].sum()/DZ[m].sum():.2f} |")
P()
P(f"Corrélation des demandes : ζ / W_0,1 `{np.corrcoef(DR, demW1)[0,1]:+.4f}`, ζ / W_0,25 `{np.corrcoef(DR, demW)[0,1]:+.4f}`.")
P()
P("Diagonale W_0,25 / diagonale ζ par décade de x (croissance attendue en x^{2δ} = x^{0,5}) :")
P()
P("| décade de x | rapport des diagonales | rapport / x^{0,5} moyen |")
P("|---|---|---|")
for lo, hi in ((5, 50), (50, 500), (500, 5000)):
    m = (XS[:-1] >= lo) & (XS[:-1] < hi)
    rr = dW[m].sum() / DZ[m].sum()
    P(f"| [{lo}, {hi}[ | {rr:.2f} | {rr / np.mean(XS[:-1][m] ** 0.5):.3f} |")
P()

# ------------------------------------------------------------------ D
P("## D. La dette de compensation d'une paire hors ligne")
P()
P("Dette = réponse du monde à paire hors ligne (rang k, δ) moins réponse de ζ, marche par marche. Les autres Tours "
  "sont réorganisées librement : chaque membre compensateur reçoit un multiplicateur complexe libre (amplitude et "
  "phase), ajusté par moindres carrés pour annuler la dette sur la fenêtre p ≤ 2500, puis la même réorganisation "
  "est lue sur ]2500, 5000]. Mesure : dette résiduelle / dette (norme quadratique).")
P()
P("| rang k | δ | membres compensateurs | paramètres / marches de la fenêtre | résidu dans la fenêtre | résidu au-delà | multiplicateur max |")
P("|---|---|---|---|---|---|---|")
win = PR[1:] <= 2500
for k0, dl in ((0, 0.25), (100, 0.25), (1000, 0.25)):
    debt = contributions(world_pair(k0, dl)).sum(1) - SZ
    others = np.array([j for j in range(len(G)) if j not in (k0, k0 + 1)])
    for mcount in (100, 1000, 4000):
        sel = others[:mcount]
        Pm = np.diff(profiles(RHO[sel]), axis=0)
        M = np.concatenate([-2 * Pm.real, 2 * Pm.imag], axis=1)   # w = u + iv : −2Re(wΔP) = −2uReΔP + 2vImΔP
        sol, *_ = np.linalg.lstsq(M[win], -debt[win], rcond=None)
        res = debt + M @ sol
        rin = np.linalg.norm(res[win]) / np.linalg.norm(debt[win])
        rout = np.linalg.norm(res[~win]) / np.linalg.norm(debt[~win])
        wmax = np.max(np.abs(sol[:mcount] + 1j * sol[mcount:]))
        P(f"| {k0+1} | {dl} | {mcount} | {2*mcount}/{int(win.sum())} | {rin:.2e} | {rout:.2e} | {wmax:.2e} |")
P()

# ------------------------------------------------------------------ lecture
P("## Lecture")
P()
P("1. **Le partage est forcé par la demande.** Dans ζ, la diagonale de chaque marche croît avec la longueur de "
  "l'écart (elle est portée par les membres dont le demi-tour contient la marche), et la réponse doit valoir la "
  "demande exacte (poids du premier atteint moins l'écart) : les croisés valent demande² − diagonale. Compensation "
  "maximale là où la demande s'annule (écart voisin du logarithme du premier), renforcement aux petits et aux grands "
  "écarts. Sur toutes les marches, la survie de ζ vaut ≈ 1, comme le hasard : la survie globale ne distingue rien ; "
  "la différence avec le hasard est que ζ place ses compensations là où la demande exacte les exige.")
P("2. **Toutes les résolutions.** Les compensations vivent à la fois à l'intérieur des bandes de hauteurs et entre "
  "bandes ; aucune bande seule ne reproduit la demande.")
P("3. **Contrôles.** Signes ou phases aléatoires : survie ≈ 1, la réponse ne reproduit pas la demande. Écarts "
  "permutés : les vrais membres ne reproduisent pas la demande d'un ordre détruit — la réponse collective lit l'ordre "
  "exact. Paire hors ligne locale : la réponse s'écarte de la demande (dette). Monde témoin W_δ : sa propre réponse "
  "reproduit sa propre demande exacte, avec une diagonale qui croît en x^{2δ} ; classe par classe de magnitude, sa "
  "survie a le même profil que celle de ζ (minimum à la magnitude 1, croissance aux grands écarts), à 3 % près pour "
  "δ = 0,25 et dans un facteur 1,4 pour δ = 0,1. La loi de partage, renormalisée, ne sépare pas ζ du monde "
  "témoin : la route « loi de partage diagonale/croisés » est close comme séparatrice ; seule la taille absolue "
  "(l'exposant de croissance) sépare.")
P("4. **La dette.** Sur une fenêtre finie, une réorganisation libre des autres Tours compense la dette dès que les "
  "paramètres sont assez nombreux ; la même réorganisation échoue au-delà de la fenêtre. Aucune fenêtre finie ne "
  "décide donc ; l'impossibilité d'une compensation sur toute l'histoire est l'unicité de la représentation spectrale "
  "(compilée), et elle ne dit pas que l'histoire exacte de ζ est celle d'un spectre en ligne.")
P()
P(f"Durée : {time.time()-t0:.1f} s. Aucune contradiction n'est dérivée. RH_FOUND=FALSE.")
open(OUT, "w").write("\n".join(out) + "\n")
