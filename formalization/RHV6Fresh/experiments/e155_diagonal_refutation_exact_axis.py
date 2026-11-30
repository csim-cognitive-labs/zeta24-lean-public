#!/usr/bin/env python3
"""E155 — tentative de réfutation de E154 sur l'axe algébrique exact, sans Li (auteur, 2026-10-02).

Réorientation de l'auteur :
  * Li est un fond macroscopique de comptage, une moyenne ; il ne définit le contenu d'aucune cellule. Les objets
    locaux sont exacts : contacts (cos Θ = ±1, sin Θ = 0), cellules ]C_k, C_{k+1}] de rapport e^{π/T}, rayon
    x^β/‖ρ‖, premiers, poids Λ, écarts g_n = log(p_{n+1}/p_n) = Λ(p_{n+1}) − Λ(p_n).
  * Le même écart exact est lu trois fois : phase T·g, logarithme d'amplitude β·g, logarithme d'énergie 2β·g.
  * Question décisive : la diagonale Λ² (et le support, la densité, les écarts) contient-elle assez d'information
    pour contrôler le transfert « énergie de cellule / diagonale » à toutes les résolutions π/T ?
    Trois niveaux de « taille exacte » : |w| = Λ, w² = Λ², w = Λ ; le troisième EST zêta (−ζ'/ζ), il ne fournit
    aucun témoin ; les deux premiers fournissent des témoins.
Panneaux :
  A. Télescopage : l'accumulation radiale sur une chaîne d'écarts exacts ne dépend que des extrémités
     (même valeur pour une chaîne aux écarts permutés) ; c'est le facteur d'amplitude x^{2d} déjà compilé.
  B. Exposition aux contacts : au contact propre, |cos| = 1 et l'énergie du terme vaut le carré du rayon ;
     exposant de l'énergie du reste échantillonnée aux contacts propres, ζ contre témoin cohérent.
  C. Mondes de contrôle (même support premier sauf Cramér) : signes aléatoires (|w| = Λ), signes cohérents
     (|w| = Λ, membres hors ligne β₀ ± iT₀ et β₀ réel), écarts permutés par blocs (ordre détruit
     progressivement), Cramér. Diagonale, exposant de l'énergie logarithmique, transfert Tr à toutes les
     résolutions π/T_j et par décade.
"""
import math, os, time
import numpy as np
import mpmath as mp

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e155_diagonal_refutation_exact_axis_output.md")
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()])
assert len(T) == 300
XMAX = 10 ** 7
mp.mp.dps = 30
out = []
P = out.append

s = np.ones(XMAX + 1, dtype=bool); s[:2] = False
for i in range(2, int(XMAX ** .5) + 1):
    if s[i]: s[i * i::i] = False
PR = np.nonzero(s)[0].astype(np.float64)
del s
pp, pw = [], []
for p in PR[PR <= int(XMAX ** .5) + 1]:
    q = int(p) * int(p)
    while q <= XMAX: pp.append(float(q)); pw.append(math.log(p)); q *= int(p)
PP, PW = np.array(pp), np.array(pw)


def world(ev_primes, w_primes=None):
    ev = np.concatenate([ev_primes, PP])
    w = np.concatenate([np.log(ev_primes) if w_primes is None else w_primes, PW])
    o = np.argsort(ev, kind="stable")
    return ev[o], w[o]


EV, LW = world(PR)
ISPOW = ~np.isin(EV, PR)


def nld(z):
    return mp.diff(mp.zeta, z) / mp.zeta(z)


c_m1 = float(nld(-1))


def bg_zeta(x):
    v = x / 2 - math.log(2 * math.pi) + c_m1 / x
    for k in range(1, 40):
        v = v - x ** (-2.0 * k) / (2 * k * (2 * k - 1))
    return v


def smoothed(ev, w, x):
    c0, c1 = np.cumsum(w), np.cumsum(w * ev)
    i = np.searchsorted(ev, x, side="left")
    a = np.where(i > 0, c0[np.maximum(i - 1, 0)], 0.0)
    b = np.where(i > 0, c1[np.maximum(i - 1, 0)], 0.0)
    return a - b / x


U = np.linspace(math.log(10.0), math.log(XMAX - 1), 200001)
X = np.exp(U) * (1 + 1e-9 * math.pi)
dU = U[1] - U[0]


def energy_exponent(A, lo=1e4, hi=1e7):
    """Exposant local : pente de log ∫_{demi-décade} A(e^u)² du (insensible au poids des petites valeurs de x)."""
    g = A * A
    E = np.concatenate([[0.0], np.cumsum((g[1:] + g[:-1]) / 2 * dU)])
    ed = np.arange(math.log(lo), math.log(hi) + 1e-9, math.log(10) / 2)
    Ei = np.interp(ed, U, E)
    return np.polyfit((ed[1:] + ed[:-1]) / 2, np.log(np.diff(Ei)), 1)[0]


rng = np.random.default_rng(0)

P("# E155 — tentative de réfutation de E154 sur l'axe algébrique exact (sans Li)\n")
P(f"Premiers ≤ {XMAX:.0e} et puissances de premiers, poids exacts, 300 hauteurs d'Odlyzko. Script : "
  "`e155_diagonal_refutation_exact_axis.py`. Aucune moyenne de comptage (Li) n'entre dans les mesures : chaque "
  "cellule est l'intervalle exact entre deux contacts, chaque masse de fond est la largeur exacte de la cellule.\n")

# ---------- A ----------
P("## A. Le même écart exact lu trois fois ; télescopage sur une chaîne\n")
g = np.diff(np.log(PR))
dL = np.diff(np.log(PR))
P(f"Sur les {len(g)} écarts consécutifs ≤ 10⁷ : max |g_n − (Λ(p_(n+1)) − Λ(p_n))| = {np.max(np.abs(g - dL)):.1e} "
  "(identité exacte). Lecture verticale (T/π)·g_n, radiale β·g_n, énergétique 2β·g_n.\n")
P("| hauteur | écart premier fixé (p, p') | demi-tours (T/π)·g | radial β = 1/2 | radial témoin 1/2 + 0,1 | énergie 2β·g en ligne |")
P("|---|---|---|---|---|---|")
for j in (1, 100, 300):
    for (a, b) in ((2, 3), (1000003, 1000033)):
        gg = math.log(b / a)
        P(f"| T_{j} = {T[j-1]:.2f} | ({a}, {b}) | {T[j-1]*gg/math.pi:.4f} | {0.5*gg:.5f} | {0.6*gg:.5f} | {gg:.5f} |")
P("\nÀ écart fixé, le nombre de demi-tours croît comme la hauteur : la Tour sur-résout le même axe discret ; la "
  "lecture radiale de ce même écart ne dépend pas de la hauteur.\n")
lo_i, hi_i = np.searchsorted(PR, 1e6), np.searchsorted(PR, 1e7) - 1
d = 0.1
chain = PR[lo_i:hi_i + 1]
acc = np.sum(2 * d * np.diff(np.log(chain)))
gs = np.diff(np.log(chain)).copy(); rng.shuffle(gs)
acc_shuf = np.sum(2 * d * gs)
P(f"Chaîne des {len(chain)} premiers de [10⁶, 10⁷] : écart radial miroir cumulé Σ 2d·g_n = {acc:.12f} ; "
  f"2d·log(p_b/p_a) = {2*d*math.log(chain[-1]/chain[0]):.12f} ; même somme sur les écarts permutés = {acc_shuf:.12f}. "
  "L'accumulation radiale sur les écarts exacts est le facteur d'amplitude des extrémités ; aucun écart "
  "intermédiaire, aucun ordre n'y laisse de trace. C'est la translation rigide (facteur x^{2d}) déjà compilée, "
  "pas une contrainte nouvelle.\n")

# ---------- C (mondes) ----------
P("## C. Mondes de contrôle : la diagonale contrôle-t-elle le transfert ?\n")
WORLDS = {}
WORLDS["ζ (poids exacts)"] = (EV, LW, True)
eps = rng.choice([-1.0, 1.0], size=len(LW))
WORLDS["signes aléatoires (|w| = Λ)"] = (EV, LW * eps, False)
T0 = T[0]
for b0 in (0.8, 0.65):
    q = 0.5 * EV ** (b0 - 1) * (1 - np.cos(T0 * np.log(EV)))
    sg = np.where(rng.random(len(EV)) < q, -1.0, 1.0)
    WORLDS[f"signes cohérents β₀ = {b0} (|w| = Λ)"] = (EV, LW * sg, True)
gaps = np.diff(PR)
for B in (10, 1000, 100000):
    gp = gaps.copy()
    for k in range(0, len(gp), B):
        blk = gp[k:k + B]; rng.shuffle(blk); gp[k:k + B] = blk
    pr_s = np.concatenate([[PR[0]], PR[0] + np.cumsum(gp)])
    WORLDS[f"écarts permutés par blocs de {B}"] = world(pr_s) + (True,)
nn = np.arange(3, XMAX + 1, dtype=np.float64)
keep = rng.random(len(nn)) < 1 / np.log(nn)
WORLDS["Cramér (densité seule)"] = (nn[keep], np.log(nn[keep]), True)
del nn, keep

P("Signes cohérents : chaque poids garde sa valeur absolue exacte Λ(n) ; le signe vaut −1 avec probabilité "
  f"½·n^(β₀−1)·(1 − cos(T₀ log n)), T₀ = T_1 = {T0:.4f}. Espérance du poids : Λ(n)·(1 − n^(β₀−1)(1 − cos(T₀ log n))), "
  "série de Dirichlet = −ζ'/ζ(s) − (−ζ'/ζ)(s + 1 − β₀) + ½[(−ζ'/ζ)(s + 1 − β₀ − iT₀) + (−ζ'/ζ)(s + 1 − β₀ + iT₀)] : "
  "pôles en β₀ et β₀ ± iT₀, membres hors ligne. Même support, |w| = Λ, w² = Λ² exactement : la diagonale est "
  "identique à celle de ζ, terme à terme.\n")


def cell_tr(ev, w, Tj, lo, hi, dens):
    ph = math.atan(2 * Tj)
    k0 = math.ceil((Tj * math.log(lo) - ph) / math.pi); k1 = math.floor((Tj * math.log(hi) - ph) / math.pi)
    C = np.exp((ph + np.arange(k0, k1 + 1) * math.pi) / Tj)
    c0 = np.concatenate([[0.0], np.cumsum(w)]); c2 = np.concatenate([[0.0], np.cumsum(w * w)])
    i = np.searchsorted(ev, C, side="right")
    Sw = np.diff(c0[i]); Sw2 = np.diff(c2[i])
    G = Sw - (C[1:] - C[:-1]) * dens
    return np.mean(G ** 2) / np.mean(Sw2)


P("| monde | Σw²/(x log x) à 10⁷ | exposant local de ∫A(e^u)² du par demi-décade, [10⁴, 10⁷] | max |A|/√(x log x) sur [10⁴, 10⁷] |")
P("|---|---|---|---|")
for name, (ev, w, dens) in WORLDS.items():
    c2 = np.sum(w[ev <= XMAX] ** 2)
    S = smoothed(ev, w, X)
    if dens:
        if not hasattr(cell_tr, "BG"):
            cell_tr.BG = np.array([bg_zeta(v) for v in X])
        A = S - cell_tr.BG
    else:
        A = S
    m = (X >= 1e4)
    sup = np.max(np.abs(A[m]) / np.sqrt(X[m] * np.log(X[m])))
    P(f"| {name} | {c2/(XMAX*math.log(XMAX)):.4f} | {energy_exponent(A):.4f} | {sup:.2f} |")
P("\nζ : exposant 1 (critique) ; un membre de partie réelle β₀ impose 2β₀ (signes cohérents 0,8 : 1,58). Pour les "
  "mondes aléatoires (signes, écarts permutés, Cramér) l'exposant est celui d'une seule trajectoire et n'est pas "
  "significatif ; la colonne de droite dit la taille : bornée (ordre 1) pour les signes aléatoires et Cramér, "
  "très grande pour les écarts permutés sur de longs blocs (dérive de marche aléatoire : la position du n-ième "
  "événement s'écarte de l'ordre de √B écarts).\n")

P("### Transfert Tr = ⟨G²⟩/⟨Σ_cellule w²⟩ aux résolutions π/T_j (cellules exactes de la Tour de ligne)\n")
P("G = Σ_cellule w − largeur exacte de la cellule (fond de densité 1 ; 0 pour les signes aléatoires).\n")
JS = (1, 10, 30, 100, 200, 300)
DEC = (1e4, 1e5, 1e6)
P("| monde | " + " | ".join(f"T_{j}" for j in JS) + " | pente de Tr par décade (T_100) |")
P("|---|" + "---|" * len(JS) + "---|")
TRS = {}
for name, (ev, w, dens) in WORLDS.items():
    row = []
    for j in JS:
        row.append(np.mean([cell_tr(ev, w, T[j - 1], lo, 10 * lo, 1.0 if dens else 0.0) for lo in DEC]))
    dec = [cell_tr(ev, w, T[99], lo, 10 * lo, 1.0 if dens else 0.0) for lo in DEC]
    sl = math.log10(dec[-1] / dec[0]) / 2
    TRS[name] = (row, dec)
    P(f"| {name} | " + " | ".join(f"{v:.3f}" for v in row) + f" | {sl:+.3f} ({', '.join(f'{v:.2f}' for v in dec)}) |")

P("\nLecture :")
P("* ζ : Tr nettement sous 1 à toutes les résolutions mesurées (0,05 à 0,29), sans croissance par décade : plus "
  "régulier que le hasard.")
P("* Signes aléatoires et Cramér : Tr voisin de 1 (variance de Poisson), borné, plat : le hasard est critique ; "
  "détruire l'ordre localement ne fait pas exploser le transfert, il ramène au niveau poissonnien.")
P("* Écarts permutés : blocs de 10, Tr identique à ζ (l'ordre interne de dix écarts ne compte pas) ; blocs de "
  "1000, Tr monte vers le niveau poissonnien aux résolutions fines ; blocs de 100 000, Tr explose aux résolutions "
  "grossières (15 à T_1) et redescend vers 1 aux résolutions fines : une réorganisation à longue portée est "
  "invisible à résolution fine et énorme à résolution grossière. Même distribution d'écarts, même diagonale à "
  "0,2 % près, transfert non borné : le contrôle doit tenir à toutes les résolutions, grossières comprises.")
P("* Signes cohérents : même support, même diagonale terme à terme, |w| = Λ ; Tr explose (β₀ = 0,8 : 92 à T_1, "
  "croissance +0,43 par décade à T_100) et l'énergie prend l'exposant 2β₀. La diagonale ne contrôle pas le "
  "transfert.\n")

# ---------- B ----------
P("## B. Exposition aux contacts propres (sinus, cosinus, carré)\n")
P("Au contact propre de la Tour (β, T), Θ = kπ : sin Θ = 0, cos Θ = ±1, la projection réelle du terme vaut ± son "
  "rayon et son énergie le carré du rayon, x^{2β}/(β² + T²) (compilé, terme propre). Échantillonnage du reste non lissé "
  "Σ_{n ≤ x} w(n) − (x − log 2π) (sa phase est celle de la Tour ; le lissage la décale) aux contacts propres, comparé aux milieux de cellule (Θ = kπ + π/2, cos Θ = 0).\n")
P("| monde | Tour lue | exposant de ⟨A²⟩ aux contacts, [10³, 10⁷] | aux milieux | rapport contacts/milieux |")
P("|---|---|---|---|---|")
for name, beta, key in (("ζ", 0.5, "ζ (poids exacts)"), ("signes cohérents β₀ = 0,8", 0.8, "signes cohérents β₀ = 0.8 (|w| = Λ)")):
    ev, w, dens = WORLDS[key]
    ph = math.atan(T0 / beta)
    k0 = math.ceil((T0 * math.log(1e3) - ph) / math.pi); k1 = math.floor((T0 * math.log(9.9e6) - ph) / math.pi)
    kk = np.arange(k0, k1 + 1)
    Cc = np.exp((ph + kk * math.pi) / T0); Cm = np.exp((ph + (kk + 0.5) * math.pi) / T0)
    cw = np.cumsum(w)
    raw = lambda x: cw[np.searchsorted(ev, x, side="right") - 1] - (x - math.log(2 * math.pi))
    Ac, Am = raw(Cc), raw(Cm)
    ec = np.polyfit(np.log(Cc), np.log(Ac ** 2 + 1e-300), 1)[0]
    em = np.polyfit(np.log(Cm), np.log(Am ** 2 + 1e-300), 1)[0]
    P(f"| {name} | (β = {beta}, T_1) | {ec:.3f} | {em:.3f} | {np.mean(Ac**2)/np.mean(Am**2):.2f} |")
P("\nPour un terme seul, l'exposition au contact est exacte (compilée) : la projection réelle vaut le rayon. Dans "
  "le reste entier, la Tour d'un seul membre n'isole pas ce membre : dans ζ le membre T_1 n'est qu'un terme "
  "parmi tous (rapport contacts/milieux < 1) ; dans le monde cohérent l'exposant 2β₀ se lit aux contacts comme aux "
  "milieux, porté par le membre réel. L'échantillonnage aux contacts est une lecture, pas un mécanisme.\n")

P("## Verdict\n")
P("* A : l'accumulation radiale miroir sur les écarts exacts se télescope en facteur d'amplitude des extrémités ; "
  "écarts et ordre n'y laissent aucune trace ; aucune contrainte nouvelle (identité compilée).")
P("* C : la diagonale (|w| = Λ, w² = Λ²), le support, la densité et la distribution des écarts ne contrôlent pas "
  "le transfert. Deux témoins : signes cohérents (même support, même diagonale terme à terme, membres hors ligne, "
  "exposant 2β₀, Tr croissant) ; écarts permutés sur de longs blocs (même distribution d'écarts, Tr non borné aux "
  "résolutions grossières). La route « diagonale petite + transfert ⟹ énergie critique » de E154 reste vraie comme "
  "implication, mais la diagonale n'apporte rien au transfert : la pièce manquante n'est pas une borne quadratique, "
  "c'est une loi de corrélation des poids signés exacts, à toutes les résolutions.")
P("* Ce que les mondes séparent : ordre détruit localement → Tr ≈ 1 (poissonnien, critique) ; ζ → Tr nettement "
  "sous 1, sans croissance ; organisation cohérente ou dérive à longue portée → Tr non borné. Le troisième niveau "
  "(w = Λ exactement) est zêta elle-même : aucun témoin n'y existe sans contre-exemple ; la loi cherchée doit lire "
  "ce qui fixe à la fois les signes et l'ordre des événements, c'est-à-dire la structure multiplicative (le produit "
  "d'Euler), à toutes les résolutions des Tours.\n")
P(f"Temps : {time.time() - t0:.1f} s.")
open(OUT, "w").write("\n".join(out) + "\n")
print("\n".join(out))
