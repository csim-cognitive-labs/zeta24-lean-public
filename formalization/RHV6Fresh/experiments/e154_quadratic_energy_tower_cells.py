#!/usr/bin/env python3
"""E154 — énergie quadratique du reste, cellules de Tour, diagonale arithmétique (auteur, 2026-10-02).

Cadre (deux messages de l'auteur) :
  * cible : POIDS EXACTS ⟹ BORNE QUADRATIQUE CRITIQUE DU RESTE ⟹ θ* = 1/2 ; pas « moyenne quadratique ⟺ RH » ;
  * le carré transforme l'amplitude en énergie positive et double l'exposant radial ; les compensations deviennent
    des termes croisés ; ceux de fréquences distinctes s'éteignent en moyenne en u = log x, PAS le paquet miroir
    (même hauteur T) ;
  * E151 fixe l'échelle (cellule de Tour, largeur logarithmique π/T), β fixe l'amplitude : énergie du reste par
    cellule de Tour, Li à cette résolution, translation radiale témoin ;
  * quatre verdicts : (1) même exposant ζ / W_δ ; (2) séparation empirique ; (3) équivalence compilée ;
    (4) identité/inégalité venant des seuls poids exacts qui donne la borne critique. Seul (4) avance.

Objets : premiers ≤ 10⁷, poids exacts, 300 hauteurs d'Odlyzko ; ζ et W_δ = ζ(s−δ)ζ(s+δ) (membres 1/2 ± δ + iT,
paquet miroir exact à chaque hauteur).
Panneaux :
  A. Énergie logarithmique 𝓔(U) = ∫_{log 10}^{U} A(e^u)² du : exposant ζ contre W_δ (balayage δ).
  B. Diagonale, croisés de hauteurs distinctes, croisé miroir (même hauteur) sur le canal réel des 300 couples.
  C. Cellules de Tour (E151) : écart G = Σ_cellule w − masse du fond, masse Li, variance par cellule contre la
     diagonale arithmétique Σ_cellule w² ; grille de ligne contre grille translatée (β = 0,4) ; ζ contre W_δ.
  D. Diagonale arithmétique Σ_{n ≤ x} w(n)² : exposant 1 dans ζ (compilé : ≤ ψ(x)·log x), 1 + 2δ dans W_δ.
"""
import math, os, time
import numpy as np
import mpmath as mp

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e154_quadratic_energy_tower_cells_output.md")
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()])
assert len(T) == 300
XMAX = 10 ** 7
DELTA = 0.1
mp.mp.dps = 30
out = []
P = out.append

# ---------- arithmétique exacte ----------
s = np.ones(XMAX + 1, dtype=bool); s[:2] = False
for i in range(2, int(XMAX ** .5) + 1):
    if s[i]: s[i * i::i] = False
PR = np.nonzero(s)[0]
del s
ev, lw = [], []
for p in PR[PR <= int(XMAX ** .5) + 1]:
    q = int(p) * int(p)
    while q <= XMAX: ev.append(q); lw.append(math.log(p)); q *= int(p)
EV = np.concatenate([PR.astype(np.float64), np.array(ev, dtype=np.float64)])
LW = np.concatenate([np.log(PR.astype(np.float64)), np.array(lw)])
o = np.argsort(EV); EV, LW = EV[o], LW[o]
ISPR = np.zeros(len(EV)); ISPR[np.isin(EV, PR.astype(np.float64))] = 1.0


def nld(s):
    return mp.diff(mp.zeta, s) / mp.zeta(s)


def make_smoothed(weights):
    c0, c1 = np.cumsum(weights), np.cumsum(weights * EV)

    def S(x):
        i = np.searchsorted(EV, x, side="left")
        a = np.where(i > 0, c0[np.maximum(i - 1, 0)], 0.0)
        b = np.where(i > 0, c1[np.maximum(i - 1, 0)], 0.0)
        return a - b / x
    return S


def weights(d):
    return LW * (EV ** d + EV ** (-d)) if d > 0 else LW.copy()


c_m1 = float(nld(-1))


def remainder(d):
    """Reste lissé A(x) du monde ζ (d = 0) ou W_d, premiers seuls moins fond (objet compilé pour d = 0)."""
    S = make_smoothed(weights(d))
    if d == 0:
        def bg(x):
            v = x / 2 - math.log(2 * math.pi) + c_m1 / x
            for k in range(1, 40):
                v = v - x ** (-2.0 * k) / (2 * k * (2 * k - 1))
            return v
    else:
        c0 = float(-(nld(d) + nld(-d)))
        cm1 = float(nld(-1 - d) + nld(-1 + d))

        def bg(x):
            v = x ** (1 + d) / ((1 + d) * (2 + d)) + x ** (1 - d) / ((1 - d) * (2 - d)) + c0 + cm1 / x
            for k in range(1, 40):
                for t in (-2 * k + d, -2 * k - d):
                    v = v - x ** t / (t * (t + 1))
            return v
    return lambda x: S(x) - bg(x)


U = np.linspace(math.log(10.0), math.log(XMAX - 1), 200001)
X = np.exp(U) * (1 + 1e-9 * math.pi)
dU = U[1] - U[0]


def cum_energy(f):
    g = f * f
    return np.concatenate([[0.0], np.cumsum((g[1:] + g[:-1]) / 2 * dU)])


def slope(Uv, E, lo, hi):
    m = (Uv >= math.log(lo)) & (Uv <= math.log(hi))
    return np.polyfit(Uv[m], np.log(E[m]), 1)[0]


P("# E154 — énergie quadratique du reste, cellules de Tour, diagonale arithmétique\n")
P(f"Premiers ≤ {XMAX:.0e}, poids exacts, 300 hauteurs d'Odlyzko. Script : `e154_quadratic_energy_tower_cells.py`.\n")
P("Cible testée : POIDS EXACTS ⟹ BORNE QUADRATIQUE CRITIQUE ⟹ θ* = 1/2. Une équivalence « exposant quadratique ⟺ RH » "
  "serait une caractérisation de plus (verdict 3), pas une avancée.\n")

# ---------- A ----------
P("## A. Énergie logarithmique 𝓔(U) = ∫ A(e^u)² du\n")
P("Prédiction diagonale : un membre de partie réelle β apporte e^{2βU} ; ζ : exposant 1 ; W_δ : 1 + 2δ.\n")
P("| monde | exposant de 𝓔 sur [10⁴, 10⁷] | prédit max 2β | 𝓔(U)/e^U à 10⁵, 10⁶, 10⁷ |")
P("|---|---|---|---|")
A_by = {}
for d in (0.0, 0.05, 0.1, 0.2, 0.3, 0.4):
    A = remainder(d)(X)
    A_by[d] = A
    E = cum_energy(A)
    sl = slope(U, E, 1e4, 1e7)
    vals = [E[np.searchsorted(U, math.log(v))] / v for v in (1e5, 1e6, 1e7 - 2)]
    P(f"| {'ζ' if d == 0 else f'W_{d}'} | {sl:.4f} | {1 + 2 * d:.2f} | " + ", ".join(f"{v:.3e}" for v in vals) + " |")
P("\nVerdict A : séparation empirique (verdict 2) ; l'exposant quadratique suit 1 + 2δ, le double de l'exposant "
  "ponctuel de E153 moins un. C'est un détecteur, pas une fermeture.\n")

# ---------- B ----------
P("## B. Diagonale, croisés de hauteurs distinctes, croisé miroir (canal réel, 300 couples)\n")


def channel_terms(beta):
    a = 1 / (np.sqrt(beta * beta + T * T) * np.sqrt((beta + 1) ** 2 + T * T))
    ph = np.arctan(T / beta) + np.arctan(T / (beta + 1))
    return a, ph


def channel(betas, Uv):
    acc = np.zeros_like(Uv)
    for b in betas:
        a, ph = channel_terms(b)
        for k in range(0, len(T), 25):
            acc -= (2 * a[k:k + 25, None] * np.exp(b * Uv)[None, :]
                    * np.cos(T[k:k + 25, None] * Uv[None, :] - ph[k:k + 25, None])).sum(0)
    return acc


P("| monde | 𝓔 canal (300) | diagonale Σ 2a²∫e^{2βu} | croisé miroir 4a₊a₋cos(φ₊−φ₋)∫e^u | reste (hauteurs distinctes) | part croisés distincts |")
P("|---|---|---|---|---|---|")
for d in (0.0, DELTA):
    betas = [0.5] if d == 0 else [0.5 + d, 0.5 - d]
    R = channel(betas, U)
    Etot = cum_energy(R)[-1]
    Ediag = 0.0
    for b in betas:
        a, _ = channel_terms(b)
        Ediag += np.sum(2 * a * a) * (math.exp(2 * b * U[-1]) - math.exp(2 * b * U[0])) / (2 * b)
    Emir = 0.0
    if d > 0:
        ap, pp = channel_terms(0.5 + d); am, pm = channel_terms(0.5 - d)
        Emir = np.sum(4 * ap * am * np.cos(pp - pm)) * (math.exp(U[-1]) - math.exp(U[0]))
    rest = Etot - Ediag - Emir
    P(f"| {'ζ' if d == 0 else f'W_{d}'} | {Etot:.4e} | {Ediag:.4e} | {Emir:.4e} | {rest:.3e} | {rest / Etot:+.4f} |")
P("\nLes croisés de hauteurs distinctes s'éteignent en moyenne en u (part résiduelle petite) ; le croisé miroir est de "
  "même fréquence, ne s'éteint pas, et vit à l'échelle critique e^U : le terme dominant e^{(1+2δ)U} du paquet OFF est "
  "porté par le seul membre β₊ = 1/2 + δ, diagonalement. Le paquet miroir est l'objet de l'énergie.\n")

# ---------- C ----------
P("## C. Cellules de Tour (résolution π/T de E151) : énergie par cellule contre diagonale arithmétique\n")
P("Cellule k de la Tour (β, T) : ]C_k, C_{k+1}], C_k = exp((arctan(T/β) + kπ)/T), largeur logarithmique π/T. "
  "G = Σ_cellule w − ∫_cellule (densité du fond) ; Dg = Σ_cellule w² (diagonale arithmétique) ; "
  "masse Li = Li(C_{k+1}) − Li(C_k), comptage Π = #premiers. Fenêtre x ∈ [10⁵, 10⁷].\n")


def li(x):
    return np.array([float(mp.li(v)) for v in np.atleast_1d(x)])


CW = {}
for d in (0.0, DELTA):
    w = weights(d)
    CW[d] = (np.concatenate([[0.0], np.cumsum(w)]), np.concatenate([[0.0], np.cumsum(w * w)]))
CPI = np.concatenate([[0.0], np.cumsum(ISPR)])


def cell_stats(Tj, beta, d, lo=1e5, hi=1e7):
    ph = math.atan(Tj / beta)
    k0 = math.ceil((Tj * math.log(lo) - ph) / math.pi); k1 = math.floor((Tj * math.log(hi) - ph) / math.pi)
    C = np.exp((ph + np.arange(k0, k1 + 1) * math.pi) / Tj)
    cw, cw2 = CW[d]
    i = np.searchsorted(EV, C, side="right")
    Sw = np.diff(cw[i]); Sw2 = np.diff(cw2[i]); Pi = np.diff(CPI[i])
    a, b = C[:-1], C[1:]
    if d == 0:
        mass = b - a
    else:
        mass = (b ** (1 + d) - a ** (1 + d)) / (1 + d) + (b ** (1 - d) - a ** (1 - d)) / (1 - d)
    G = Sw - mass
    return dict(C=C, G=G, D=Sw2, mass=mass, Pi=Pi, a=a, b=b)


P("| j | T_j | cellules | ζ : ⟨G²⟩/⟨Dg⟩ | ζ grille translatée (β=0,4) | W_δ : ⟨G²⟩/⟨Dg⟩ | ζ ⟨G²⟩/⟨masse⟩ | W ⟨G²⟩/⟨masse⟩ | ζ (Π−Li)/√Li rms |")
P("|---|---|---|---|---|---|---|---|---|")
ratios = []
for j in (1, 10, 30, 100, 200, 300):
    Tj = T[j - 1]
    z = cell_stats(Tj, 0.5, 0.0); zt = cell_stats(Tj, 0.4, 0.0); wv = cell_stats(Tj, 0.5 + DELTA, DELTA)
    rz = np.mean(z["G"] ** 2) / np.mean(z["D"]); rzt = np.mean(zt["G"] ** 2) / np.mean(zt["D"])
    rw = np.mean(wv["G"] ** 2) / np.mean(wv["D"])
    L = li(z["b"]) - li(z["a"])
    gp = np.sqrt(np.mean((z["Pi"] - L) ** 2 / L))
    ratios.append((j, Tj, rz, rw))
    P(f"| {j} | {Tj:.2f} | {len(z['G'])} | {rz:.3f} | {rzt:.3f} | {rw:.3f} | {np.mean(z['G']**2)/np.mean(z['mass']):.2f} | "
      f"{np.mean(wv['G']**2)/np.mean(wv['mass']):.2f} | {gp:.3f} |")

P("\nPar décade, à hauteur fixée (j = 100) : énergie de cellule normalisée par la largeur (exposant ponctuel) et par la "
  "diagonale arithmétique.\n")
P("| décade | ζ ⟨G²⟩/⟨masse⟩ | W ⟨G²⟩/⟨masse⟩ | ζ ⟨G²⟩/⟨Dg⟩ | W ⟨G²⟩/⟨Dg⟩ |")
P("|---|---|---|---|---|")
dec_rows = []
for lo in (1e4, 1e5, 1e6):
    z = cell_stats(T[99], 0.5, 0.0, lo, 10 * lo); wv = cell_stats(T[99], 0.5 + DELTA, DELTA, lo, 10 * lo)
    r = (np.mean(z["G"] ** 2) / np.mean(z["mass"]), np.mean(wv["G"] ** 2) / np.mean(wv["mass"]),
         np.mean(z["G"] ** 2) / np.mean(z["D"]), np.mean(wv["G"] ** 2) / np.mean(wv["D"]))
    dec_rows.append(r)
    P(f"| [{lo:.0e}, {10*lo:.0e}] | {r[0]:.3f} | {r[1]:.3f} | {r[2]:.3f} | {r[3]:.3f} |")
gz = math.log10(dec_rows[-1][0] / dec_rows[0][0]) / 2; gw = math.log10(dec_rows[-1][1] / dec_rows[0][1]) / 2
P(f"\nPente par décade de ⟨G²⟩/⟨masse⟩ : ζ {gz:+.3f}, W_δ {gw:+.3f} (W prédit ≈ δ = {DELTA} de plus que ζ ; la pente "
  "résiduelle de ζ est le facteur logarithmique). La translation de la grille (β = 0,4 au lieu de 1/2, mêmes poids ζ) ne "
  "change pas le rapport : la position des frontières est aveugle.\n")
P("**Relecture critique.** Le rapport ⟨G²⟩/⟨Dg⟩ coïncide dans ζ et W_δ à 1 % près : ce n'est PAS une loi observée. "
  "Dans une cellule de largeur logarithmique π/T, le poids du témoin est celui de ζ² multiplié par le facteur presque "
  "constant n^δ + n^{−δ} ; le fond aussi ; G et √Dg sont donc multipliés par le même facteur. Le rapport est invariant "
  "par construction et ne teste rien. Toute identité locale de cellule homogène de degré 0 en le poids est satisfaite "
  "par le témoin.\n")

# ---------- D ----------
P("## D. Diagonale arithmétique Σ_{n ≤ x} w(n)²\n")
P("| monde | exposant de Σ w² sur [10⁴, 10⁷] | prédit 1 + 2δ | Σ w²/(x log x) à 10⁷ |")
P("|---|---|---|---|")
xs = np.exp(np.linspace(math.log(1e4), math.log(XMAX - 1), 400))
for d in (0.0, 0.05, 0.1, 0.2, 0.3, 0.4):
    w = weights(d); c2 = np.cumsum(w * w)
    vals = c2[np.searchsorted(EV, xs, side="right") - 1]
    sl = np.polyfit(np.log(xs), np.log(vals / np.log(xs)), 1)[0]
    P(f"| {'ζ' if d == 0 else f'W_{d}'} | {sl:.4f} (après division par log x) | {1 + 2 * d:.2f} | {vals[-1] / (xs[-1] * math.log(xs[-1])):.4f} |")
P("\nDans ζ, Σ_{n≤x} Λ(n)² ≤ ψ(x)·log x ≤ (log 4 + 4)·x·log x : compilé, inconditionnel (`RemainderEnergy.lean`). "
  "La diagonale arithmétique est critique depuis les premiers seuls ; dans W_δ elle porte x^{1+2δ}, avec "
  "w² ≥ 4Λ², égalité ⟺ δ = 0 (compilé).\n")

# ---------- E ----------
P("## E. Rigidité conjointe : quelle identité tient à δ = 0 et cesse à δ > 0\n")
P("Pour chaque hauteur et décade, l'énergie de cellule rapportée au fond se factorise exactement :\n")
P("  I = ⟨G²⟩/(⟨masse⟩·log x) = [⟨G²⟩/⟨Dg⟩] × [⟨Dg⟩/(⟨masse⟩·log x)] = Tr × Dw\n")
P("I : exposant ponctuel à la résolution π/T (θ* lu en cellule) ; Tr : transfert énergie → diagonale (homogène de degré "
  "0 en le poids) ; Dw : taille du poids rapportée au fond (diagonale arithmétique, ≤ 1 + o(1) dans ζ car Λ(n) ≤ log n, "
  "compilé). Contrôle de Cramér : ensemble aléatoire, n retenu avec probabilité 1/log n, poids log n.\n")
rng = np.random.default_rng(0)
nn = np.arange(3, XMAX + 1, dtype=np.float64)
keep = rng.random(len(nn)) < 1 / np.log(nn)
EVc = nn[keep]; Wc = np.log(EVc)
CWc = (np.concatenate([[0.0], np.cumsum(Wc)]), np.concatenate([[0.0], np.cumsum(Wc * Wc)]))
for d in (0.3,):
    w = weights(d); CW[d] = (np.concatenate([[0.0], np.cumsum(w)]), np.concatenate([[0.0], np.cumsum(w * w)]))


def cell_gen(Tj, beta, ev, cws, massfn, lo, hi):
    ph = math.atan(Tj / beta)
    k0 = math.ceil((Tj * math.log(lo) - ph) / math.pi); k1 = math.floor((Tj * math.log(hi) - ph) / math.pi)
    C = np.exp((ph + np.arange(k0, k1 + 1) * math.pi) / Tj)
    i = np.searchsorted(ev, C, side="right")
    Sw = np.diff(cws[0][i]); Sw2 = np.diff(cws[1][i]); a, b = C[:-1], C[1:]
    m = massfn(a, b); G = Sw - m
    lx = math.log(math.sqrt(lo * hi))
    I = np.mean(G ** 2) / (np.mean(m) * lx); Tr = np.mean(G ** 2) / np.mean(Sw2); Dw = np.mean(Sw2) / (np.mean(m) * lx)
    return I, Tr, Dw


def massW(d):
    return (lambda a, b: b - a) if d == 0 else (lambda a, b: (b ** (1 + d) - a ** (1 + d)) / (1 + d) + (b ** (1 - d) - a ** (1 - d)) / (1 - d))


P("| j | décade | ζ : I, Tr, Dw | W_0,1 : I, Tr, Dw | W_0,3 : I, Tr, Dw | Cramér : I, Tr, Dw |")
P("|---|---|---|---|---|---|")
for j in (30, 100, 300):
    Tj = T[j - 1]
    for lo in (1e4, 1e5, 1e6):
        cells = []
        for d in (0.0, 0.1, 0.3):
            cells.append(cell_gen(Tj, 0.5 + d, EV, CW[d], massW(d), lo, 10 * lo))
        cells.append(cell_gen(Tj, 0.5, EVc, CWc, massW(0), lo, 10 * lo))
        P(f"| {j} | 10^{int(round(math.log10(lo)))} | " + " | ".join(f"{c[0]:.3f}, {c[1]:.3f}, {c[2]:.3f}" for c in cells) + " |")
P("\nLecture : Tr est du même ordre dans ζ, W_0,1 et W_0,3 (invariance de degré 0) ; c'est Dw — la taille exacte du poids "
  "rapportée au fond — qui croît comme x^δ dans le témoin et reste ≈ 1 dans ζ. Dans le contrôle de Cramér, Tr ≈ 1 : "
  "à la résolution de la Tour, les vrais premiers sont nettement plus réguliers que le hasard (Tr ζ < Tr Cramér), et "
  "cette sous-variance est portée par les zéros, pas par le poids.\n")

P("### Cellules sous-premières (masse Li < 1), hauteur T_300\n")
z = cell_stats(T[299], 0.5, 0.0, 10.0, 1e4)
L = li(z["b"]) - li(z["a"])
m = L < 1
cnt = z["Pi"][m]
P(f"Cellules de [10, 10⁴] : {len(L)} ; masse Li < 1 : {m.sum()} ; parmi elles, 0 premier : {np.mean(cnt == 0):.3f}, "
  f"1 premier : {np.mean(cnt == 1):.3f}, ≥ 2 : {np.mean(cnt >= 2):.3f} ; Poisson de même masse : "
  f"{np.mean(np.exp(-L[m])):.3f}, {np.mean(L[m] * np.exp(-L[m])):.3f}, {1 - np.mean(np.exp(-L[m]) * (1 + L[m])):.3f}. "
  "Quand la masse moyenne passe sous 1, le fond ne dit plus quelle cellule contient l'événement ; c'est le reste qui "
  "porte toute la discrétisation (aucun exposant n'y est lu : lecture de comptage, aveugle à β).\n")

P("## Verdict\n")
P("* A, B : verdict 2 (séparation empirique). Exposant quadratique ζ ≈ 1, W_δ ≈ 1 + 2δ ; croisés de hauteurs distinctes "
  "éteints en moyenne (≈ 5 %) ; croisé miroir non éteint, à l'échelle critique e^U ; l'excès e^{(1+2δ)U} est porté "
  "diagonalement par le seul membre 1/2 + δ du paquet.")
P("* C, E : l'énergie de cellule rapportée au fond se factorise en Tr (transfert) × Dw (taille du poids). Tr est invariant "
  "par le témoin (homogène de degré 0, aucune loi testée) ; Dw sépare : ≈ 1 dans ζ, croissance x^δ dans W_δ. "
  "L'identité conjointe qui tient à δ = 0 et cesse à δ > 0 est « Dw borné », c'est-à-dire la taille exacte du poids "
  "(Λ(n) ≤ log n, Σ Λ² ≤ ψ·log x) — compilée.")
P("* Ce qui manque pour le verdict 4 : « Tr borné à toutes les résolutions π/T ». Avec Dw borné (compilé), cela donnerait "
  "l'énergie critique de cellule, donc la borne quadratique critique. Mais Tr porte toute la difficulté : sous forme "
  "critique, la variance des premiers en intervalles courts n'est connue classiquement que sous RH (Selberg) ; et le "
  "témoin ne peut pas réfuter une loi sur Tr (invariance). Le test qui manque est un monde à poids de taille exacte "
  "(Dw borné) ET à membres hors ligne : seul un tel monde peut dire si Tr lit autre chose que l'échelle. Non construit.\n")
P(f"Temps : {time.time() - t0:.1f} s.")
open(OUT, "w").write("\n".join(out) + "\n")
print("\n".join(out))
