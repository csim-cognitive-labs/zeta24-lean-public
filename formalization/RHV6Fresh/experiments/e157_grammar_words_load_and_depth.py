#!/usr/bin/env python3
"""E157 — la grammaire première comme suite de sollicitations : mots (a, τ), canaux de transition, profondeur
grammaticale des contrôles, budget global de zeta23 (auteur, 2026-10-03).

Proposition de l'auteur : la grammaire ne fixe pas β, mais elle fixe la succession structurée des sollicitations
auxquelles β répond. Entrée grammaticale exacte d'un événement : magnitude a et transition τ ∈ {AA, AB, BA, BB}
(A = 6k − 1, B = 6k + 1), g = 6a + r ; alternance stricte des classes non nulles (compilée) ; plancher à deux pas
(compilé) ; deux changements consécutifs : p_{n+2} − p_n = 6(a_n + a_{n+1} + 1). Conserver le mot avant de sommer ;
canaux par transition ; contrôles à profondeur grammaticale croissante ; à quelle profondeur revient ζ ?
Joint au budget global de zeta23 (≥ 2/3 simples en ligne, contrôle hors diagonale par Montgomery–Vaughan,
inégalité rang–trace tendue : un zéro double en ligne et une paire hors ligne proche sont tous deux extrémaux).
Panneaux :
  A. Exactitude de la grammaire sur les premiers ≤ 10⁷ ; fréquences des transitions ; magnitude par transition ;
     dette miroir sur un mot (4d·log du rapport des extrémités, quel que soit le mot).
  B. Contrôles à profondeur grammaticale croissante, à échelle de bloc fixée : transfert Tr aux résolutions π/T_j.
  C. Canaux de transition de ζ : énergie de chaque canal, part des croisés entre canaux, ζ / signes aléatoires /
     signes cohérents (même grammaire).
  D. Profondeur radiale → 0 : prix d'une paire dans le budget de zeta23, dette locale de la Tour, excès d'exposant.
"""
import math, os, time
import numpy as np

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e157_grammar_words_load_and_depth_output.md")
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()])
XMAX = 10 ** 7
out = []
P = out.append
rng = np.random.default_rng(0)

s = np.ones(XMAX + 1, dtype=bool); s[:2] = False
for i in range(2, int(XMAX ** .5) + 1):
    if s[i]: s[i * i::i] = False
PRI = np.nonzero(s)[0].astype(np.int64)
del s
PR = PRI.astype(np.float64)

P("# E157 — grammaire première : mots (magnitude, transition), canaux, profondeur des contrôles, budget global\n")
P(f"Premiers ≤ {XMAX:.0e}, poids exacts log p (puissances de premiers hors canaux, négligeables ici), 300 hauteurs "
  "d'Odlyzko. Script : `e157_grammar_words_load_and_depth.py`.\n")

# ---------- A ----------
P("## A. La grammaire exacte et ses attentes\n")
Q = PRI[PRI > 3]
st = np.where(Q % 6 == 1, "B", "A")
gap = np.diff(Q); a = gap // 6; r = gap % 6
tau = np.char.add(st[:-1], st[1:])
nz = r[r != 0]
viol = int(np.sum(nz[1:] == nz[:-1]))
P(f"{len(Q)} premiers > 3, {len(gap)} transitions. Classes : r = 0 : {np.sum(r == 0)}, r = 2 : {np.sum(r == 2)}, "
  f"r = 4 : {np.sum(r == 4)}. Alternance des classes non nulles : {viol} violation sur {len(nz) - 1} paires "
  "(compilé : aucune).\n")
P("| transition | classe | effectif | fréquence | magnitude moyenne a | écart moyen |")
P("|---|---|---|---|---|---|")
for t_, rc in (("AA", 0), ("AB", 2), ("BA", 4), ("BB", 0)):
    m = tau == t_
    P(f"| {t_} | {rc} | {m.sum()} | {m.mean():.4f} | {a[m].mean():.3f} | {gap[m].mean():.3f} |")
two = Q[2:] - Q[:-2]
alt = (r[:-1] != 0) & (r[1:] != 0)
ok = np.all(two[alt] == 6 * (a[:-1][alt] + a[1:][alt] + 1))
ret = (st[2:] == st[:-2]); ok2 = np.all(ret == (two % 6 == 0))
P(f"\nDeux pas : min p_(n+2) − p_n = {two.min()} (plancher compilé 6). Deux changements consécutifs : "
  f"{alt.sum()} cas ({alt.mean():.3f}), égalité p_(n+2) − p_n = 6(a_n + a_(n+1) + 1) : {'exacte partout' if ok else 'FAUX'}. "
  f"Retour à l'état de départ ⟺ deux pas ≡ 0 mod 6 : {'exact partout' if ok2 else 'FAUX'}.\n")
P("Les maintiens (AA, BB) sont moins fréquents que les changements et portent une magnitude plus grande : "
  "un maintien exige un écart multiple de 6, au moins 6. C'est l'attente grammaticale : la classe fixe le reste "
  "de l'écart modulo 6, la magnitude porte tout le reste.\n")
d = 0.1
lq = np.log(Q.astype(float))
for L in (2, 10, 1000):
    i0 = rng.integers(1000, len(Q) - L - 1, 5)
    deb = [4 * d * np.sum(np.diff(lq[i:i + L + 1])) for i in i0]
    ext = [4 * d * math.log(Q[i + L] / Q[i]) for i in i0]
    P(f"* mot de longueur {L} : dette miroir énergétique Σ 4d·g sur le mot − 4d·log(p_fin/p_début) : "
      f"max {max(abs(x - y) for x, y in zip(deb, ext)):.1e} (d = {d})")
P("\nSur tout mot, la dette miroir énergétique est 4d fois le logarithme du rapport des extrémités : la "
  "structure interne du mot (transitions, magnitudes, ordre) n'y entre pas. C'est la translation rigide déjà "
  "compilée, lue mot par mot. Elle est positive pour tout d non nul et tend vers 0 avec d.\n")

# ---------- B ----------
P("## B. Contrôles à profondeur grammaticale croissante (échelle de bloc fixée)\n")


def cell_tr(ev, w, Tj, lo, hi, dens=1.0):
    ph = math.atan(2 * Tj)
    k0 = math.ceil((Tj * math.log(lo) - ph) / math.pi); k1 = math.floor((Tj * math.log(hi) - ph) / math.pi)
    C = np.exp((ph + np.arange(k0, k1 + 1) * math.pi) / Tj)
    c0 = np.concatenate([[0.0], np.cumsum(w)]); c2 = np.concatenate([[0.0], np.cumsum(w * w)])
    i = np.searchsorted(ev, C, side="right")
    Sw = np.diff(c0[i]); Sw2 = np.diff(c2[i])
    G = Sw - (C[1:] - C[:-1]) * dens
    return np.mean(G ** 2) / np.mean(Sw2)


JS = (1, 10, 100, 300)
DEC = (1e4, 1e5, 1e6)


def tr_row(ev, w):
    return [np.mean([cell_tr(ev, w, T[j - 1], lo, 10 * lo) for lo in DEC]) for j in JS]


def grouped_shuffle(vals, keys):
    """Permute vals parmi les positions de même clé (clé = tuple d'entiers, bloc compris)."""
    idx = np.arange(len(vals))
    K = np.stack(keys)
    base = np.lexsort((idx,) + tuple(K[::-1]))
    perm = np.lexsort((rng.random(len(vals)),) + tuple(K[::-1]))
    new = vals.copy(); new[base] = vals[perm]
    return new


start = PR[2]  # 5
g_all = np.diff(PR[2:])  # écarts depuis 5
a_all, r_all = (g_all // 6).astype(np.int64), (g_all % 6).astype(np.int64)
prev_a = np.concatenate([[-1], a_all[:-1]]); next_a = np.concatenate([a_all[1:], [-1]])


def surrogate(gg):
    pr = np.concatenate([PR[:2], start + np.concatenate([[0.0], np.cumsum(gg)])])
    return pr, np.log(pr)


def levels(B):
    blk = np.arange(len(g_all)) // B
    L = {}
    L["G0 écarts permutés (grammaire détruite)"] = grouped_shuffle(g_all, [blk])
    L["G1 même classe r à chaque rang (trajectoire A/B et transitions conservées)"] = grouped_shuffle(g_all, [blk, r_all])
    L["G2 + même magnitude précédente"] = grouped_shuffle(g_all, [blk, r_all, prev_a])
    L["G3 + mêmes magnitudes précédente et suivante"] = grouped_shuffle(g_all, [blk, r_all, prev_a, next_a])
    aa = a_all.copy()
    rr = grouped_shuffle(r_all, [blk])
    L["M magnitudes conservées à chaque rang, classes permutées (grammaire détruite)"] = 6 * aa + rr
    return L


def drift(gg):
    return np.max(np.abs(np.cumsum(gg - g_all))) / np.mean(g_all)


P("Tr = ⟨G²⟩/⟨Σ_cellule w²⟩, G = Σ_cellule w − largeur exacte, moyenne sur les décades [10⁴,10⁵], [10⁵,10⁶], "
  "[10⁶,10⁷] ; dérive = écart maximal du rang de position, en écarts moyens. Les surrogats G1 à G3 satisfont "
  "exactement la grammaire modulo 6 (même suite d'états, mêmes transitions, alternance) ; G2, G3 conservent en "
  "plus le voisinage de magnitude d'origine.\n")
P("| échelle de bloc | monde | " + " | ".join(f"T_{j}" for j in JS) + " | dérive |")
P("|---|---|" + "---|" * len(JS) + "---|")
P(f"| — | ζ | " + " | ".join(f"{v:.3f}" for v in tr_row(PR, np.log(PR))) + " | 0 |")
RESB = {}
for B in (1000, 100000):
    for name, gg in levels(B).items():
        ev, w = surrogate(gg.astype(float))
        row = tr_row(ev, w)
        RESB[(B, name[:2])] = row
        P(f"| {B} | {name} | " + " | ".join(f"{v:.3f}" for v in row) + f" | {drift(gg):.0f} |")
P("\nLecture : à échelle de bloc fixée, conserver toute la grammaire modulo 6 (G1 : même suite d'états, mêmes "
  "transitions, alternance exacte) ne ramène pas ζ : le transfert reste celui des écarts permutés sans grammaire "
  "(G0), jusqu'à 16 à la résolution la plus grossière pour des blocs de 100 000. Conserver en plus le voisinage "
  "immédiat de magnitude (G2, G3) ne change rien d'appréciable. Conserver les magnitudes à leur rang en détruisant "
  "la grammaire (M) ramène ζ à toutes les résolutions. La régularité de ζ aux résolutions des Tours est portée par "
  "l'ordre à longue portée des magnitudes, pas par la grammaire modulo 6 : la classe ne déplace un événement que "
  "d'au plus quatre unités, la dérive vient de la suite des magnitudes.\n")

# ---------- C ----------
P("## C. Canaux de transition de ζ : énergie de canal et croisés entre canaux\n")
EVc = PR[3:]  # premiers > 3 qui terminent une transition
TAU = tau
W0 = np.log(EVc)
eps = rng.choice([-1.0, 1.0], size=len(W0))
b0, T0 = 0.8, T[0]
qc = 0.5 * EVc ** (b0 - 1) * (1 - np.cos(T0 * np.log(EVc)))
sgc = np.where(rng.random(len(EVc)) < qc, -1.0, 1.0)


def channel_split(w, Tj, lo, hi, dens_on):
    ph = math.atan(2 * Tj)
    k0 = math.ceil((Tj * math.log(lo) - ph) / math.pi); k1 = math.floor((Tj * math.log(hi) - ph) / math.pi)
    C = np.exp((ph + np.arange(k0, k1 + 1) * math.pi) / Tj)
    i = np.searchsorted(EVc, C, side="right")
    m = (EVc > lo) & (EVc <= hi)
    tot = np.sum(w[m]) / (hi - lo) if dens_on else 0.0
    Gs, D2 = [], []
    for t_ in ("AA", "AB", "BA", "BB"):
        wt = np.where(TAU == t_, w, 0.0)
        f = np.sum(wt[m]) / max(np.sum(w[m]), 1e-300) if dens_on else 0.0
        c0 = np.concatenate([[0.0], np.cumsum(wt)]); c2 = np.concatenate([[0.0], np.cumsum(wt * wt)])
        Gs.append(np.diff(c0[i]) - (C[1:] - C[:-1]) * tot * f); D2.append(np.diff(c2[i]))
    Gs = np.array(Gs); G = Gs.sum(0)
    diag = np.sum(np.mean(Gs ** 2, axis=1)); total = np.mean(G ** 2)
    trc = [np.mean(Gs[k] ** 2) / np.mean(D2[k]) for k in range(4)]
    return total, diag, trc


P("Pour chaque cellule exacte de la Tour de ligne : G_τ = poids du canal τ dans la cellule − largeur × densité du "
  "canal (densité empirique de la décade). Tr_τ = ⟨G_τ²⟩/⟨Σ w² du canal⟩ ; croisés = ⟨G²⟩ − Σ_τ⟨G_τ²⟩.\n")
P("| monde | T_j | Tr_AA | Tr_AB | Tr_BA | Tr_BB | Σ canaux / total | croisés / total |")
P("|---|---|---|---|---|---|---|---|")
for name, w, dn in (("ζ", W0, True), ("signes aléatoires", W0 * eps, False),
                    ("signes cohérents β₀ = 0,8", W0 * sgc, True)):
    for j in (1, 100):
        tot, dg, trc = channel_split(w, T[j - 1], 1e6, 1e7, dn)
        P(f"| {name} | T_{j} | " + " | ".join(f"{v:.3f}" for v in trc) + f" | {dg/tot:.3f} | {(tot-dg)/tot:+.3f} |")
P("\nLecture : dans ζ chaque canal pris seul est plus régulier que le hasard (Tr_τ de 0,2 à 0,5) ; les canaux AB "
  "et BA sont les plus réguliers, parce que l'alternance stricte verrouille leurs effectifs à une unité près sur "
  "toute fenêtre (la grammaire se voit ici). Mais la somme est bien plus régulière que chaque canal : les croisés "
  "entre canaux sont fortement négatifs (−15,8 fois l'énergie totale à T_1) ; les canaux se compensent entre eux "
  "et seule leur somme suit le fond. Signes aléatoires : canaux poissonniens, croisés faibles. Signes cohérents "
  "(même grammaire, membres hors ligne) : canaux non bornés, croisés positifs, les canaux se renforcent : le membre "
  "hors ligne est présent dans chaque canal à la fois. Séparer par transition ne crée pas de contrainte nouvelle : "
  "la compensation passe entre les canaux, et la grammaire, identique dans les trois mondes, ne sépare pas ; ce qui "
  "sépare est encore l'organisation des poids signés.\n")

# ---------- D ----------
P("## D. Profondeur radiale → 0 : ce que voient le budget global, la Tour et l'exposant\n")
P("Inégalité rang–trace de zeta23 au paramètre 2 : prix d'un zéro simple en ligne 3, d'un zéro double en ligne 4, "
  "d'une paire hors ligne 4, quelle que soit sa profondeur (tension compilée dans zeta23). Dette locale de la Tour "
  "sur deux pas alternés au premier p : 4d·log(1 + 6(a + a' + 1)/p). Excès d'exposant du reste : d.\n")
P("| profondeur d | prix rang–trace d'une paire | prix d'un double en ligne | dette sur deux pas (p ≈ 10⁶, a + a' + 1 = 3) | dette sur [10⁶, 10⁷] | excès d'exposant |")
P("|---|---|---|---|---|---|")
for dd in (0.25, 0.1, 0.01, 1e-4):
    P(f"| {dd:g} | 4 | 4 | {4*dd*math.log(1+18/1e6):.2e} | {4*dd*math.log(10):.2e} | {dd:g} |")
P("\nLe budget global ne voit pas la profondeur (une paire coûte comme un double en ligne) ; la dette locale "
  "et l'excès d'exposant la voient, mais linéairement, et tendent vers 0 avec elle. Un résultat de densité "
  "(proportion sur une fenêtre de hauteurs) est aveugle à tout ensemble de zéros de proportion nulle, en "
  "particulier à une seule paire ; une seule paire suffit à porter l'exposant au-dessus d'un demi (compilé).\n")

P("## Verdict\n")
P("* A : la grammaire est exacte et ses attentes se calculent (classe, magnitude, retour d'état, plancher à deux "
  "pas, égalité des deux changements consécutifs) ; sur tout mot la dette miroir est fixée par les extrémités.")
P("* B : la régularité de ζ aux résolutions des Tours n'est pas restaurée par la grammaire modulo 6 ; elle l'est "
  "par l'ordre des magnitudes. La grammaire n'est pas inutile — elle fixe exactement le reste modulo 6 de chaque "
  "sollicitation — mais la part qui organise les compensations est la suite des magnitudes, c'est-à-dire la "
  "position exacte des premiers.")
P("* C : par canal de transition, ζ est plus régulière que le hasard (AB et BA verrouillés par l'alternance), mais "
  "sa régularité d'ensemble est faite de compensations entre canaux ; un monde à membres hors ligne de même "
  "grammaire renforce entre canaux. La grammaire, la même partout, ne sépare pas.")
P("* D : budget global (densité) et dette locale (Tour) s'annulent ensemble quand la profondeur tend vers 0 ; "
  "aucun des deux, ni leur réunion, n'interdit une paire isolée : il faut l'exposant critique du reste.\n")
P(f"Temps : {time.time() - t0:.1f} s.")
open(OUT, "w").write("\n".join(out) + "\n")
print("\n".join(out))
