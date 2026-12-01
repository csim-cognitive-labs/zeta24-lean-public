#!/usr/bin/env python3
"""
E135 — expérience par l'absurde : un monde où TOUS les zéros sont hors ligne (auteur, 2026-09-30).

Consigne : « ignore les zéros connus sauf leurs hauteurs et fais un monde où TOUS les zéros sont OFF.
Que se passe-t-il avec la relation avec les premiers et la grammaire ? » ; tenir ensemble la cohérence
globale de la somme infinie des zéros, l'alternance 2/4 de la grammaire et toutes les rigidités.

Mondes (hauteurs publiées d'Odlyzko, 5000 premières ; aucune hauteur inventée) :
  A  monde réel            : ρ_k = 1/2 + iγ_k.
  C  tout OFF, hauteurs gardées : chaque γ_k porte la paire 1/2−δ, 1/2+δ (membres doublés).
     C'est EXACTEMENT le monde de F_δ(s) = ζ(s−δ)·ζ(s+δ) : zéros ρ±δ, produit d'Euler, équation
     fonctionnelle s ↔ 1−s, −F'/F = Σ Λ(n)(n^δ+n^{−δ}) n^{−s}.
  B  tout OFF, comptage gardé : les hauteurs γ_{2j−1}, γ_{2j} sont remplacées par UNE hauteur (leur
     milieu) portant la paire 1/2∓δ (même nombre de membres que A).
  D  monde réel + un seul quartet : les zéros k, k+1 de A sont remplacés par une paire OFF à leur
     hauteur médiane (« un OFF entre deux zéros sur la ligne »).

Convention d'étiquetage (E085/E112, compilée : `occurrence_eq_primeAtRank`, `expectedMinimumPrime`) :
le membre de rang j a Occ = p_{j−1}, p_min = p_j (p_0 = 2) ; le premier partagé entre les membres j et
j+1 est M = p_j. Dans une paire à même hauteur, l'ordre compilé est β_e < β_l (`nullPassage_horizontal`).

Statut : VÉRIFICATION indicative ; ne réfute ni ne clôt aucun maître.
"""
import math, os
import numpy as np
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
D5000 = os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")
OUT = os.path.join(HERE, "e135_all_off_world_published_output.md")
G = np.array([float(l) for l in open(D5000) if l.strip()][:5000])
assert len(G) == 5000

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(200000)
assert len(PR) > 10002

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

# ---------------------------------------------------------------- mondes
def world_A():
    return [(0.5, g) for g in G]
def world_C(d):
    w = []
    for g in G:
        w.append((0.5 - d, g)); w.append((0.5 + d, g))
    return w
def world_B(d):
    w = []
    for j in range(0, len(G), 2):
        m = 0.5 * (G[j] + G[j + 1])
        w.append((0.5 - d, m)); w.append((0.5 + d, m))
    return w
def world_D(d, k):
    w = world_A()
    m = 0.5 * (G[k] + G[k + 1])
    w[k] = (0.5 - d, m); w[k + 1] = (0.5 + d, m)
    return w

DELTAS = [0.05, 0.25, 0.45]

P("# E135 — expérience par l'absurde : un monde où tous les zéros sont hors ligne "
  "(hauteurs publiées d'Odlyzko, 5000 premières)")
P()
P("Mondes : A réel ; C tout OFF à hauteurs gardées (= monde de ζ(s−δ)ζ(s+δ)) ; B tout OFF à comptage "
  "gardé (hauteurs fusionnées deux à deux) ; D réel avec un seul quartet inséré entre deux zéros en ligne.")
P()

# ---------------------------------------------------------------- 1. rigidités d'indice
P("## 1. Rigidités d'indice : grammaire, p_min, compteurs, raccord")
P()
P("La grammaire (résidus mod 6, écarts, alternance 2/4, méta-patterns) est une fonction de la SUITE DES "
  "PREMIERS seule ; l'étiquetage membre j ↦ (p_{j−1}, p_j) ne lit ni β ni T. Elle est donc identique "
  "dans A, B, C, D : `Occ(z*) = p_min(z) < p_min(z*)` vaut à chaque passage dans les quatre mondes.")
P()
def raccords(w):
    """transports R_j = M^{β_l−β_e}·‖ρ_e‖/‖ρ_l‖ au premier partagé M = p_j, j = 1..len−1."""
    res = []
    for j in range(1, len(w)):
        (be, te), (bl, tl) = w[j - 1], w[j]
        M = PR[j]
        R = M ** (bl - be) * math.hypot(be, te) / math.hypot(bl, tl)
        kind = "V" if (be == bl) else ("H" if te == tl else "Dg")
        res.append((kind, R))
    return res
P("| monde | δ | membres n | hauteurs h | n − h | raccords V (R≤1 / total) | raccords H (R>1 / total) | raccords diagonaux (R≤1 / total) |")
P("|---|---|---|---|---|---|---|---|")
def row(name, d, w):
    n = len(w); h = len(set(t for _, t in w))
    rs = raccords(w)
    def cnt(kind, pred):
        sel = [R for k, R in rs if k == kind]
        return f"{sum(1 for R in sel if pred(R))} / {len(sel)}"
    P(f"| {name} | {d} | {n} | {h} | {n - h} | {cnt('V', lambda R: R <= 1)} | {cnt('H', lambda R: R > 1)} | {cnt('Dg', lambda R: R <= 1)} |")
row("A", "—", world_A())
for d in DELTAS:
    row("C", d, world_C(d))
for d in DELTAS:
    row("B", d, world_B(d))
for d in DELTAS:
    row("D (k=100)", d, world_D(d, 100))
P()
P("Lecture : dans le monde tout-OFF, l'horloge des membres avance deux fois plus vite que celle des "
  "hauteurs (n − h = nombre de paires) ; chaque raccord horizontal est renversé (R > 1), chaque raccord "
  "diagonal (sortie d'une paire par 1/2+δ, entrée dans la suivante par 1/2−δ) est orienté (R ≤ 1) ; la "
  "grammaire des premiers ne voit aucune de ces différences.")
P()

# ---------------------------------------------------------------- 2. identités globales
P("## 2. Cohérence globale : règle de somme Σ 1/ρ et loi de comptage")
P()
const = 1 + mp.euler / 2 - mp.log(4 * mp.pi) / 2      # Σ_ρ 1/ρ (tous les zéros) = Σ_{γ>0} 2β/(β²+γ²)
Tmax = G[-1]
tail = (math.log(Tmax / (2 * math.pi)) + 1) / (2 * math.pi * Tmax)   # queue ≈ ∫_T^∞ log(t/2π)/(2π t²) dt
def sumrule(w): return sum(2 * b / (b * b + t * t) for b, t in w)
def NRvM(T): return T / (2 * math.pi) * math.log(T / (2 * math.pi * math.e)) + 7 / 8
P(f"Constante exacte Σ_ρ 1/ρ = 1 + γ/2 − ½·log 4π = {float(const):.7f} ; queue estimée au-delà de "
  f"γ_5000 = {Tmax:.3f} (pour la densité réelle) : {tail:.7f}. Riemann–von Mangoldt : N(γ_5000) ≈ {NRvM(Tmax):.1f}.")
P()
P("| monde | δ | Σ tronquée | Σ + queue(densité du monde) | écart à la constante | membres jusqu'à γ_5000 | N(T) de Riemann–von Mangoldt |")
P("|---|---|---|---|---|---|---|")
def row2(name, d, w, dens):
    s = sumrule(w); tot = s + dens * tail
    P(f"| {name} | {d} | {s:.7f} | {tot:.7f} | {tot - float(const):+.7f} | {len(w)} | {NRvM(Tmax):.1f} |")
row2("A", "—", world_A(), 1)
for d in DELTAS: row2("C", d, world_C(d), 2)
for d in DELTAS: row2("B", d, world_B(d), 1)
for d in DELTAS: row2("D (k=100)", d, world_D(d, 100), 1)
P()
P("Lecture : C (hauteurs gardées) double la règle de somme et double le comptage : il viole deux identités "
  "globales inconditionnelles de ζ (valeur de ξ'/ξ en 0, formule de Riemann–von Mangoldt) — c'est un "
  "monde cohérent, mais celui d'une AUTRE fonction (degré 2). D (un quartet, comptage gardé) respecte les "
  "deux identités à la précision affichée : le déplacement d'une paire à hauteur γ change Σ de O(1/γ³). "
  "B garde le comptage mais s'écarte de la règle de somme d'environ 4 % (fusion des hauteurs basses).")
P()

# ---------------------------------------------------------------- 3. les premiers lus par la somme des zéros
P("## 3. Relation avec les premiers : ce que la somme des zéros reconstruit")
P()
P("Détecteur spectral (les fréquences seules, β ignoré) : S(n) = −Σ_k w_k·cos(γ_k·log n), fenêtre "
  "gaussienne w_k = exp(−(γ_k/Γ)²/2), Γ = γ_max/3. Dans A, S(n) pique aux puissances de premiers "
  "(poids Λ(n)/√n). AUC = probabilité qu'une puissance de premier ait un signal plus élevé qu'un entier "
  "qui n'en est pas une, sur 2 ≤ n ≤ 400 "
  "(1 = pics aux puissances de premiers, 0 = creux aux puissances de premiers, 0,5 = aucune lecture).")
P()
def heights_weights(w):
    hs = {}
    for b, t in w: hs[t] = hs.get(t, 0) + 1
    ts = np.array(sorted(hs)); mult = np.array([hs[t] for t in ts], float)
    return ts, mult
def is_pp(n):
    for p in PR:
        if p > n: return False
        m = p
        while m < n: m *= p
        if m == n: return True
    return False
NS = np.arange(2, 401)
LAB = np.array([is_pp(int(n)) for n in NS])
def detector(w):
    ts, mult = heights_weights(w)
    Gam = G[-1] / 3
    wk = mult * np.exp(-(ts / Gam) ** 2 / 2)
    S = -np.array([np.sum(wk * np.cos(ts * math.log(n))) for n in NS]) * np.sqrt(NS)
    pos, neg = S[LAB], S[~LAB]
    auc = np.mean(pos[:, None] > neg[None, :])
    return auc, S
P("| monde | δ | AUC puissances de premiers (2..400) | AUC sur 2..20 | AUC sur 100..400 |")
P("|---|---|---|---|---|")
def row3(name, d, w):
    auc, S = detector(w)
    def sub(lo, hi):
        m = (NS >= lo) & (NS <= hi)
        pos, neg = S[m & LAB], S[m & ~LAB]
        return np.mean(pos[:, None] > neg[None, :])
    P(f"| {name} | {d} | {auc:.4f} | {sub(2, 20):.4f} | {sub(100, 400):.4f} |")
row3("A", "—", world_A())
row3("C", 0.25, world_C(0.25))
row3("B", 0.25, world_B(0.25))
row3("D (k=100)", 0.25, world_D(0.25, 100))
P()
P("Lecture : les positions des premiers sont portées par les HAUTEURS seules. C garde toutes les "
  "hauteurs : il relit exactement les mêmes premiers, la même grammaire. B fusionne les hauteurs pour "
  "garder le comptage : le signal aux puissances de premiers est déformé (pics devenus creux pour "
  "100 ≤ n ≤ 400, car cos γ₁u + cos γ₂u = 2·cos γ̄u·cos(Δu/2) et B supprime le facteur cos(Δu/2)) ; "
  "la trace des premiers subsiste, leur formule explicite non (ci-dessous).")
P()

# --- reconstruction exacte de ψ dans A et dans C (formule explicite complète)
P("### Formule explicite complète : A reconstruit ψ, C reconstruit ψ_δ(x) = Σ_{n≤x} Λ(n)(n^δ + n^{−δ})")
P()
XS = np.arange(2.5, 100.0, 1.0)            # demi-entiers : loin des sauts
def lam(n):
    for p in PR:
        if p > n: return 0.0
        m = p
        while m < n: m *= p
        if m == n: return math.log(p)
    return 0.0
LAM = [0.0] + [lam(n) for n in range(1, 101)]
def psi_true(x, d=None):
    if d is None: return sum(LAM[n] for n in range(1, int(x) + 1))
    return sum(LAM[n] * (n ** d + n ** (-d)) for n in range(1, int(x) + 1))
def psi_zero_side(x, shift):
    """Σ_{n≤x} Λ(n) n^{shift} par la formule explicite de −ζ'/ζ(s−shift), 5000 hauteurs."""
    lx = math.log(x)
    rho = 0.5 + shift + 1j * G
    zsum = 2 * np.sum((np.exp(rho * lx) / rho).real)
    main = x ** (1 + shift) / (1 + shift)
    triv = sum(x ** (-2 * k + shift) / (2 * k - shift) for k in range(1, 60))
    c0 = -float((mp.diff(mp.zeta, -shift) / mp.zeta(-shift)).real)
    return main - zsum + triv + c0
errA = [psi_zero_side(x, 0.0) - psi_true(x) for x in XS]
P(f"- A : erreur quadratique moyenne de ψ reconstruite sur x ∈ [2,5 ; 99,5] : "
  f"{math.sqrt(np.mean(np.square(errA))):.4f} (saut minimal log 2 = {math.log(2):.4f}).")
for d in DELTAS:
    errC = [psi_zero_side(x, d) + psi_zero_side(x, -d) - psi_true(x, d) for x in XS]
    errX = [psi_zero_side(x, d) + psi_zero_side(x, -d) - 2 * psi_true(x) for x in XS]
    P(f"- C, δ = {d} : erreur sur ψ_δ (poids Λ(n)(n^δ+n^−δ)) : {math.sqrt(np.mean(np.square(errC))):.4f} ; "
      f"erreur si l'on exige les poids exacts 2·Λ(n) : {math.sqrt(np.mean(np.square(errX))):.4f}.")
def psi_world(x, w):
    """formule explicite de ζ (terme principal x, constantes de ζ) avec les zéros du monde w."""
    lx = math.log(x)
    rho = np.array([complex(b, t) for b, t in w])
    zsum = 2 * np.sum((np.exp(rho * lx) / rho).real)
    return x - zsum - math.log(2 * math.pi) - 0.5 * math.log(1 - x ** -2)
for name, w in (("B, δ = 0.25", world_B(0.25)), ("D (k=100), δ = 0.25", world_D(0.25, 100))):
    e = [psi_world(x, w) - psi_true(x) for x in XS]
    P(f"- {name} : erreur de la formule explicite de ζ (poids exacts Λ(n)) avec les zéros de ce monde : "
      f"{math.sqrt(np.mean(np.square(e))):.4f}.")
P()
P("Lecture : le monde C est arithmétiquement COHÉRENT : mêmes premiers, même grammaire, tous les zéros "
  "hors ligne, formule explicite exacte. L'amplification horizontale M^{2δ} du raccord y est payée par "
  "le rapport des poids M^{δ}/M^{−δ} du premier M. Ce que C ne respecte pas : le poids exact log p de "
  "chaque premier, l'unicité du pôle (pôles en 1±δ), la densité N(T).")
P()

# ---------------------------------------------------------------- 4. un seul quartet entre deux zéros en ligne
P("## 4. Un seul OFF entre deux zéros sur la ligne (monde D) : quelle rigidité le refuse ?")
P()
P("Perturbation de ψ par le remplacement des zéros k, k+1 par la paire 1/2∓δ à la hauteur médiane : "
  "Δψ(x) = 2·Re[x^{ρ_k}/ρ_k + x^{ρ_{k+1}}/ρ_{k+1} − x^{ρ_−}/ρ_− − x^{ρ_+}/ρ_+]. La fonction en "
  "escalier ψ (sauts log p aux seules puissances de premiers) est détruite quand |Δψ| atteint ½·log 2.")
P()
P("| k | hauteur médiane | δ | max|Δψ| sur x ≤ 100 | max|Δψ| sur x ≤ 10⁴ | premier x (grille) où |Δψ| ≥ ½·log 2 |")
P("|---|---|---|---|---|---|")
XG = np.exp(np.linspace(math.log(2), math.log(1e6), 40000))
for k in (0, 100, 4000):
    m = 0.5 * (G[k] + G[k + 1])
    for d in DELTAS:
        lx = np.log(XG)
        def term(b, t):
            r = b + 1j * t
            return 2 * (np.exp(r * lx) / r).real
        dpsi = term(0.5, G[k]) + term(0.5, G[k + 1]) - term(0.5 - d, m) - term(0.5 + d, m)
        a = np.abs(dpsi)
        idx = np.argmax(a >= 0.5 * math.log(2)) if np.any(a >= 0.5 * math.log(2)) else None
        first = f"{XG[idx]:.1f}" if idx is not None else "> 10⁶"
        P(f"| {k + 1} | {m:.3f} | {d} | {a[XG <= 100].max():.4f} | {a[XG <= 1e4].max():.4f} | {first} |")
P()
P("Lecture : la perturbation d'un quartet est d'amplitude ~ 2·x^{1/2+δ}/γ. Elle n'est incompatible avec "
  "les premiers CONNUS que pour x ≳ (γ·log 2/4)^{1/(1/2+δ)} ; pour un quartet de hauteur γ supérieure "
  "aux hauteurs vérifiées, ce seuil sort du domaine où la position des premiers est connue. Aucune "
  "rigidité d'indice (grammaire, p_min, mod 6, raccord, quartet) ne le refuse : elles sont toutes "
  "satisfaites (§1). Les deux identités globales de comptage sont satisfaites (§2).")
P()

# ---------------------------------------------------------------- 5. charge radiale d'une fibre
P("## 5. Où la grammaire des écarts rencontre δ : la charge radiale d'une fibre OFF")
P()
P("Traversée a → e → l → b d'une paire 1/2∓δ : trois raccords, aux premiers M₁ < M₂ < M₃. Identité "
  "(compilée, `fibre_transport_product_off`) : produit des trois transports = produit en ligne × "
  "(M₂²/(M₁·M₃))^δ. Contrôle numérique dans le monde D (rapport D/A du produit des trois transports) :")
P()
P("| k | δ | M₁, M₂, M₃ | écarts (avant, après) | rapport D/A mesuré | (M₂²/(M₁M₃))^δ | sens |")
P("|---|---|---|---|---|---|---|")
for k in (100, 101, 102, 103, 4000):
    for d in (0.25,):
        rA = raccords(world_A()); rD = raccords(world_D(d, k))
        prodA = rA[k - 1][1] * rA[k][1] * rA[k + 1][1]
        prodD = rD[k - 1][1] * rD[k][1] * rD[k + 1][1]
        M1, M2, M3 = PR[k], PR[k + 1], PR[k + 2]
        ch = (M2 * M2 / (M1 * M3)) ** d
        P(f"| {k + 1} | {d} | {M1}, {M2}, {M3} | ({M2 - M1}, {M3 - M2}) | {prodD / prodA:.9f} | {ch:.9f} | "
          f"{'amplification' if ch > 1 else 'atténuation'} |")
P()
P("Signe de la charge selon la succession des deux écarts, sur les 5000 premiers triplets de premiers "
  "consécutifs à partir de 5 (M₂² − M₁M₃ = M₂·(g − g') + g·g') :")
P()
P("| succession (g avant, g' après) | triplets | amplification (M₁M₃ < M₂²) | atténuation |")
P("|---|---|---|---|")
from collections import Counter
tot = Counter(); amp = Counter()
for n in range(2, 5002):
    M1, M2, M3 = PR[n], PR[n + 1], PR[n + 2]
    g, g2 = M2 - M1, M3 - M2
    key = "g > g'" if g > g2 else ("g = g'" if g == g2 else "g < g'")
    for kk in (key, f"({g}, {g2})" if (g, g2) in ((2, 4), (4, 2), (2, 6), (6, 2), (4, 6), (6, 4), (6, 6)) else None, "tous"):
        if kk is None: continue
        tot[kk] += 1
        if M1 * M3 < M2 * M2: amp[kk] += 1
for kk in ("g > g'", "g = g'", "g < g'", "(4, 2)", "(2, 4)", "(6, 2)", "(2, 6)", "(6, 4)", "(4, 6)", "(6, 6)", "tous"):
    P(f"| {kk} | {tot[kk]} | {amp[kk]} | {tot[kk] - amp[kk]} |")
P()
P("Lecture : l'écart « 4 puis 2 » amplifie, « 2 puis 4 » atténue : l'alternance 2/4 décide le SIGNE du "
  "bilan énergétique d'une fibre hors ligne. La charge n'est jamais neutre hors ligne (trois premiers "
  "distincts ne sont jamais en progression géométrique : `fibre_charge_eq_one_iff`). Aucune loi "
  "compilée n'impose le signe ou la neutralité de ce bilan ; l'imposer neutre serait poser RH.")
P()

# ---------------------------------------------------------------- verdict
P("## Verdict")
P()
P("1. La grammaire (alternance 2/4, méta-patterns, p_min strictement croissant) est satisfaite à "
  "l'identique dans un monde où tous les zéros sont hors ligne. Elle ne lit que la suite des premiers ; "
  "« la grammaire avance ⟹ la hauteur avance », lue sur les premiers et l'indice seuls, est FAUSSE "
  "dans le monde C, qui a les mêmes premiers.")
P("2. Ce monde tout-OFF à hauteurs gardées existe : c'est celui de ζ(s−δ)ζ(s+δ). Il est séparé du monde "
  "réel par trois faits constatés ici : poids exact log p de chaque premier, pôle unique en 1, "
  "comptage N(T) (membres par unité de hauteur).")
P("3. Tout-OFF à comptage gardé (B) ne satisfait plus la formule explicite des vrais premiers : les "
  "hauteurs ne sont pas libres.")
P("4. Un quartet isolé (D) satisfait toutes les rigidités d'indice et les identités globales de "
  "comptage ; il ne se heurte qu'à la taille de ψ(x) − x, en x^{1/2+δ}, que rien d'inconditionnel ne borne.")
P("5. Lien grammaire × énergie × δ (exact) : la traversée d'une fibre OFF porte la charge "
  "(M₂²/(M₁M₃))^δ, de signe décidé par la succession des écarts (4 puis 2 : amplification ; 2 puis 4 : "
  "atténuation), neutre seulement en ligne.")
P("6. Conséquence pour la piste : la loi sensible à β doit utiliser le POIDS EXACT des premiers ou la "
  "DENSITÉ des membres (ce que C viole), pas seulement leurs positions et la grammaire (que C respecte).")
P()
P("RH_FOUND = FALSE.")

open(OUT, "w").write("\n".join(out) + "\n")
