#!/usr/bin/env python3
"""E149 — empreinte entière de la translation de grille (audit d'impact « Tour = grille infinie », auteur, 2026-10-01).
Pour chacun des 300 premiers zéros publiés (Odlyzko), hauteur T_n, et β ∈ {0,49 ; 0,45 ; 0,4 ; 0,2} :
la Tour (β, T_n) est la Tour de ligne translatée de D/π, D = arctan 2T − arctan(T/β) (compilé : tower_grid_normal_form).
Mesure : nombre de premiers ≤ 200 000 qui changent de cellule, contre la prédiction |D|/π × (nombre de premiers)
qui suppose les positions de ligne équiréparties modulo 1 (E146 H2). Mesure aussi l'équirépartition elle-même
(KS des parties fractionnaires des positions de ligne, à chaque hauteur), et le rapport |D|·T contre |β − 1/2|."""
import math, os
HERE = os.path.dirname(os.path.abspath(__file__))
T = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
N = 200000
s = bytearray([1]) * (N + 1); s[0] = s[1] = 0
for i in range(2, int(N ** .5) + 1):
    if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
PR = [i for i in range(N + 1) if s[i]]
LQ = [math.log(q) for q in PR]
NP = len(PR)
BETAS = (.49, .45, .4, .2)
tot = {b: [0, 0.0] for b in BETAS}           # observé, prédit
zmax = {b: 0.0 for b in BETAS}
ks_max = 0.0; ks_n = 0
dt = {b: [] for b in BETAS}
for h in T:
    lp = math.atan(2 * h)
    on = [(h * x - lp) / math.pi for x in LQ]
    fr = sorted(x - math.floor(x) for x in on)
    ks = max(max((i + 1) / NP - f, f - i / NP) for i, f in enumerate(fr))
    ks_max = max(ks_max, ks); ks_n += ks * math.sqrt(NP) > 1.36
    con = [math.floor(x) for x in on]
    for b in BETAS:
        D = lp - math.atan(h / b)
        moved = sum(math.floor(x + D / math.pi) != c for x, c in zip(on, con))
        pred = abs(D) / math.pi * NP
        tot[b][0] += moved; tot[b][1] += pred
        if pred > 0: zmax[b] = max(zmax[b], abs(moved - pred) / math.sqrt(pred))
        dt[b].append(D * h / (b - .5))
L = ["# E149 — empreinte entière de la translation de grille\n",
     f"{NP} premiers ≤ {N} ; 300 hauteurs T_1 … T_300 (Odlyzko) ; cellule = ⌊Π⌋ ; translation D/π, D = arctan 2T − arctan(T/β).\n",
     "## 1. Équirépartition des positions de ligne modulo 1\n",
     f"KS maximal sur les 300 hauteurs : {ks_max:.5f} ; seuil 5 % ≈ {1.36 / math.sqrt(NP):.5f} ; hauteurs au-delà du seuil : {ks_n}/300.\n",
     "## 2. Premiers qui changent de cellule : observé contre prédit |D|/π × N\n",
     "| β | observé (somme 300 hauteurs) | prédit | rapport | écart max normalisé (obs − préd)/√préd | D·T/(β − 1/2) min / max |",
     "|---|---|---|---|---|---|"]
for b in BETAS:
    o, p = tot[b]
    L.append(f"| {b} | {o} | {p:.1f} | {o / p:.4f} | {zmax[b]:.2f} | {min(dt[b]):.5f} / {max(dt[b]):.5f} |")
L.append("\n## 3. Lecture\n")
L.append("- La translation est sous-cellulaire : |D|/π < 1/(πT) cellule ; D·T → β − 1/2 (colonne de droite), donc |D|/π ≈ |β − 1/2|/(πT).")
L.append("- Les premiers qui changent de cellule sont ceux dont la position de ligne tombe à moins de |D|/π d'un contact ; "
         "leur nombre suit |D|/π × N parce que les positions sont équiréparties : c'est une empreinte statistique, "
         "pas une sélection d'un premier.")
open(os.path.join(HERE, "e149_grid_translation_imprint_output.md"), "w").write("\n".join(L) + "\n")
print("\n".join(L))
