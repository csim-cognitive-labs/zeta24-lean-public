#!/usr/bin/env python3
"""E148 — « un zéro = un premier » ? La Tour d'un membre comme grille de tous les premiers (auteur, 2026-10-01).
Pour un membre (β, T), position de tout premier q ≤ 200 000 : Π = (T log q − arctan(T/β))/π, cellule ⌈Π⌉ − 1.
Compare la Tour de ligne (β = 1/2) et les Tours β = 0,4 et 0,2 à la même hauteur, aux hauteurs T_1, T_10, T_100, T_300
(zéros publiés d'Odlyzko). Mesure : écart de position OFF − ON (constant ?), premiers qui changent de cellule,
nombre de premiers par cellule (une Tour pointe-t-elle un seul premier ?)."""
import math, os
HERE = os.path.dirname(os.path.abspath(__file__))
T = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
N = 200000
s = bytearray([1]) * (N + 1); s[0] = s[1] = 0
for i in range(2, int(N ** .5) + 1):
    if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
PR = [i for i in range(N + 1) if s[i]]
pos = lambda b, h, q: (h * math.log(q) - math.atan(h / b)) / math.pi
cell = lambda x: math.ceil(x) - 1
L = ["# E148 — la Tour d'un membre est une grille de tous les premiers\n",
     f"{len(PR)} premiers ≤ {N}. Positions Π(β, T, q) = (T log q − arctan(T/β))/π ; cellule = ⌈Π⌉ − 1.\n",
     "| hauteur | β | écart OFF − ON (min / max, en cellules) | prédit (arctan 2T − arctan(T/β))/π | premiers changeant de cellule | cellules non vides | premiers par cellule non vide (max) | cellules vides entre 2 et 200 000 |",
     "|---|---|---|---|---|---|---|---|"]
for j in (1, 10, 100, 300):
    h = T[j - 1]
    on = [pos(.5, h, q) for q in PR]
    con = [cell(x) for x in on]
    occ = {}
    for c in con: occ[c] = occ.get(c, 0) + 1
    empty = (con[-1] - con[0] + 1) - len(occ)
    for b in (.4, .2):
        off = [pos(b, h, q) for q in PR]
        d = [o - n for o, n in zip(off, on)]
        moved = sum(cell(o) != c for o, c in zip(off, con))
        pred = (math.atan(2 * h) - math.atan(h / b)) / math.pi
        L.append(f"| T_{j} = {h:.3f} | {b} | {min(d):.6f} / {max(d):.6f} | {pred:.6f} | {moved} | {len(occ)} | {max(occ.values())} | {empty} |")
# grand q : intervalles multiplicatifs e^{π/T}
L.append("\nCellule = intervalle multiplicatif (C_k, C_k·e^{π/T}] ; à T_1, e^{π/T} = %.4f ; à T_300, %.6f." % (math.exp(math.pi / T[0]), math.exp(math.pi / T[299])))
last_empty = {}
for j in (1, 300):
    h = T[j - 1]; con = [cell(pos(.5, h, q)) for q in PR]; S = set(con)
    em = [k for k in range(con[0], con[-1]) if k not in S]
    L.append(f"- T_{j} : dernière cellule vide sous 200 000 : k = {em[-1] if em else '—'} (C_k ≈ {math.exp((math.atan(2*h) + em[-1]*math.pi)/h) if em else 0:.1f}) ; {len(em)} cellules vides au total.")
open(os.path.join(HERE, "e148_tower_grid_all_primes_output.md"), "w").write("\n".join(L) + "\n")
print("\n".join(L))
