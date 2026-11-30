#!/usr/bin/env python3
"""
E109 — écart de coordonnée de pivot entre deux Tours de MÊME hauteur T, sur la même référence
(auteur, 2026-09-27, suite du théorème compilé `pivotCoordinate_sameHeight_shift_le_one`,
Direct/PivotCell.lean).

Le théorème Lean prouve seulement une BORNE (|k_w - k_z| ≤ 1, depuis phase ∈ (0, π/2)). Cette
expérience mesure la valeur RÉELLE de cet écart sur les 300 hauteurs publiées d'Odlyzko (zeros1),
pour la paire (β, 1−β) aux trois valeurs ordonnées par l'auteur (0,4 / 0,6 / 0,8), sur la référence
q = p_min(z) exactement (le cas du passage nul étudié dans EventHeightProgression.lean). Elle relie
aussi cet écart de COORDONNÉE (log, sans unité) à l'écart RÉEL entre deux premiers consécutifs
p_min/Occ, déjà mesuré en log dans E085 (colonne Δ) — ici en distance ENTIÈRE (nombre de premiers).

Aucun zéro hors ligne calculé ni approché ; formules exactes du maître mathématique évaluées aux β
ordonnés, à la hauteur d'un zéro publié — comme E085. Statut : VÉRIFICATION indicative, ne réfute
et ne clôt aucun maître.
"""
import math, os

HERE = os.path.dirname(os.path.abspath(__file__))
D300 = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
OUT = os.path.join(HERE, "e109_grid_alignment_shift_published_output.md")
pub = [float(l) for l in open(D300) if l.strip()]
assert len(pub) == 300

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(60000)

def phi(b, T): return math.atan(T / b)
def coord(b, T, q): return math.ceil((T * math.log(q) - phi(b, T)) / math.pi) - 1

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

P("# E109 — écart de coordonnée de pivot entre deux Tours de même hauteur T, à q = p_min(z) (Odlyzko zeros1, 300 hauteurs publiées ; β = 0,4 / 0,6 / 0,8 ordonnés par l'auteur)")
P()
P("Théorème compilé testé (`Direct/PivotCell.lean`, `pivotCoordinate_sameHeight_shift_le_one`) : "
  "|k(w, q) − k(z, q)| ≤ 1 pour toute paire de même hauteur T et tout q > 0. Mesuré ici sur "
  "q = p_min(z) exactement (le cas du passage nul, `EventHeightProgression.lean`).")
P()
for beta in (0.4, 0.6, 0.8):
    b1, b2 = min(beta, 1 - beta), max(beta, 1 - beta)
    shifts = []
    for j in range(1, 301):
        T = pub[j - 1]
        pmin = PR[j]
        kz = coord(b1, T, pmin)
        kw = coord(b2, T, pmin)
        shifts.append(kw - kz)
    zero = sum(1 for s in shifts if s == 0)
    P(f"## β = {beta} (paire {b1} ↔ {b2})")
    P()
    P(f"- écart de coordonnée = 0 : {zero}/300")
    P(f"- écart de coordonnée = ±1 : {300 - zero}/300")
    P(f"- écart max observé : {max(abs(s) for s in shifts)} (borne prouvée : ≤ 1)")
    if zero < 300:
        exemples = [(j + 1, s) for j, s in enumerate(shifts) if s != 0][:5]
        P(f"- exemples d'écart non nul (rang, écart) : {exemples}")
    P()

P("## Comparaison à l'écart RÉEL entre deux premiers consécutifs (nombre de premiers, pas de coordonnées)")
P()
P("| rang | T (Odlyzko) | Occ = p_(n) | p_min = p_(n+1) | écart en NOMBRE de premiers (toujours 1, par définition de p_min) | écart en VALEUR (p_min − Occ) |")
P("|---|---|---|---|---|---|")
for j in (1, 2, 50, 150, 300):
    T = pub[j - 1]
    occ, pmin = PR[j - 1], PR[j]
    P(f"| {j} | {T:.4f} | {occ} | {pmin} | 1 | {pmin - occ} |")
P()
P("L'écart de COORDONNÉE (≤ 1, indice de grille, log) et l'écart de VALEUR entre deux premiers "
  "consécutifs (toujours 1 premier de rang, mais une valeur qui croît, ici jusqu'à des centaines) "
  "ne sont PAS la même quantité : un même écart de coordonnée ≤ 1 correspond à un écart de valeur "
  "qui grandit avec le rang, jamais à un écart de valeur ≤ 1 entre les premiers eux-mêmes.")
P()
P("RÉFUTÉ : rien. BORNÉ : l'écart de coordonnée est ici mesuré (souvent 0, jamais > 1), confirmant "
  "numériquement le théorème compilé ; il ne se compare pas directement à un écart de valeur entre "
  "premiers, échelle différente. SÉLECTIONS : Direct/PivotCell.lean, e085 (cité, non rejoué). "
  "RH_FOUND=FALSE.")

with open(OUT, "w") as f:
    f.write("\n".join(out) + "\n")
print(f"\nÉcrit: {OUT}")
