#!/usr/bin/env python3
"""
E084-bis — objection de l'auteur (2026-09-23) : « donc les bonds ne sont pas gérés par ta règle … elle n'est pas
assez fine. » Où les bonds entrent :
  (1) entre les deux Tours : l'ordre donne Occ(z*) ≥ p_min(z) ; le substitut consécutif (d = 1) impose l'égalité
      (aucun bond entre les Tours) ; d = 2, 3 imitent un bond de d − 1 rangs entre les Tours.
  (2) dans la première Tour : cible constatée q(z) = dernier premier ≤ C⁺(z), bond avant J(z) = rang(q) − rang(p_min)
      (E082 : 95/300).
  (3) dans la deuxième Tour à rebours : sa cellule est un bloc ; son bond est arrière (premiers sous sa référence
      dans le même anneau) ou avant (premiers au-dessus, jusqu'à p_min(z) : les 79 échecs de E084-A).
Références possibles de la deuxième Tour (pivot attendu « le précédent ») :
  (i)   le premier précédant Occ(z*)                 (E084-A)
  (ii)  le premier précédant p_min(z)                (référence commune)
  (iii) le premier précédant q(z)                    (le bond de la première Tour inclus)
  (iv)  q(z) lui-même                                (la deuxième Tour repart de la cible de la première)
Formes de V (rayon terminal de la deuxième Tour sous p_min(z)) :
  C⁺ : rayon supérieur < p_min(z) ; C⁻ : rayon inférieur < p_min(z) (suggestion de l'auteur du 2026-09-23).
Zéros publiés Odlyzko (300) ; substitut sur la droite, non représentatif ; rien d'installé.
"""
import math, os
HERE = os.path.dirname(os.path.abspath(__file__))
pub = [float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()]
OUT = os.path.join(HERE, "e084b_reversed_tower_jumps_published_output.md")
def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(6000); RANK = {p: r for r, p in enumerate(PR)}
def phi(T): return math.atan(2 * T)
def ray(T, k): return math.exp((phi(T) + k * math.pi) / T)
def coord(T, q): return math.ceil((T * math.log(q) - phi(T)) / math.pi) - 1
def cell(T, q): k = coord(T, q); return ray(T, k), ray(T, k + 1)
def counted(cp): return max(p for p in PR if p <= cp)
def prec(p): return PR[RANK[p] - 1]

out = []
def P(s=""): out.append(s); print(s, flush=True)
P("# E084-bis — les bonds et la deuxième Tour à rebours (Odlyzko zeros1, 300 zéros publiés ; substitut sur la droite, indicatif)")
P()
P("Première Tour Z_j : p_min = p_j, cible q(Z_j) ≥ p_j (bond avant J). Deuxième Tour Z_{j+d} (d = 1 : aucun bond entre les Tours ; d = 2, 3 : bond de d−1 rangs). V = rayon terminal de la deuxième Tour < p_min(Z_j), forme C⁺ ou C⁻.")
P()
P("| d | bond entre Tours | référence de la deuxième Tour | V (C⁺) | V (C⁻) | V (C⁺) si J(Z_j)=0 | V (C⁺) si J(Z_j)≥1 |")
P("|---|---|---|---|---|---|---|")
for d in (1, 2, 3):
    pairs = [(j, pub[j - 1], pub[j - 1 + d]) for j in range(1, 300 - d + 1)]
    for name, ref in (("(i) précédent Occ(z*)", lambda j: prec(PR[j - 1 + d])),
                      ("(ii) précédent p_min(z)", lambda j: prec(PR[j])),
                      ("(iii) précédent q(z)", None), ("(iv) q(z)", None)):
        vp = vm = n0 = v0 = n1 = v1 = 0
        for j, T1, T2 in pairs:
            pmin = PR[j]; cm1, cp1 = cell(T1, pmin); q = counted(cp1); J = RANK[q] - j
            r = ref(j) if ref else (prec(q) if name.startswith("(iii)") else q)
            cm, cp = cell(T2, r)
            a, b = cp < pmin, cm < pmin
            vp += a; vm += b
            if J == 0: n0 += 1; v0 += a
            else: n1 += 1; v1 += a
        P(f"| {d} | {d-1} rang(s) | {name} | {vp}/{len(pairs)} | {vm}/{len(pairs)} | {v0}/{n0} | {v1}/{n1} |")
P()
P("Lecture : la forme C⁻ est automatique dès que la référence est sous p_min(z) (rayon inférieur < référence) ; elle n'est un constat que pour (iii)/(iv) avec bond. La forme C⁺ échoue quand le bloc de la deuxième Tour, autour de sa référence, s'étend jusqu'à p_min(z).")
P()
P("## Échecs de (ii) forme C⁺ (d = 1) selon le bond de la première Tour et la taille du bloc de la deuxième")
P()
from collections import Counter
c = Counter()
for j in range(1, 300):
    T1, T2 = pub[j - 1], pub[j]; pmin = PR[j]
    cm1, cp1 = cell(T1, pmin); J = RANK[counted(cp1)] - j
    cm, cp = cell(T2, prec(pmin)); blk = [p for p in PR if cm < p <= cp]
    c[(J > 0, cp < pmin, len(blk))] += 1
P("| bond première Tour | V (C⁺) | taille du bloc à rebours | paires |")
P("|---|---|---|---|")
for (jb, v, n), m in sorted(c.items()):
    P(f"| {'J≥1' if jb else 'J=0'} | {'oui' if v else 'non'} | {n} | {m} |")
open(OUT, "w").write("\n".join(out) + "\n")
