#!/usr/bin/env python3
"""
Audit numérique de la lecture « atteint » (sixième correction du 2026-09-22, maître
mathématique RHV6 §6/§9) sur les zéros PUBLIÉS d'Odlyzko (table `zeros1`, 15 premiers
zéros, β = 1/2), avec les 15 paires historiques (C⁻, C⁺) de la table E071 recopiées du
script `proper_state_fidelity_published.py` (maître mathématique §5.g).

Statut : VERIFICATION, jamais DEFINITION. Un résultat numérique sur des zéros publiés
ne réfute jamais un énoncé de maître ; il ne réfute que l'implémentation testée.
Aucun zéro synthétique (règle de l'auteur : « je réfute tout test de zéro synthétique »).
Aucun recul n'est calculé ni considéré (le recul n'est jamais étudié).

Définitions transcrites (Lean `Direct/Reached.lean`, RHV3Lean) :
  cellule(S)           = [C⁻, C⁺]                       (unique intervalle algébrique de l'état)
  p atteint par S     :⇔ p ≤ C⁺                        (p compté jusqu'au dernier rayon)
  nZeroSourceIndex z   = j − 1 pour le j-ième zéro publié (lecture de la définition, cf.
                         c_lecture_rank_audit_published.py)
  occurrence z         = p_{n(z)}          (p_0 = 2)
  expectedMinimum z    = p_{n(z)+1}

Colonnes : zéro, T, C⁻, C⁺, n, Occ, p_min, Occ atteint, p_min atteint, premiers dans la
cellule, p_min ∈ cellule, Occ ∈ cellule ; puis, sur chaque passage consécutif publié
Z_j → Z_{j+1} : p_min(Z_j) atteint par Z_{j+1}.

Usage : python3 reached_audit_published.py [chemin du fichier de zéros]
"""
import math, os, sys

path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "data", "odlyzko_zeros1_first300.txt")
PUB = [float(l) for l in open(path) if l.strip()]

E071 = [
    (1, 4, 3, 2.711958785357, 3.386956682246),
    (2, 10, 5, 4.797132274455, 5.570367919385),
    (3, 14, 7, 6.175152195952, 7.001627926974),
    (4, 22, 11, 10.203703046818, 11.313628568043),
    (5, 26, 13, 12.519750118410, 13.772789780756),
    (6, 33, 17, 16.439726768932, 17.872880198571),
    (7, 37, 19, 17.793212164201, 19.213121613095),
    (8, 42, 23, 21.787932306575, 23.426433450072),
    (9, 50, 29, 27.238888230768, 29.081100356062),
    (10, 53, 31, 29.270397379051, 31.177417414409),
    (11, 60, 37, 36.161272714734, 38.370820037842),
    (12, 66, 41, 40.487406789284, 42.804675692522),
    (13, 70, 43, 41.755998180273, 44.025942761549),
    (14, 74, 47, 46.868149741354, 49.352196508088),
    (15, 81, 53, 51.016414041189, 53.538235430116),
]

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
P = primes_upto(200)

rows = []
for (j, k, pivot, cm, cp) in E071:
    T = PUB[j - 1]
    n = j - 1
    occ, pmin = P[n], P[n + 1]
    incell = [p for p in P if cm <= p <= cp]
    rows.append((j, T, cm, cp, n, occ, pmin, occ <= cp, pmin <= cp, incell, pmin in incell, occ in incell))

out = []
out.append("# Lecture « atteint » sur les 15 certificats E071 (zéros publiés d'Odlyzko)\n")
out.append("Statut : VERIFICATION. Aucun recul calculé. Aucun zéro synthétique.\n")
out.append("| zéro | T | C⁻ | C⁺ | n | Occ | p_min | Occ atteint | p_min atteint | premiers dans [C⁻,C⁺] | p_min ∈ cellule | Occ ∈ cellule |")
out.append("|---|---|---|---|---|---|---|---|---|---|---|---|")
for r in rows:
    j, T, cm, cp, n, occ, pmin, ro, rp, incell, pin, oin = r
    out.append(f"| Z{j} | {T:.9f} | {cm:.6f} | {cp:.6f} | {n} | {occ} | {pmin} | {ro} | {rp} | {incell} | {pin} | {oin} |")
c_occ = sum(r[7] for r in rows); c_pmin = sum(r[8] for r in rows)
c_pin = sum(r[10] for r in rows); c_oin = sum(r[11] for r in rows)
c_multi = sum(len(r[9]) >= 2 for r in rows); c_one = sum(len(r[9]) == 1 for r in rows)
out.append("")
out.append(f"- Occurrence atteinte (Occ ≤ C⁺) : {c_occ}/15")
out.append(f"- Minimum attendu atteint (p_min ≤ C⁺) : {c_pmin}/15")
out.append(f"- Cellule contenant le minimum attendu : {c_pin}/15 ; contenant l'occurrence : {c_oin}/15")
out.append(f"- Cellules à un seul premier : {c_one}/15 ; à plusieurs premiers : {c_multi}/15 ; vides : {15 - c_one - c_multi}/15")
out.append("")
out.append("## Passages consécutifs publiés Z_j → Z_{j+1} : p_min(Z_j) atteint par l'état de Z_{j+1}\n")
out.append("| passage | p_min(Z_j) | C⁺(Z_{j+1}) | atteint |")
out.append("|---|---|---|---|")
c_pass = 0
for a, b in zip(rows, rows[1:]):
    pm = a[6]; cpb = b[3]; ok = pm <= cpb; c_pass += ok
    out.append(f"| Z{a[0]} → Z{b[0]} | {pm} | {cpb:.6f} | {ok} |")
out.append(f"\n- p_min du prédécesseur atteint au successeur : {c_pass}/14")
text = "\n".join(out) + "\n"
print(text)
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "reached_audit_published_output.md"), "w") as f:
    f.write(text)
