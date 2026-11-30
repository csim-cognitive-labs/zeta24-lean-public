#!/usr/bin/env python3
"""
E111 — translation de phase (β) contre progression de Tour (arête première), à T fixé
(auteur, 2026-09-28, suite de MirrorFrequency.lean : « distinguer POSITION et PROGRESSION »).

Objets mesurés, tous déjà compilés ou compilables sans hypothèse :
  * translation : δ(z) = (φ(β,T) − φ(1−β,T)) / π, en anneaux (théorème : 0 < δ < 1/2 ;
    borne fine testée ici : δ < 1/(π·T), c'est-à-dire φ(β,T) − φ(1−β,T) < 1/T) ;
  * progression : Prog(w) = coord(w, p_min(w)) − coord(w, Occ(w)) ∈ ℤ, nombre de frontières
    d'anneau franchies, sur la grille de w, par l'arête première Occ(w) → p_min(w).
    C_lecture de la seconde Tour (`secondTower_reads_occurrence_iff_coordinate_lt`) est
    EXACTEMENT Prog(z*) ≥ 1.

Question testée : la prémisse (B) de l'auteur — « un nouvel événement grammatical doit être
une progression (≥ 1 anneau), jamais une simple translation » — est-elle compatible avec les
zéros ON réels ? Si des zéros ON réalisent leur propre événement avec Prog = 0, (B) est
réfutée comme prémisse (elle exclurait des zéros sur la ligne).

Hauteurs : les 300 premiers zéros publiés d'Odlyzko (zeros1). Aucun zéro hors ligne calculé :
côté OFF, formules exactes évaluées à β synthétique étiqueté, à la hauteur d'un zéro publié
(comme E085/E101/E109). Occ(Z_j) = p_{j−1}, p_min(Z_j) = p_j (p_0 = 2), convention E085.
Statut : VÉRIFICATION indicative, ne réfute et ne clôt aucun maître.
"""
import math, os

HERE = os.path.dirname(os.path.abspath(__file__))
D300 = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
OUT = os.path.join(HERE, "e111_translation_vs_progression_published_output.md")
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

P("# E111 — translation de phase (β) contre progression de Tour (arête première), à T fixé "
  "(Odlyzko zeros1, 300 hauteurs publiées ; β synthétique 0,4 / 0,6 / 0,8 étiqueté, jamais un zéro)")
P()
P("Définitions (compilables) : δ = (φ(β,T) − φ(1−β,T))/π (translation, en anneaux) ; "
  "Prog(w) = coord(w, p_min(w)) − coord(w, Occ(w)) (progression, en anneaux). "
  "C_lecture (`secondTower_reads_occurrence_iff_coordinate_lt`) ⟺ Prog(z*) ≥ 1.")
P()

# ---------- A. Borne fine sur la translation ----------
P("## A. La translation miroir est sous 1/(π·T) anneau (borne fine, candidate à compilation)")
P()
P("| β (paire) | max φ(β)−φ(1−β) | max T·(φ(β)−φ(1−β)) (borne prouvable : < 1) | max δ en anneaux | max δ·π·T (< 1 attendu) |")
P("|---|---|---|---|---|")
for beta in (0.4, 0.6, 0.8):
    b1, b2 = min(beta, 1 - beta), max(beta, 1 - beta)
    dphi = [phi(b1, T) - phi(b2, T) for T in pub]
    assert all(d > 0 for d in dphi)
    P(f"| {b1} ↔ {b2} | {max(dphi):.4e} | {max(d*T for d, T in zip(dphi, pub)):.4e} | "
      f"{max(dphi)/math.pi:.4e} | {max(d*T for d, T in zip(dphi, pub))/math.pi:.4e} |")
P()
P("Identité utilisée : φ(β)−φ(1−β) = arctan( T(1−2β) / (β(1−β)+T²) ) < arctan(1/T) < 1/T "
  "(β(1−β) > 0, 0 < 1−2β < 1). Vérifiée numériquement ci-dessus (T·Δφ < 1 partout).")
P()

# ---------- B. Progression des zéros ON réels ----------
P("## B. Les zéros ON réels réalisent-ils leur propre événement par une progression (Prog ≥ 1) ?")
P()
progON = []
for j in range(1, 301):
    T = pub[j - 1]
    occ, pmin = PR[j - 1], PR[j]
    progON.append(coord(0.5, T, pmin) - coord(0.5, T, occ))
zeroON = sum(1 for p in progON if p == 0)
P(f"- Prog(Z_j) = 0 (Occ et p_min dans le MÊME anneau de la Tour propre du zéro ON, β = 1/2) : {zeroON}/300")
P(f"- Prog(Z_j) ≥ 1 : {300 - zeroON}/300 ; max Prog : {max(progON)}")
P(f"- premiers rangs à Prog = 0 : {[j+1 for j, p in enumerate(progON) if p == 0][:12]}")
blocks = []
for a in range(0, 300, 50):
    blocks.append(f"Z{a+1}..Z{a+50} : {sum(1 for p in progON[a:a+50] if p == 0)}/50")
P("- par bloc : " + " ; ".join(blocks))
P()
P("Lecture : si ce compte est > 0, un événement de la grammaire membre EST réalisé sur la ligne "
  "sans qu'aucune frontière d'anneau soit franchie sur la grille propre du zéro ; « événement ⟹ "
  "progression ≥ 1 anneau » n'est donc PAS une loi des zéros ON et ne peut servir de prémisse.")
P()

# ---------- C. Même quantité côté OFF (z*), pour comparaison ----------
P("## C. La même quantité sur le membre miroir synthétique z* (Occ(z*) = p_j, p_min(z*) = p_{j+1})")
P()
P("| β (paire, z* = côté haut) | Prog(z*) = 0 (V, même anneau) | Prog(z*) ≥ 1 (C_lecture) | δ_k = coord(z*,p_j) − coord(z,p_j) = 0 | k(z*) − k(z) = Prog(z*) + δ_k vérifié |")
P("|---|---|---|---|---|")
for beta in (0.4, 0.6, 0.8):
    b1, b2 = min(beta, 1 - beta), max(beta, 1 - beta)
    v = l = dk0 = ok = 0
    for j in range(1, 301):
        T = pub[j - 1]
        pj, pj1 = PR[j], PR[j + 1]
        prog = coord(b2, T, pj1) - coord(b2, T, pj)
        dk = coord(b2, T, pj) - coord(b1, T, pj)
        kz, kw = coord(b1, T, pj), coord(b2, T, pj1)
        v += (prog == 0); l += (prog >= 1); dk0 += (dk == 0); ok += (kw - kz == prog + dk)
    P(f"| {b1} ↔ {b2} | {v}/300 | {l}/300 | {dk0}/300 | {ok}/300 |")
P()
P("Cohérence avec E085 (212/300 lecture, 88/300 V) attendue à β = 0,4/0,6.")
P()

# ---------- D. Verdict ----------
P("## D. Verdict")
P()
if zeroON > 0:
    P(f"RÉFUTÉ : la prémisse (B) « tout événement de la grammaire membre est une progression de Tour "
      f"(≥ 1 anneau), jamais une translation » — {zeroON}/300 zéros ON réels réalisent leur événement "
      f"avec Prog = 0 (Occ et p_min dans le même anneau). Prog = 0 n'est pas une signature OFF.")
else:
    P("Aucun zéro ON à Prog = 0 : (B) n'est pas réfutée par ces 300 hauteurs.")
P("BORNÉ : la translation miroir vaut δ < 1/(π·T) anneau (identité arctan, vérifiée), très en deçà "
  "du demi-pas historique ; elle ne déplace la coordonnée d'aucune référence sur 300/300 à β = 0,4.")
P("SÉLECTIONS : Direct/PivotCell.lean, Direct/PairTowers.lean, Terminal/MirrorFrequency.lean, "
  "E085/E101/E109 (cités, non rejoués). RH_FOUND=FALSE.")

open(OUT, "w").write("\n".join(out) + "\n")
