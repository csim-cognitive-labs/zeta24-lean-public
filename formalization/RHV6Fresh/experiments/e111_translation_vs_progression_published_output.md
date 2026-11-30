# E111 — translation de phase (β) contre progression de Tour (arête première), à T fixé (Odlyzko zeros1, 300 hauteurs publiées ; β synthétique 0,4 / 0,6 / 0,8 étiqueté, jamais un zéro)

Définitions (compilables) : δ = (φ(β,T) − φ(1−β,T))/π (translation, en anneaux) ; Prog(w) = coord(w, p_min(w)) − coord(w, Occ(w)) (progression, en anneaux). C_lecture (`secondTower_reads_occurrence_iff_coordinate_lt`) ⟺ Prog(z*) ≥ 1.

## A. La translation miroir est sous 1/(π·T) anneau (borne fine, candidate à compilation)

| β (paire) | max φ(β)−φ(1−β) | max T·(φ(β)−φ(1−β)) (borne prouvable : < 1) | max δ en anneaux | max δ·π·T (< 1 attendu) |
|---|---|---|---|---|
| 0.4 ↔ 0.6 | 1.4132e-02 | 2.0000e-01 | 4.4982e-03 | 6.3662e-02 |
| 0.4 ↔ 0.6 | 1.4132e-02 | 2.0000e-01 | 4.4982e-03 | 6.3662e-02 |
| 0.19999999999999996 ↔ 0.8 | 4.2389e-02 | 6.0000e-01 | 1.3493e-02 | 1.9099e-01 |

Identité utilisée : φ(β)−φ(1−β) = arctan( T(1−2β) / (β(1−β)+T²) ) < arctan(1/T) < 1/T (β(1−β) > 0, 0 < 1−2β < 1). Vérifiée numériquement ci-dessus (T·Δφ < 1 partout).

## B. Les zéros ON réels réalisent-ils leur propre événement par une progression (Prog ≥ 1) ?

- Prog(Z_j) = 0 (Occ et p_min dans le MÊME anneau de la Tour propre du zéro ON, β = 1/2) : 88/300
- Prog(Z_j) ≥ 1 : 212/300 ; max Prog : 4
- premiers rangs à Prog = 0 : [20, 26, 28, 33, 43, 44, 45, 48, 49, 50, 52, 57]
- par bloc : Z1..Z50 : 10/50 ; Z51..Z100 : 11/50 ; Z101..Z150 : 12/50 ; Z151..Z200 : 17/50 ; Z201..Z250 : 18/50 ; Z251..Z300 : 20/50

Lecture : si ce compte est > 0, un événement de la grammaire membre EST réalisé sur la ligne sans qu'aucune frontière d'anneau soit franchie sur la grille propre du zéro ; « événement ⟹ progression ≥ 1 anneau » n'est donc PAS une loi des zéros ON et ne peut servir de prémisse.

## C. La même quantité sur le membre miroir synthétique z* (Occ(z*) = p_j, p_min(z*) = p_{j+1})

| β (paire, z* = côté haut) | Prog(z*) = 0 (V, même anneau) | Prog(z*) ≥ 1 (C_lecture) | δ_k = coord(z*,p_j) − coord(z,p_j) = 0 | k(z*) − k(z) = Prog(z*) + δ_k vérifié |
|---|---|---|---|---|
| 0.4 ↔ 0.6 | 95/300 | 205/300 | 300/300 | 300/300 |
| 0.4 ↔ 0.6 | 95/300 | 205/300 | 300/300 | 300/300 |
| 0.19999999999999996 ↔ 0.8 | 95/300 | 205/300 | 299/300 | 300/300 |

Cohérence avec E085 (212/300 lecture, 88/300 V) attendue à β = 0,4/0,6.

## D. Verdict

RÉFUTÉ : la prémisse (B) « tout événement de la grammaire membre est une progression de Tour (≥ 1 anneau), jamais une translation » — 88/300 zéros ON réels réalisent leur événement avec Prog = 0 (Occ et p_min dans le même anneau). Prog = 0 n'est pas une signature OFF.
BORNÉ : la translation miroir vaut δ < 1/(π·T) anneau (identité arctan, vérifiée), très en deçà du demi-pas historique ; elle ne déplace la coordonnée d'aucune référence sur 300/300 à β = 0,4.
SÉLECTIONS : Direct/PivotCell.lean, Direct/PairTowers.lean, Terminal/MirrorFrequency.lean, E085/E101/E109 (cités, non rejoués). RH_FOUND=FALSE.
