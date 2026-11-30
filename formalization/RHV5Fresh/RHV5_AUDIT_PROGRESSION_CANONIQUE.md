# Audit — progression canonique des adresses et témoin de Lehmer (2026-09-17)

Objets : `selectedAddress`, `selectedState` (`Tower/SelectedState.lean`, compilés, sans hypothèse).
Convention du code : `z_n ↦ fnPrimeAtRank (nZeroSourceIndex z) = prime(n)` (premier zéro ↦ 2).
Scripts : `canonical_check.py`, `progression.py`, `lehmer.py` (mpmath.zetazero, sympy.prime).

## Rectifications de l'audit précédent
- `audit_cellexit_numeric.py` : le label « 1-based » correspondait à `prime(n+1)` ; la série
  conforme au code est 57/120 (non 59/120). Sans effet sur la conclusion.
- PCellExit ⟹ C⁺_a < p_{n+1} est une implication, pas une équivalence. La condition faible
  C⁺_a < p_{n+1} a été testée séparément : échec 14/60 puis 50/200.
- L'argument « tout l'aval est continu » est retiré (floor, rangs, comptage sont discrets).
- L'argument de « force RH » est retiré.

## Mesures (200 premiers zéros)
- (a) p_n ∈ cellule_n : vrai par construction.
- (b) p_{n+1} > C⁺_n : échoue 50/200.
- (c) progression sur la ligne k_{n+1} − k_n : {1:1, 2:13, 3:40, 4:56, 5:39, 6:30, 7:16, 8:5}.
- progression à même hauteur (T_b := T_a) : {0:50, 1:103, 2:36, 3:8, 4:3}.
- miroir OFF à même T : Δφ = arctan(β/T) − arctan((1−β)/T) ≈ (2β−1)/T, |Δφ| < 1/T ≪ π/T.
  La paire miroir a donc, à < 1/(πT) de maille près, la progression « même hauteur ».

## Témoin décisif : paire de Lehmer n = 6709 / 6710
T_a = 7005.0629, T_b = 7005.1006 (écart 0.0377) ; ancres 67349, 67369.
- terme de hauteur (T_b − T_a)·log p_{n+1}/π = 0.1334 < 1, absorbé par la partie entière ;
- progression sur la ligne k_b − k_a = 1 ; progression à même hauteur = 1 ;
- C⁺(a) = 67366.906 < 67369 : sortie vraie dans les deux configurations.

Toutes les quantités canoniques (adresses, cellules, contacts, sortie, progression) prennent
sur cette paire authentique DE LA LIGNE les mêmes valeurs que sur la configuration OFF de même
hauteur et mêmes ancres. Conséquence : aucune loi formulée sur ces quantités ne peut être à la
fois vraie pour tous les passages de la ligne et fausse pour la paire miroir. La seule grandeur
qui les distingue est T_b − T_a (> 0 sur la ligne, = 0 OFF), c'est-à-dire l'énoncé « pas deux
membres distincts à la même hauteur », qui est la cible terminale elle-même.

## Ce que cela n'affirme pas
Cela n'affirme pas qu'aucune route n'existe. Cela établit qu'une loi séparatrice doit porter
une minoration de (γ_{n+1} − γ_n)·log p_{n+1} (ou une grandeur équivalente) provenant d'un
objet extérieur aux quantités canoniques Tour/adresse/cellule, puisque celles-ci coïncident
sur la ligne (Lehmer) et OFF.
