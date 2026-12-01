# E208 — ancrage du régime ON et premiers passages

## 1. Fonction de Hardy sur une grille (numérique)
grille : pas 0.01, 54235 points jusqu'à 542.85 ; 300 changements de signe de Z
[PASS] Nombre de changements de signe de Z sous T_300 + 1 = 300 — 300
[PASS] Chaque changement de signe coïncide avec une hauteur publiée (écart max ≤ 1e-7) — écart max 4.99e-10

## 2. Comptage total aux milieux entre zéros consécutifs (mpmath `nzeros`, numérique)
[PASS] N(milieu_n) = n pour n = 0..300 (comptage total = rang) — écarts 0
[PASS] D(milieu_n) = N − N₀(signes) = 0 pour n = 0..300 — max 0
[PASS] Coupures : N(14,15,17,22,23,28) = 0,1,1,2,2,3 (Lean : 15, 22, 28 ; Arb E176 : 14, 17, 23, 28) — {14: 0, 15: 1, 17: 1, 22: 2, 23: 2, 28: 3}

## 3. Argument S(T) = N(T) − θ(T)/π − 1 et points de Gram (numérique)
max |S(T)| sur ]20, 542.8] : 1.143
|S(T)| dépasse 1 pour la première fois en T ≈ 282.46
[PASS] |S(T)| < 3/2 sur ]20, T_300 + 1], et |S| > 1 atteint (observation : aucune borne en 1 ne tient) — max 1.143
points de Gram : 299 (n = 0..298) ; loi de Gram vérifiée sur 292/299
[PASS] La loi de Gram est VIOLÉE au moins une fois sous T_300 (elle n'est pas une loi) — 7 violations, première en n = 126

## 4. Registre des premiers zéros (statut de chaque colonne dans l'en-tête)
[PASS] Chaque hauteur publiée (1..300) est encadrée par un changement de signe de Z (zéro ON d'ordre impair)
[PASS] Z'(T_n) ≠ 0 pour n = 1..300 (simplicité numérique, non certifiée ici) — min |Z'| = 7.932e-01
[PASS] D(T_n) = 0 aux 300 premières hauteurs

## 5. Lecture : ce qui rend D(T) = 0 sur chaque intervalle
- Sur [0, 15], [0, 22], [0, 28] : Lean démontre N = 1, 2, 3 ; chaque pas de comptage vaut UN ; une rupture coûterait DEUX
  (`lowCount_eq_zero_of_count_step`). Donc W = 0 et D = 0 : c'est la PARITÉ du pas (membre bas + miroir) qui ferme, pas la
  lecture de la ligne. N₀ n'y est jamais lu directement.
- Sur ]28, 543] : la liste exhaustive d'E174 (Arb) et les changements de signe donnent N = N₀(signes) numériquement ;
  aucune de ces égalités n'est un théorème du dépôt.
- Propriété exacte qui annule D sur un intervalle (démontrée comme CARACTÉRISATION) : `counting_increment_eq_iff_noOffInInterval` :
  ΔD(T, U) = 0 ⟺ aucun membre hors ligne de hauteur dans ]T, U]. Elle ne dérive rien ; elle dit ce qu'il faut interdire.

RÉSULTAT : 10 PASS, 0 FAIL ; durée 453 s
