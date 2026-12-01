# Pré-enregistrement E493 : la somme en tente d'E492 écrite avec les fonctions L sur une droite verticale (2026-12-01)

Écrit avant compilation. Suite d'E492 (`StepR`, `StepS`, `StepT`), dépôt privé, `main` `86ec43f7`.
Paquet `formalization/RHClosure`, Lean `v4.35.0`. Dépendance GRH : `lsernau/grh-lean`,
révision `72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec Claude, Apache 2.0).

## But

E492 donne la quantité arithmétique exacte : `Σ_{a<ν<b} λ(ν)·K(ν)/ν`, `K` la tente de sommet `p` sur `[a, b]`.
Le lemme manquant L1 est la formule explicite contre la tente. Elle se démontre en deux temps :

1. écrire la somme comme une intégrale sur une droite verticale `Re s = σ > 0`, contre la série de Dirichlet des
   poids, puis identifier cette série avec les dérivées logarithmiques des fonctions L ;
2. déplacer la droite vers la gauche et ramasser les résidus aux zéros.

E493 vise le temps 1, appliqué directement à la tente (pas de noyau lisse, pas de passage à la limite) : la tente
est continue, à support compact dans `]0, ∞[`, et sa transformée de Mellin décroît en `1/|s|²` (E492, S1).
Le temps 2 n'est pas tenté ici.

## Énoncés visés

`K̂(s) = ∫_0^∞ K(t)·t^{s−1} dt` (transformée de Mellin de la tente, prolongée par `0` hors de `]a, b[`).

| # | Fichier | Énoncé | Source | Réussite |
|---|---|---|---|---|
| U1 | StepU | `K̂(s) = [(b−p)·∫_a^p (t−a)·t^{s−1} dt + (p−a)·∫_p^b (b−t)·t^{s−1} dt]/(b−a)` pour tout `s` | définition | compilé |
| U2 | StepU | pour `s ≠ 0`, `s ≠ −1` : `s(s+1)·K̂(s) = [(b−p)·a^{s+1} + (p−a)·b^{s+1}]/(b−a) − p^{s+1}` | U1, E492 S1 | compilé |
| V1 | StepV | pour `Re s = σ ≥ −1`, `s ≠ 0`, `s ≠ −1` : `‖K̂(s)‖ ≤ 2·b^{σ+1}/(‖s‖·‖s+1‖)` | U2 | compilé |
| V2 | StepV | pour `σ > 0` et `x > 0` : `K(x) = (1/2π)·∫ x^{−(σ+iy)}·K̂(σ+iy) dy` (inversion de Mellin) | V1, Mathlib `mellinInv_mellin_eq` | compilé |
| W1 | StepW | pour `σ > 0` : `Σ_{a<ν<b} λ(ν)·K(ν)/ν = (1/2π)·∫ L(λ, 1+σ+iy)·K̂(σ+iy) dy`, où `L(λ, s) = Σ_ν λ(ν)·ν^{−s}` | V2, échange somme-intégrale | compilé |
| X1 | StepX | pour `Re s > 1`, `d ≡ 7 mod 8`, `M` premier à `d` : `L(λ, s) = logDerivMean(s) + s/((s−1)·φ(M))`, c'est-à-dire `(1/φ(M))·[1/(s−1) + Σ_ξ (L̃'/L̃(s, ξ·χ_K) − L̃'/L̃(s, ξ))]` | leur `LSeriesHasSum_mul_vonMangoldt` | compilé |
| X2 | StepX | assemblage : `Σ_{a<ν<b} λ(ν)·K(ν)/ν = (1/2π)·∫ [logDerivMean(1+σ+iy) + (1+σ+iy)/((σ+iy)·φ(M))]·K̂(σ+iy) dy` | W1, X1 | compilé |
| X3 | tous | aucun énoncé ne dépend de `New.grh`, `riemannHypothesis`, `RiemannHypothesis`, `classCeiling`, `eventually_primeError_le_rpow`, `entireL_ne_zero_of_primeError_le` | `assert_avoids` | passé |

Au plus deux essais de compilation par fichier. Un fichier qui échoue arrête ceux qui en dépendent.

## Règles de lecture, écrites d'avance

* X2 est une identité exacte entre la somme sur les premiers et une intégrale des fonctions L **à droite de la
  bande critique** (`Re s = 1 + σ > 1`). Aucun zéro n'y apparaît. Ce n'est pas la formule explicite.
* Ce qui restera après X2 : déplacer la droite de `Re s = 1 + σ` vers la gauche. Il y faut la croissance de
  `L'/L` sur des horizontales et un décompte des zéros, pour les `2φ(M)` fonctions L. E493 ne les fournit pas.
* Le pôle en `s = 1` (terme `1/((s−1)·φ(M))`) donnera, au déplacement, le terme principal `I(1/t)/((b−a)·φ(M))`
  de T1 (E492). Lecture, non compilée ici.
* X1 reprend le calcul fait par Alpöge avec Claude à l'intérieur de leur preuve de `isPolar_primeError`
  (orthogonalité des caractères) ; le crédit leur revient.
* Aucune contradiction n'est visée. Aucune affirmation sur les zéros.
* Si seuls certains fichiers compilent, le rapport dit exactement lesquels, avec les erreurs des autres.
