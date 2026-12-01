# Pré-enregistrement E490 : convexité de la somme d'Alpöge et Claude, interpolation entre deux rencontres, écarts à l'exposant 3/4 (2026-12-01)

Écrit avant compilation. Reprise d'E489 au maillon `ceiling_everywhere_of_meetings_and_gaps` (O5).

Lieu : paquet `formalization/RHClosure` (Lean v4.35.0), fichier `Bridge/StepP.lean`, importe `Bridge.StepO`.
La preuve externe (`lsernau/grh-lean`, Apache 2.0) reste une dépendance. `New.grh`, `riemannHypothesis` et
`RiemannHypothesis` ne sont pas appelés (contrôle `assert_avoids` sur chaque énoncé).

## Lecture, avant compilation

Somme gardée telle quelle : `R_M(x) = primeError d M x`, poids `λ(ν) = Λ(ν)(1 − (ν/d)) ≥ 0` pour `ν ≡ 1 mod M`.
Posons `F(x) = x·R_M(x) + x·log x/φ(M) + c·x`, `c = Re logDerivMean(1)`. Par `primeError_eq_sum`,
`F(x) = Σ_ν λ(ν)(x/ν − 1)⁺` : somme à poids positifs de fonctions convexes, donc convexe.

Pour `0 < a < b` et `x ∈ [a, b]`, la corde de `F` donne, les poids `(b−x)a/((b−a)x)` et `(x−a)b/((b−a)x)` étant
positifs de somme `1` et le terme `c·x` étant affine :

`R(x) ≤ max(R(a), R(b)) + [corde de x·log x − x·log x] / (φ(M)·x)`.

L'écart de corde de `x·log x` (dérivée seconde `1/x ≤ 1/a`) est au plus `(b−a)²/(8a)`, d'où l'erreur visée
`(b−a)²/(8·φ(M)·a²)`.

Suite où les plafonds sont disponibles : `classCeiling` vaut pour **tout** `x` assez grand, donc à **toutes** les
rencontres `M_n` (tous les premiers), pour chaque premier `d` de la classe `9240q − 1 mod 18480q`. La condition de
congruence porte sur `d`, pas sur `M_n`. La condition `ν ≡ 1 mod M` porte sur le support des poids : elle dit où
`F` a ses coins, pas où les plafonds valent. La borne d'écarts doit donc porter sur les premiers consécutifs.

Bornes d'écarts dans les dépendances (lecture faite avant d'écrire ce fichier) : Bertrand (Mathlib,
`M_{n+1} ≤ 2M_n`) et `LogGapsVanish` (notre port du théorème des nombres premiers, `log(M_{n+1}/M_n) → 0`, sans
vitesse). Aucune borne `M_{n+1} − M_n ≤ M_n^θ` avec `θ < 1`, ni dans Mathlib, ni dans le paquet externe, ni chez
nous.

Marge d'exposant : `entireL_ne_zero_of_primeError_le` exige `1/2 < β` et un plafond d'exposant `β − 1` pour tout
`x` assez grand (`IsPolar.landau` exige `0 < β`). Avec des écarts `≤ M_n^θ`, l'erreur est `≤ M_n^{2θ−2}/8` : il
faut `2θ − 1 ≤ β`. Le plafond de leur preuve a `β = 8ε + 1/2`. Donc `θ ≤ 3/4` ne coûte aucune marge ; pour
`3/4 < θ ≤ 1` on obtient l'absence de zéro à droite de `2θ − 1`.

## Énoncés visés

| # | Énoncé | Source | Réussite |
|---|---|---|---|
| P1 forme | pour `0 < x ≤ A` : `x·R(x) + x·log x/φ(M) + c·x = Σ_{ν ∈ [1,A]} λ(ν)(x/ν − 1)⁺` | `primeError_eq_sum` | compilé |
| P2 convexité | `F` convexe sur `]0, ∞[` (`ConvexOn`) | P1, `λ ≥ 0` | compilé |
| P3 corde de `x log x` | pour `0 < a < b`, `x ∈ [a,b]` : corde − `x·log x ≤ (b−a)²/(8a)` | nous | compilé, constante `1/8` |
| P4 interpolation | pour `0 < a < b`, `x ∈ [a,b]` : `R(x) ≤ max(R(a), R(b)) + (b−a)²/(8·φ(M)·a²)` | P2, P3 | compilé |
| P5 des rencontres à toute échelle | plafond aux rencontres d'exposant `β − 1`, `0 ≤ β ≤ 1`, écarts `M_{n+1} − M_n ≤ M_n^θ` avec `2θ − 1 ≤ β` (hypothèse explicite) ⟹ plafond à toute échelle d'exposant `β' − 1`, `β' > β` | P4 | compilé |
| P6 critère avec les seuls écarts | `θ ≤ 1`, écarts `≤ M_n^θ` pour tout `n` assez grand ⟹ `entireL χ ρ ≠ 0` pour `Re ρ > max(1/2, 2θ − 1)` ; le plafond utilisé est celui **aux rencontres** (`classCeiling_at_meetings`) | P5, leur critère | compilé |
| P7 indépendance | P1 à P6 ne dépendent ni de `New.grh`, ni de `riemannHypothesis`, ni de `RiemannHypothesis` | fermeture des constantes | passé |

## Règles de lecture, écrites d'avance

* P3 : si la constante `1/8` n'est pas atteinte, la constante obtenue est consignée telle quelle (la voie
  élémentaire `log t ≤ t − 1` donne `1/4`).
* P5 remplace l'hypothèse d'E489 (`log(M_{n+1}/M_n) ≤ M_{n+1}^{β−1}`, soit `θ ≈ β ≈ 1/2`) par `θ ≤ (1+β)/2`,
  soit `θ ≤ 3/4` pour `β` proche de `1/2`. Des écarts d'exposant `< 3/4` sont connus sans hypothèse dans la
  littérature (Ingham `5/8`, Baker–Harman–Pintz `0,525`) ; **aucun n'est formalisé dans nos dépendances**. L'hypothèse
  reste donc un argument du théorème, non admise.
* P6 ne prouve rien de plus que leur théorème, dont le plafond vaut à toute échelle sans hypothèse d'écarts.
  Ce que P6 dit : avec leur plafond lu **aux seules rencontres**, il ne manque qu'une borne d'écarts d'exposant
  `3/4`.
* La somme reste la leur. La Tour n'entre dans aucun maillon.
* Au plus deux essais de compilation. Tout échec est consigné avec ses erreurs exactes.
