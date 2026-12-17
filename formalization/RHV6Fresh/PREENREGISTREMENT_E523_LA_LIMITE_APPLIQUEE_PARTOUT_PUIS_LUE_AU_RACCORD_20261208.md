# Pré-enregistrement E523 : la limite appliquée partout, puis lue au raccord sur la Tour elle-même (2026-12-08)

Écrit avant toute compilation. L'hypothèse de Riemann n'est pas démontrée par nous ; la preuve compilée est celle de
Levent Alpöge, avec Claude. Aucun `sorry`, aucun axiome, aucune hypothèse admise.

## Correction de l'auteur (2026-12-08) et erreur d'E522

« Si une limite existe, elle existe partout. » Dans E522, la limite a été appliquée en un seul point `p` et à la seule somme
totale ; le test demandait alors une borne sur la somme des autres termes en ce point. C'est une application incorrecte.
Application correcte : le plafond vaut en **tout** `x`. Or nous avons compilé, par nos preuves
(`RHV6Fresh.radial_le_of_remainder_growth`, `ClosureRoutes.lean`), qu'un plafond `‖S(x)‖ ≤ C·x^θ` valable pour tout `x > 1`
impose à **chaque** zéro la position `≤ θ`. La limite, parce qu'elle existe partout, se transporte donc sur chaque Tour,
et sur son terme en tout point, en particulier à son premier partagé. La somme des autres termes n'entre plus dans le test.

## Le test corrigé

Notations de `Bridge/StepN.lean` : `K`, `p = sharedPrime K`, `δ = K.radialShift`, `w = mirrorWeight K`,
`t(x) = nontrivialZeroResidueTerm x (mirrorIndex K)`, lecture exacte `‖t(p)‖ = w·p^(1/2+δ)`.

```lean
/-- La limite existe partout, à un exposant sous la position de la Tour. -/
def LimitEverywhereBelowTower (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ θ C : ℝ, θ < 1 / 2 + K.radialShift ∧ ∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ θ

/-- La limite lue au raccord, sur le terme de la Tour. -/
def TowerLimitAtJunction (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ θ : ℝ, θ < 1 / 2 + K.radialShift ∧
    ‖nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K)‖ ≤ mirrorWeight K * sharedPrime K ^ θ

theorem towerLimitAtJunction_of_limitEverywhere (K) : LimitEverywhereBelowTower K → TowerLimitAtJunction K
theorem junction_contradiction_tower (K) (h : TowerLimitAtJunction K) : False
```
Le premier théorème est le transport (nos preuves, Tour active : il est appliqué au miroir de `K`). Le second compare, au
premier partagé, l'amplitude imposée `w·p^θ` et la lecture exacte `w·p^(1/2+δ)`, avec `p > 1`.

## Les deux passages

* **Avec la contrainte** : `LimitEverywhereBelowTower K` par `own_ceiling` à `ε = δ/2`. Attendu : le test passe, la Tour
  restant active, sans appel à l'absence de porteur ni à RH directement.
* **Après retrait** : il faut `LimitEverywhereBelowTower K` par l'arithmétique seule. Le corpus a l'exposant 1 (Tchebychev)
  et `o(x)` ; il faut un exposant `< 1/2 + δ < 1`. Attendu : premier énoncé non démontré ; à vérifier par essais.
  Tout le reste de la chaîne (transport, lecture au raccord, contradiction) doit éviter la preuve externe (`assert_avoids`).

## Critères

Réussite de référence : `theorem reference_test (K : RHV6Fresh.OffCarrier) : False` par la chaîne ci-dessus, avec audit des
appels. Réussite après retrait : la même chaîne sans `own_ceiling`. Sinon : type exact de l'énoncé manquant et essais.
