# Tour 10DO / Round 26-EH — test du chaînon `REST → borne uniforme du carrier → Re ρ = 1/2`

Module : `RhGapCriterion/Round26EHUniformCarrierBoundTest.lean` (graphe racine,
`lake build RhGapCriterion` OK, 0 `sorry`, 0 `admit`, 0 axiome, 7 `#print axioms` tous
`[propext, Classical.choice, Quot.sound]`).

Aucun nouvel objet terminal, aucun budget, aucune hypothèse ad hoc. La borne n'est
SUPPOSÉE nulle part : elle est nommée pour être mesurée.

---

## VERDICT

```text
VERDICT_C = ALL_EXISTING_QUANTITATIVE_CANDIDATES_REFUTED_BY_LEAN
```

Précision : « réfutés » signifie ici que **la borne visée n'est pas un maillon intermédiaire
mais la cible elle-même**, ce qui est prouvé par un IFF compilé, et qu'aucun objet existant
ne fournit d'estimation quantitative applicable.

---

## Le résultat décisif : la borne EST RH

```lean
uniformCarrierBoundAt_iff_half_le_re (ρ) :
  UniformCarrierBoundAt ρ ↔ 1 / 2 ≤ (ρ : ℂ).re

uniformCarrierBound_iff_trueZeroRightHalfPlane :
  UniformCarrierBound ↔ TrueZeroRightHalfPlane

uniformCarrierBound_iff_rh :
  UniformCarrierBound ↔ RiemannHypothesis
```

L'IFF avec `RiemannHypothesis` est **réellement compilé** — la mission l'exigeait avant
toute annonce d'équivalence. Il s'obtient parce que
`‖trueZeroCarrier ρ n‖ = p_n^(1/2 − Re ρ)` : « borné en `n` » est littéralement
« exposant `≤ 0` ».

Conséquence : dériver la borne n'est pas une étape vers RH, c'est prouver RH.

## La fermeture, néanmoins compilée (ÉTAPE 5 + point D de l'ÉTAPE 6)

```lean
uniformCarrierBound_forces_rh (h : UniformCarrierBound) : RiemannHypothesis
```

Confirme le point D : **une borne SUPÉRIEURE seule suffit**, la réflexion
(`reflectConjZero`, `Re = 1 − β`) fournit l'autre moitié. Inutile de chercher une borne
bilatérale.

## TEST DE PROVENANCE (ÉTAPE 2) — REJECTED_PROVENANCE_FREE

```lean
uniformTowerBoundAt_iff_half_le_re (z : ℂ) : UniformTowerBoundAt z ↔ 1 / 2 ≤ z.re
carrierBound_eq_towerBound (ρ) : UniformCarrierBoundAt ρ ↔ UniformTowerBoundAt (ρ : ℂ)
exists_unbounded_tower : ∃ z : ℂ, ¬ UniformTowerBoundAt z
```

La preuve se refait **à l'identique** pour un `z : ℂ` arbitraire. `ZEROHOOD_PROVENANCE_POINT
= AUCUN` : ni `IsNontrivialZetaZero ρ` ni `riemannZeta ρ = 0` n'intervient nulle part dans
l'énoncé ni dans sa preuve. Le carrier ne transporte aucune information de zérohood dans
cette propriété — cohérent avec 10DJ, où `reflectedRowCoeff` (seul apport de zérohood)
s'annule dans le quotient de retour.

## ÉTAPES 1 et 3 — audit ciblé du REST

`AUDIT_REST_10DO.txt` (commandes et sorties brutes) :

| candidat | fichier | statut |
|---|---|---|
| `reflectedPairRestPrimitive` | `Round26B4ReflectedPairLabelledTransport:692` | **une seule déclaration : sa `def`**. Aucune majoration, aucune norme. 21 occurrences, toutes dans des identités de décomposition. |
| `primitiveThetaPart` | idem `:313` | trois théorèmes (`_smoothedZeroPrimitive`, `_add`, `_congr`) : tous des identités. Aucune majoration. |
| `ReflectedPairRestSubexponential` | `Round26AL:184` | `def`, consommé 4× comme hypothèse `hrest`, **jamais conclu**. |
| `ZeroSideChannelSubexponential` | `Round26AL:178` | `def`, jamais conclu. |
| grammaire finie | `Round26EE` | **clos par contre-exemple compilé** (10DK) — interdit de réessayer. |
| isométries 10CZ | `Round26DT` | `scalar_partialIsometry_iff` : collapse, détecteur. |
| Mellin/Chebyshev 10DM–10DN | `Round26EG` | outil valide, mais direction autorisée non réalisable : voir ci-dessous. |

`CAN_BOUND_CARRIER = false` pour tous ; `ACTS_ON_TRUE_ZERO_DATA` vrai seulement pour les
identités, qui ne majorent rien.

## TEST B — REST_WITHOUT_RADIUS_CONTROL, contre-témoin compilé

```lean
rest_decomposition_permits_two_radii (hoff : (ρ : ℂ).re ≠ 1 / 2) (hx : 1 < x) :
  smoothedZeroPrimitive x = (LEFT ρ + RIGHT ρ) + REST ρ
  ∧ smoothedZeroPrimitive x = (LEFT ρ⋆ + RIGHT ρ⋆) + REST ρ⋆
  ∧ (ρ : ℂ).re ≠ (ρ⋆ : ℂ).re
```

La seule propriété compilée du REST vaut **simultanément** pour deux rayons distincts
`β` et `1 − β`. Elle ne peut donc rien fixer radialement.

## ÉTAPE 4 — usage correct de 10DM/10DN

La direction autorisée était : structure du vrai zéro / REST → estimation quantitative →
Mellin/Chebyshev → borne radiale. Elle échoue à sa **première flèche** : l'audit ci-dessus
montre qu'aucune estimation quantitative n'existe sur le REST. Le pont
`chebyshevExponentGivesLogDerivBound_of_half_lt` (10DN, prouvé) consomme
`ChebyshevErrorExponent θ` en entrée ; rien dans le corpus ne le produit depuis nos objets
structurels. `CHEBYSHEV_WITHOUT_PROVENANCE = confirmé`.

---

## L'information mathématique précise qui manque

Ce n'est pas « il faut trouver quelque chose ». C'est exactement :

> Aucune estimation compilée ne contrôle
> `primitiveThetaPart (reflectedPairRestPrimitive ρ) (p j)` uniformément en `j`,
> et rien dans le corpus ne dérive une telle estimation de la zérohood de `ρ` —
> la seule propriété compilée du REST étant une identité de décomposition valable
> pour tout `ρ` hors ligne, donc pour deux rayons distincts à la fois.

Et, indépendamment de cette lacune, la cible visée est compilée équivalente à RH
(`uniformCarrierBound_iff_rh`) : même comblée, elle ne serait pas un intermédiaire.
