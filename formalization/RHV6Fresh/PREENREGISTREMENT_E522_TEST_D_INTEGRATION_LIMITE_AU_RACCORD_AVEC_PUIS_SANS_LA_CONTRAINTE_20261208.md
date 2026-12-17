# Pré-enregistrement E522 : test d'intégration de la limite au raccord, avec la contrainte puis sans elle (2026-12-08)

Écrit avant toute compilation. L'hypothèse de Riemann n'est pas démontrée par nous ; la preuve compilée est celle de
Levent Alpöge, avec Claude. Aucun `sorry`, aucun axiome, aucune hypothèse admise. Point de départ : E521 (`StepBV1`–`StepBV7`).

## Consigne reçue (résumé)

1. Figer un test d'intégration : une Tour supposée hors ligne, son miroir au raccord sortant, `p = M_n` son premier partagé ;
   écrire le type Lean exact de la limite quantitative au raccord (somme, poids, signe, constante, quantificateurs), choisie
   pour porter la contradiction. 2. Faire passer ce test avec le théorème d'Alpöge, la Tour restant une hypothèse active
   (pas de fermeture par appel direct à RH ou à l'absence de porteur) ; sinon, donner l'inégalité exacte qui manque.
3. Retirer Alpöge et refaire passer le même test, même type, mêmes constantes, même raccord ; audit de la fermeture
   transitive. Livrable : type commun, compilation, audit ; en cas d'échec, premier énoncé non démontré, essais et raison.

## 1. Le test figé

Notations compilées (`Bridge/StepN.lean`) : `K : RHV6Fresh.OffCarrier`, `m = mirrorMember K.zero`, `δ = K.radialShift > 0`,
`p = sharedPrime K = fnPrimeAtRank (K.n + 1)`, `w = mirrorWeight K > 0`, `t(x) = nontrivialZeroResidueTerm x (mirrorIndex K)`,
`S(x) = smoothedRemainder x` (somme lissée sur les premiers, poids `Λ`), `O(x) = othersSum m x` (somme des termes des autres zéros).
Déjà compilé, sans la contrainte : `t(x) = S(x) − O(x)` pour `x > 1` (`imposed_contribution_eq`) et `‖t(p)‖ = w·p^(1/2+δ)`
(`mirror_term_norm_at_sharedPrime`) : c'est la lecture OFF au raccord, exacte, avec sa constante `w` et son exposant.

Quantité testée : la somme des autres termes et la somme sur les premiers, **au point `p`**, contre l'amplitude de la Tour.

```lean
/-- Limite quantitative au raccord, constantes liées à la Tour. -/
def JunctionLimit (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ a b : ℝ, a + b < 1 ∧
    ‖RHV6Fresh.smoothedRemainder (sharedPrime K)‖ ≤ a * (mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift)) ∧
    ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K)‖ ≤
      b * (mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift))

/-- Le test : la limite au raccord produit la contradiction (la Tour est utilisée par sa lecture au raccord). -/
theorem junction_contradiction (K : RHV6Fresh.OffCarrier) (h : JunctionLimit K) : False
```

Le test d'intégration est : `theorem junctionLimit (K : RHV6Fresh.OffCarrier) : JunctionLimit K`, démontré **sous l'hypothèse `K`
active** (les deux bornes obtenues par des estimations des deux sommes, pas par `(no_off_carrier K).elim`, ni par
`riemannHypothesis`, ni par `explicitIndex_on_line`, ni par l'identité `O = S − t` qui rendrait la borne sur `O` circulaire).
Les deux moitiés sont nommées `JunctionLimitS K a` (somme sur les premiers) et `JunctionLimitO K b` (autres termes).

## 2. Ce qui est attendu, écrit avant exécution

* `junction_contradiction` : attendu compilé (inégalité triangulaire sur `t = S − O`).
* Moitié `S` avec la contrainte : `own_ceiling` donne `‖S(p)‖ ≤ C·p^(1/2+δ/2)` avec `C` universel non explicite ; la borne
  `a·w·p^(1/2+δ)` s'en déduit **seulement si** `p > (C/(a·w))^(2/δ)` (seuil de BV7). Pour le premier partagé de la même Tour,
  cette inégalité entre `p`, `C`, `w`, `δ` n'est pas connue (rang fixé, E520). Attendu : inégalité manquante n° 1.
* Moitié `O` avec la contrainte : attendu non obtenu. Le plafond donne une **minoration** de `‖O(p)‖` (StepN N3), pas une
  majoration. Une majoration indépendante demande une estimation de la somme des autres termes sous l'hypothèse OFF.
  Attendu : inégalité manquante n° 2 ; à vérifier : que vaut la majoration terme à terme (le conjugué du miroir a la même
  norme `w·p^(1/2+δ)`, donc une majoration par les normes ne peut pas descendre sous `b = 1`).
* Variante en aval (à énoncer à part, ce n'est pas le test) : une rencontre `M_m`, `m ≥ K.n`, au-delà du seuil.
  Les collisions déjà compilées avec la contrainte (`StepK.OffCarrier_raw_collision_at_meeting`, `StepE`) sont à une
  rencontre non localisée au premier partagé ; relever si la Tour y est active et pourquoi elles ne se ramènent pas à `p`.
* Sans la contrainte : la moitié `S` demande une borne en puissance `< 1` de la somme lissée au point `p` par l'arithmétique
  seule ; le corpus a Tchebychev (exposant 1) et le théorème des nombres premiers porté (`o(p)`). Attendu : non obtenu.
Ces attentes sont des prévisions à vérifier par compilation et par essais consignés, non des conclusions.

## 3. Lots

* **BW1 (référence, avec la contrainte)** : `Bridge/StepBW1.lean` : définitions, `junction_contradiction`, tout ce qui se
  démontre des deux moitiés avec `own_ceiling` et les identités compilées, la Tour active ; énoncés exacts des inégalités
  manquantes ; variante en aval ; audit des appels (`#print axioms`, liste des théorèmes externes atteints, vérification
  qu'aucune preuve des moitiés n'appelle `no_off_carrier*`, `riemannHypothesis` directement, `explicitIndex_on_line`).
* **BW2 (après retrait)** : `Bridge/StepBW2.lean` : mêmes types importés de BW1 ; essais des deux moitiés à partir de la
  dernière lecture de la Tour, des règles de contact, du comptage (Riemann–von Mangoldt porté, `FrequencyCap`,
  `ThreeZeroWindow`), de la valeur arithmétique exacte de `S(p)` ; `assert_avoids` du plafond externe, de RH et de
  l'exclusion du porteur sur tout ce qui est livré.

## 4. Critères

Réussite : `junctionLimit K` compilé deux fois (BW1 avec la contrainte et Tour active ; BW2 sans la contrainte), puis
`junction_contradiction`. Échec établi : premier énoncé de la chaîne non démontré, type exact, essais compilés ou erreurs
exactes, raison mathématique. Un énoncé fermé par l'absence de porteur ne compte pas.
