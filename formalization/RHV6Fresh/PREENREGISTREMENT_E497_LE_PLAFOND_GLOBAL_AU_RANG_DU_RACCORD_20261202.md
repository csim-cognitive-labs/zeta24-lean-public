# Pré-enregistrement E497 : le plafond global s'applique-t-il au rang du raccord sortant ? (2026-12-02)

Écrit avant compilation. Suite d'E496, dépôt privé, `main` `872e719a`.
Paquet `formalization/RHClosure`, Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Dépendance GRH : `lsernau/grh-lean`, révision `72fead102f663d5c7a407964a13dc0cf9d977207` (Levent Alpöge avec
Claude, Apache 2.0).

## Phrase vérifiée

`RESULTATS_E496_20261202.md`, section « Le rang du raccord » :

> Le raccord sortant du porteur OFF est au rang fixé `C.n` (`fnPrimeAtRank (C.n + 1)`). Les plafonds de la chaîne
> valent pour `n` assez grand. Ils ne disent rien à ce rang.

Question de l'auteur : pourquoi un plafond global, qui compile, ne s'appliquerait-il pas localement ?

## Lecture, avant compilation

Deux affirmations distinctes sont mêlées dans la phrase.

1. **La forme de l'énoncé.** `∀ᶠ x in atTop, R(x) ≤ x^θ` ne donne, pris seul, la valeur à aucun point fixé.
   C'est un fait de logique, témoin élémentaire attendu (AF1).
2. **Le contenu.** `R` est une somme finie à chaque échelle, donc bornée sur tout intervalle `[1, x₀]`. Le plafond
   « pour `x` assez grand » entraîne donc un plafond à **toute** échelle `x ≥ 1`, avec une constante :
   `R(x) ≤ C·x^θ`. Il s'applique alors à chaque rencontre `M_n`, pour tout `n`, donc au rang `C.n` du porteur.

Attendu : la conclusion « ils ne disent rien à ce rang » est **fausse**. Le plafond global s'applique au raccord
sortant du porteur, avec une constante indépendante du rang. La phrase d'E496 sera rectifiée si AF3 à AF5
compilent.

## Énoncés visés

`StepAF.lean` (import `Bridge.StepAD`).

| # | Déclaration | Énoncé | Réussite |
|---|---|---|---|
| AF1 | `eventually_le_not_pointwise` | il existe `f : ℕ → ℝ` avec `∀ᶠ n in atTop, f n ≤ 0` et `¬ f 0 ≤ 0` | compilé |
| AF2 | `primeError_le_on_initial_segment` | `d` premier, `M ≠ 0`, `A : ℕ`, `1 ≤ x ≤ A` ⟹ `primeError d M x ≤ 2·A + |Re logDerivMean d M 1|` | compilé |
| AF3 | `ceiling_everywhere_with_constant` | `θ` réel, `(∀ᶠ x in atTop, primeError d M x ≤ x^θ)` ⟹ `∃ C > 0, ∀ x ≥ 1, primeError d M x ≤ C·x^θ` | compilé |
| AF4 | `ceiling_at_every_meeting` | `q`, `ε` (`0 < ε/6`, `ε < 1/100`), `d` de la classe : `∃ C > 0, ∀ n, primeError (classParameters q d hd).d (classParameters q d hd).N₀ (meetingScale n) ≤ C·(meetingScale n)^(8ε + 2⁻¹ − 1)` | compilé |
| AF5 | `ceiling_at_offCarrier_junction` | mêmes données : `∃ C > 0, ∀ K : RHV6Fresh.OffCarrier, primeError … ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ≤ C·((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ)^(8ε + 2⁻¹ − 1)` | compilé |

Contrôles : `#print axioms` sur les cinq ; `assert_avoids` de AF2 à AF5 contre
`New.grh riemannHypothesis eventually_primeError_le_rpow` ; AF5 de plus contre
`RHClosure.no_off_carrier_by_own_assembly RHClosure.riemannHypothesis_by_own_assembly` (la constante ne doit pas
venir de la vacuité du type `OffCarrier`).

Au plus deux essais de compilation. Un énoncé qui bloque au second essai est retiré et consigné non compilé avec
ses erreurs.

## Règles de lecture, écrites d'avance

* AF4 et AF5 dépendent de la preuve externe (reste exact, (⋆), fenêtre) par `ceiling_by_own_assembly`. Ce ne sont
  pas des résultats indépendants.
* AF2 et AF3 ne dépendent que de la somme finie externe (`primeError_eq_sum`, `lambdaClass_nonneg_and_abs_le`).
* Si AF3 à AF5 compilent : le rang fixé du raccord n'est pas un obstacle. Ce qui manque à une fermeture
  indépendante reste le plafond en puissance sans (⋆), et rien d'autre de ce côté.
* AF5 donne une inégalité sur la valeur au raccord du porteur. Il ne dit pas que cette inégalité contredit le
  porteur au raccord : dans E496 (AD4), l'exclusion du porteur passe par le critère de Landau, qui lit le plafond
  à toutes les échelles.
* L'hypothèse de Riemann n'est pas démontrée par ce travail.
