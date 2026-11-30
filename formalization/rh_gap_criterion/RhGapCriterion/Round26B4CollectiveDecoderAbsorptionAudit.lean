/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26B4ConstellationReflectionInvolution
import RhGapCriterion.ZetaSmoothedZeroFormulaP5
import RhGapCriterion.ZetaSmoothedUnsmoothingP5
import RhGapCriterion.ZeroPrimeTerminalReconstruction

/-!
# Audit de l'absorption d'un défaut réfléchi-conjugué par le décodeur collectif canonique

Le décodeur collectif canonique est la chaîne

```
smoothedZeroPrimitive -> psiRecoveredFromZeros -> PiMangoldtFromZeros
  -> zerosPrimeCountReal -> zerosPrimeCount -> zerosPrimePosition -> zerosPrimeGap
```

dont l'entrée, le canal des zéros non triviaux, est une `tsum` sur TOUS les zéros non
triviaux de `riemannZeta`. Ce module établit, formellement, le point exact où ce décodeur
ABSORBE un défaut réfléchi-conjugué :

* l'absorption a lieu à la formation même de la somme totale sur tous les zéros — cette
  somme totale est invariante par l'involution `reflectConjZero` (théorèmes 2 à 4 ci-dessous),
  et il s'agit d'une ÉGALITÉ exacte, jamais d'une approximation ;
* ce qui est perdu à cet endroit précis est une information de niveau membre : l'identité du
  membre `ρ` remplacé par son réfléchi-conjugué, l'attribution de sa multiplicité analytique
  `zetaZeroMultiplicity ρ` à l'un ou l'autre représentant de la paire, et son ordre dans
  l'énumération ;
* en aval de `psiRecoveredFromZeros`, le décodeur ne contient plus RIEN sur les zéros : sa
  valeur est déjà exactement l'objet historique du côté premier `Chebyshev.psi x` (théorème 5,
  qui est un simple ré-export documenté, sans contenu nouveau), donc il ne peut plus jamais
  entrer en conflit avec l'histoire canonique des nombres premiers, puisqu'il ne parle plus
  d'eux — il EST déjà cette histoire.

Ce module ne prouve AUCUNE borne et ne décide RIEN sur la droite critique. Il ne prouve ni
l'hypothèse de Riemann, ni B4, ni la sous-exponentialité, ni une quelconque prémisse de
non-compensation. Il n'ajoute aucun axiome.

## Ce qui est repris sans nouvelle preuve

* `reflectConjZero`, `reflectConjZero_involutive`, `reflectConjZero_injective` —
  `Round26B4ConstellationReflectionInvolution.lean`.
* `nontrivialZeroResidueTerm`, `smoothedZeroFormula`, `smoothedZeroBackground`,
  `smoothedZeroFormula_sub_background` — `ZetaSmoothedZeroFormulaP5.lean` et
  `ZetaNontrivialZeroResidueSeriesP4_5.lean` (importé transitivement).
* `psiRecoveredFromZeros`, `psiRecoveredFromZeros_eq_psi` — `ZetaSmoothedUnsmoothingP5.lean`.
* `zerosPrimeGap`, `zeros_prime_gaps_eq_prime_gaps` — `ZeroPrimeTerminalReconstruction.lean`.
-/

open Complex

noncomputable section

namespace RhGap

/-! ## Partie A — l'involution comme équivalence -/

/-- **L'involution de réflexion-conjugaison, vue comme équivalence** sur le sous-type des
zéros non triviaux. Construite directement à partir de l'involutivité déjà établie, sans
nouvelle preuve algébrique. -/
noncomputable def reflectConjZeroEquiv :
    {ρ : ℂ // IsNontrivialZetaZero ρ} ≃ {ρ : ℂ // IsNontrivialZetaZero ρ} :=
  Function.Involutive.toPerm reflectConjZero reflectConjZero_involutive

/-- L'application sous-jacente de l'équivalence est exactement `reflectConjZero`. -/
@[simp] theorem reflectConjZeroEquiv_apply (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    reflectConjZeroEquiv ρ = reflectConjZero ρ := rfl

/-! ## Partie B — invariance d'une somme totale arbitraire sur tous les zéros

C'est le point mathématique central de ce module : toute somme totale sur l'ensemble ENTIER
des zéros non triviaux est invariante par précomposition avec l'involution de
réflexion-conjugaison, sans aucune hypothèse de convergence sur `f` (l'énoncé `tsum` est
valable, de façon dégénérée, même si la somme n'est pas sommable). -/

/-- **Invariance d'une somme totale arbitraire.** Pour tout monoïde additif commutatif séparé
`M` et toute fonction `f` définie sur les zéros non triviaux, remplacer chaque zéro par son
réfléchi-conjugué avant sommation ne change pas la somme totale. C'est ici, exactement, que le
décodeur absorbe le défaut réfléchi-conjugué : au niveau de la formation de `∑'`, l'égalité est
exacte, pas approchée. -/
theorem tsum_reflectConjZero {M : Type*} [AddCommMonoid M] [TopologicalSpace M] [T2Space M]
    (f : {ρ : ℂ // IsNontrivialZetaZero ρ} → M) :
    (∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, f (reflectConjZero ρ))
      = ∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, f ρ := by
  simpa using reflectConjZeroEquiv.tsum_eq f

/-! ## Partie C — le canal d'entrée du décodeur est invariant par réflexion -/

/-- **Le canal des zéros non triviaux est invariant par l'involution de
réflexion-conjugaison.** Cas particulier de `tsum_reflectConjZero` appliqué au terme résiduel
canonique `nontrivialZeroResidueTerm x`. Ce qui disparaît ici est une information de niveau
membre — l'identité de `ρ` et l'attribution de sa multiplicité — jamais la valeur de la somme
totale, qui reste rigoureusement égale. -/
theorem zero_channel_reflection_invariant (x : ℝ) :
    (∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
        nontrivialZeroResidueTerm x (reflectConjZero ρ))
      = ∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, nontrivialZeroResidueTerm x ρ :=
  tsum_reflectConjZero (fun ρ => nontrivialZeroResidueTerm x ρ)

/-- **La même invariance, exprimée sur la formule sous forme lissée des zéros.** Le membre de
droite est exactement `smoothedZeroFormula x - smoothedZeroBackground x`, réutilisant
`smoothedZeroFormula_sub_background` sans nouvelle preuve arithmétique : seule l'invariance
par réflexion de la partie C précédente est ajoutée. -/
theorem smoothedZeroFormula_sub_background_reflection_invariant {x : ℝ} (hx : 1 < x) :
    (∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
        nontrivialZeroResidueTerm x (reflectConjZero ρ))
      = smoothedZeroFormula x - smoothedZeroBackground x := by
  rw [zero_channel_reflection_invariant, smoothedZeroFormula_sub_background hx]

/-! ## Partie D — en aval de la somme, le décodeur ne contient plus les zéros -/

/-- **Le point d'absorption pour le décodeur lui-même : la sortie est déjà un objet du côté
premier.** Ceci est un simple ré-export, sous ce nom, de `psiRecoveredFromZeros_eq_psi` :
AUCUN contenu nouveau n'est prouvé par cette ligne. Sa présence dans ce module documente que,
en aval de la formation de la somme totale (Partie B/C), le décodeur ne parle plus des zéros
individuels : sa valeur coïncide exactement avec `Chebyshev.psi x`, l'objet canonique du côté
premier, donc aucun conflit avec l'histoire des nombres premiers n'est possible en aval de ce
point. -/
theorem decoder_output_is_prime_side {x : ℝ} (hx : 2 ≤ x) :
    psiRecoveredFromZeros x = (Chebyshev.psi x : ℂ) :=
  psiRecoveredFromZeros_eq_psi hx

/-- **Corollaire d'audit : les écarts premiers produits par le décodeur sont exactement les
écarts premiers canoniques.** Ré-export, sous ce nom, de `zeros_prime_gaps_eq_prime_gaps`,
énoncé ponctuellement puisque le théorème repris l'est. Aucun contenu nouveau. -/
theorem decoder_prime_gaps_are_canonical (n : ℕ) : zerosPrimeGap n = gnat n :=
  zeros_prime_gaps_eq_prime_gaps n

/-! ## Vérifications d'axiomes -/

#print axioms reflectConjZeroEquiv_apply
#print axioms tsum_reflectConjZero
#print axioms zero_channel_reflection_invariant
#print axioms smoothedZeroFormula_sub_background_reflection_invariant
#print axioms decoder_output_is_prime_side
#print axioms decoder_prime_gaps_are_canonical

end RhGap
