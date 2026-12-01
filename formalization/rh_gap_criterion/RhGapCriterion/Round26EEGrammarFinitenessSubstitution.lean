/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.Round26EBTrueZeroLoopPowerBounded
import RhGapCriterion.Round26EDTrueZeroFullRigidityIntegration
import RhGapCriterion.Round26ANGrammarRigidityRestoration

/-!
# Tour 10DK / Round 26-EE — substitution : finitude grammaticale à la place de
`LoopPowerBoundedAt`

Aucun nouvel objet, aucune nouvelle borne analytique, aucun budget, aucun nouveau carrier.
Ce module fait UNE SEULE chose : tenter de remplacer l'hypothèse artificielle
`LoopPowerBoundedAt` de `Round26EB` par la finitude de la grammaire complète déjà compilée
(`meta_pattern_grammar_finite`, `completeGrammarBlockOf`), en utilisant la soudure
`Round26ED.trueZeroCarrier_eq`.

## Ce qui compile (§1–§3)

* §1 — la grammaire complète est finie et son orbite d'états est `{1,5}` : c'est
  `meta_pattern_grammar_finite`, transporté sur `blockState (completeGrammarBlockOf …)`
  par `Round26AN.prime_blockState_eq` ;
* §1 — la finitude force un RETOUR grammatical : `exists_grammatical_return` donne un bloc
  `A < B` avec `sigma A = sigma B` (pigeonhole sur deux états) ;
* §2 — sur un bloc de retour, l'holonomie grammaticale est EXACTEMENT triviale :
  `∏ (1 - 2·cross) = 1` (`Round26DF.prod_one_sub_two_cross` + `sigma_mul_self`) ;
* §3 — le transport du VRAI zéro sur ce bloc de retour est le caractère de tour NU :
  `trueZeroCarrier ρ B / trueZeroCarrier ρ A = towerCharacter (p B / p A) ρ`, via
  `Round26ED.trueZeroCarrier_eq`.

## Ce qui NE compile PAS, et pourquoi (§4)

La substitution échoue à la dernière soudure, et l'échec est ici DÉMONTRÉ, pas constaté :
`grammatical_return_does_not_decide_loop` exhibe, SUR LE MÊME bloc de retour grammatical,
un point qui satisfait `LoopPowerBoundedAt` et un point qui ne le satisfait pas. La donnée
« retour dans le même état grammatical » ne détermine donc pas la propriété demandée.

La raison est déjà compilée : l'holonomie grammaticale a le module `1`
(`Round26DF.abs_prod_one_sub_two_cross`), donc elle disparaît du module du transport
(`Round26ED.norm_trueZeroQReturn`) ; et `Round26DN.radiallyBlindObservable_cannot_separate_radial`
quantifie sur TOUTE la classe des observables radialement aveugles.

L'orbite finie est celle des ÉTATS grammaticaux (`p n % 6 ∈ {1,5}`, `sigma n ∈ {±1}`),
pas celle du transport `twistedTowerCharacter n ρ`, dont le module `(p n)^(-(β-1/2))` est
strictement monotone en `n` dès que `β ≠ 1/2` : le retour grammatical n'est PAS un retour
du transport.

```text
ARTIFICIAL_LOOP_OBJECT_REMOVED = false
RIEMANN_HYPOTHESIS_PROVED      = false
```
-/

open Complex Finset

noncomputable section

namespace RhGap

/-! ## §1 — L'objet grammatical fini existant, et le retour qu'il force -/

/-- **La finitude déjà compilée, lue sur `completeGrammarBlockOf`.**

`Round26AN.prime_blockState_eq` identifie l'état du bloc grammatical canonique à `p (n+i) % 6`,
et `Basic.meta_pattern_grammar_finite` borne cet état dans l'ensemble à DEUX éléments
`{1,5}`. Aucun nouvel objet grammatical n'est défini ici. -/
theorem completeGrammarBlock_state_finite {n : ℕ} (hn : 2 ≤ n) (k i : ℕ) (hik : i < k) :
    blockState (completeGrammarBlockOf piCount p gnat n k) i = 1
      ∨ blockState (completeGrammarBlockOf piCount p gnat n k) i = 5 := by
  rw [prime_blockState_eq n k i (le_of_lt hik)]
  exact ((meta_pattern_grammar_finite n hn k i hik).1).1

/-- **La finitude force un retour grammatical.**

Deux états seulement : parmi trois indices consécutifs, deux portent le même signe de
potentiel. C'est le contenu « orbite finie ⇒ retour » du programme, sous sa forme la plus
faible et entièrement compilée. -/
theorem exists_grammatical_return {M : ℕ} (hM : 2 ≤ M) :
    ∃ A B : ℕ, 2 ≤ A ∧ A < B ∧ sigma A = sigma B := by
  rcases sigma_eq_one_or_neg_one M with h | h <;>
    rcases sigma_eq_one_or_neg_one (M + 1) with ha | ha <;>
      rcases sigma_eq_one_or_neg_one (M + 2) with hb | hb
  · exact ⟨M, M + 1, hM, by omega, by rw [h, ha]⟩
  · exact ⟨M, M + 1, hM, by omega, by rw [h, ha]⟩
  · exact ⟨M, M + 2, hM, by omega, by rw [h, hb]⟩
  · exact ⟨M + 1, M + 2, by omega, by omega, by rw [ha, hb]⟩
  · exact ⟨M + 1, M + 2, by omega, by omega, by rw [ha, hb]⟩
  · exact ⟨M, M + 2, hM, by omega, by rw [h, hb]⟩
  · exact ⟨M, M + 1, hM, by omega, by rw [h, ha]⟩
  · exact ⟨M, M + 1, hM, by omega, by rw [h, ha]⟩

/-! ## §2 — Sur un bloc de retour, l'holonomie grammaticale est exactement triviale -/

/-- **Retour grammatical ⇒ holonomie `= 1`.** Ce n'est pas seulement `|∏| = 1` : sur un bloc
de retour le produit télescopé vaut exactement `1`. -/
theorem prod_one_sub_two_cross_of_return {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B)
    (hret : sigma A = sigma B) :
    (∏ n ∈ Finset.Ico A B, (1 - 2 * cross n)) = 1 := by
  rw [prod_one_sub_two_cross hA hAB, ← hret]
  exact sigma_mul_self A

/-! ## §3 — Le transport du VRAI zéro sur le bloc de retour -/

/-- **La soudure de 10DJ, instanciée sur le bloc de retour grammatical.**

Sur un bloc où la grammaire revient dans le même état, le transport de retour du VRAI zéro
— construit en 10DJ depuis la ligne de Perron, non postulé — est exactement le caractère de
tour NU. Toute la grammaire a disparu. -/
theorem trueZeroCarrier_return_eq_towerCharacter {A B : ℕ}
    (hret : sigma A = sigma B) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    trueZeroCarrier ρ B / trueZeroCarrier ρ A
      = towerCharacter ((p B : ℝ) / (p A : ℝ)) (ρ : ℂ) := by
  rw [trueZeroCarrier_eq, trueZeroCarrier_eq, twistedTower_ratio, ← hret,
    show ((sigma A * sigma A : ℝ) : ℂ) = 1 by
      rw [sigma_mul_self]; norm_num, one_mul]

/-- Le module du transport sur le bloc de retour ne lit QUE le défaut horizontal : le retour
grammatical n'y laisse aucune trace. -/
theorem norm_trueZeroCarrier_return {A B : ℕ}
    (hret : sigma A = sigma B) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    ‖trueZeroCarrier ρ B / trueZeroCarrier ρ A‖
      = ((p B : ℝ) / (p A : ℝ)) ^ (-((ρ : ℂ).re - 1 / 2)) := by
  rw [trueZeroCarrier_return_eq_towerCharacter hret,
    norm_towerCharacter (div_pos (p_pos_real B) (p_pos_real A))]

/-! ## §4 — LA SOUDURE QUI ÉCHOUE, démontrée impossible depuis le retour seul -/

/-- **La substitution est IMPOSSIBLE depuis la finitude grammaticale seule.**

Sur UN MÊME bloc de retour grammatical `A < B` (`sigma A = sigma B`, holonomie exactement
`1` par `prod_one_sub_two_cross_of_return`), il existe un point du plan qui satisfait
`LoopPowerBoundedAt` et un point qui ne le satisfait pas.

La donnée « la grammaire complète est finie et revient dans le même état » ne décide donc
pas `LoopPowerBoundedAt`. Ce n'est pas un échec de recherche : c'est un théorème compilé
qui exhibe les deux témoins sur les mêmes `A, B`. -/
theorem grammatical_return_does_not_decide_loop {A B : ℕ} (hAB : A < B) :
    (∃ z : ℂ, LoopPowerBoundedAt A B z) ∧ (∃ z : ℂ, ¬ LoopPowerBoundedAt A B z) := by
  refine ⟨⟨((1 : ℝ) : ℂ), ?_⟩, ⟨((0 : ℝ) : ℂ), ?_⟩⟩
  · refine (loopPowerBoundedAt_iff_half_le_re hAB).mpr ?_
    simp
    norm_num
  · refine fun h => ?_
    have := (loopPowerBoundedAt_iff_half_le_re hAB).mp h
    simp at this
    norm_num at this

/-- **La cause exacte, déjà compilée.** Le facteur grammatical du bloc a le module `1`
(`Round26DF.abs_prod_one_sub_two_cross`) ; sur un bloc de retour il vaut même exactement
`1`. Il ne peut donc apparaître dans aucune majoration du module du transport. -/
theorem return_holonomy_is_radially_invisible {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B)
    (hret : sigma A = sigma B) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    (∏ n ∈ Finset.Ico A B, (1 - 2 * cross n)) = 1
      ∧ ‖trueZeroCarrier ρ B / trueZeroCarrier ρ A‖
          = ((p B : ℝ) / (p A : ℝ)) ^ (-((ρ : ℂ).re - 1 / 2)) :=
  ⟨prod_one_sub_two_cross_of_return hA hAB hret, norm_trueZeroCarrier_return hret ρ⟩

/-- **L'orbite finie n'est pas celle du transport.**

Le retour grammatical est un retour de `sigma` ; il n'est JAMAIS un retour du transport dès
que `ρ` est hors de la ligne critique : les modules aux deux bords du bloc de retour sont
alors strictement différents. C'est précisément le point où l'argument « orbite finie ⇒ pas
de dilatation radiale » se brise. -/
theorem grammatical_return_is_not_transport_return {A B : ℕ} (hAB : A < B)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hret : sigma A = sigma B)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ‖trueZeroCarrier ρ B‖ ≠ ‖trueZeroCarrier ρ A‖ := by
  intro h
  have hA : (0 : ℝ) < ‖trueZeroCarrier ρ A‖ := by
    rw [trueZeroCarrier_eq]
    exact norm_pos_iff.mpr (twistedTowerCharacter_ne_zero A _)
  have hone : ‖trueZeroCarrier ρ B / trueZeroCarrier ρ A‖ = 1 := by
    rw [norm_div, h, div_self (ne_of_gt hA)]
  rw [norm_trueZeroCarrier_return hret] at hone
  exact hoff ((norm_towerCharacter_eq_one_iff (one_lt_p_div_p hAB) (ρ : ℂ)).mp
    (by rw [norm_towerCharacter (div_pos (p_pos_real B) (p_pos_real A))]; exact hone))

end RhGap

end

section Certification

#check @RhGap.completeGrammarBlock_state_finite
#check @RhGap.exists_grammatical_return
#check @RhGap.prod_one_sub_two_cross_of_return
#check @RhGap.trueZeroCarrier_return_eq_towerCharacter
#check @RhGap.norm_trueZeroCarrier_return
#check @RhGap.grammatical_return_does_not_decide_loop
#check @RhGap.return_holonomy_is_radially_invisible
#check @RhGap.grammatical_return_is_not_transport_return

#print axioms RhGap.completeGrammarBlock_state_finite
#print axioms RhGap.exists_grammatical_return
#print axioms RhGap.prod_one_sub_two_cross_of_return
#print axioms RhGap.trueZeroCarrier_return_eq_towerCharacter
#print axioms RhGap.norm_trueZeroCarrier_return
#print axioms RhGap.grammatical_return_does_not_decide_loop
#print axioms RhGap.grammatical_return_is_not_transport_return

end Certification
