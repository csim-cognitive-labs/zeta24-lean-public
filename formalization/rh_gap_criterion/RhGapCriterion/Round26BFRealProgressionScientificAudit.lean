/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs
-/
import RhGapCriterion.PrimeDeterminedZeroCompleteGrammar
import RhGapCriterion.ZeroPrimeIntruderExclusion
import RhGapCriterion.Round26B4GrammaticalInsensitivityClosure
import RhGapCriterion.Round26AVReflectedDifferenceClosedForm

/-!
# Tour 10BF — scientific audit of the real-progression lock

This module does not claim RH.  It isolates what is already proved, rejects two
circular formulations of the lock, and introduces one exact multi-column carrier
for the remaining scientific search.

The central correction is that the prime-determined zero source ALREADY determines
the real ordered constellation and its genuine height gaps.  Therefore the missing
statement is not fidelity.  What is missing is an independent prime-side law that
constrains a source-sensitive observable strongly enough to exclude a same-height
reflected pair.

No theorem below is allowed to assume `CapturePreservesIntruderDefect`,
`ReflectedChangeFamilyCompatibility`, `ZeroGapRigidity`, or any equivalent critical-
line statement.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap

/-! ## BF-A — the proposed fidelity lock is already closed -/

/-- Prime history determines the genuine internal height gaps of the ordered zero
constellation exactly.  This is not `zerosPrimeGap`: it is the `List ℝ` field of
`ZeroConstellationGrammarBlock`. -/
theorem bf_prime_determined_real_zero_gaps_exact
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F)
    (T : ℝ) (n k : ℕ) :
    (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k).gaps
      = (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k).gaps :=
  prime_determined_zero_gaps_eq_canonical F hF T n k

/-- Stronger form: every proposition on the complete intrinsic zero grammar is
transported exactly once the continuation is prime-determined.  This is a fidelity
statement only; it gives no new restriction on the canonical source. -/
theorem bf_prime_determined_intrinsic_property_iff
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F)
    (T : ℝ) (n k : ℕ) (P : ZeroConstellationGrammarBlock → Prop) :
    P (zeroConstellationGrammarBlockOf (primeDeterminedZeroSource F) T n k)
      ↔ P (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k) := by
  rw [prime_determined_zero_complete_grammar_eq_canonical F hF T n k]

/-! ## BF-B — two tempting closures are target-strength and therefore forbidden -/

/-- Directly demanding that a real zero-gap defect be preserved as a prime-gap
defect is already exactly the critical-line statement on the bounded constellation.
This theorem is only an anti-circularity wrapper around the already compiled audit. -/
theorem bf_direct_gap_defect_capture_is_target_strength
    (T : ℝ) (k : ℕ)
    (hk : (orderedPositiveRepresentatives T).length ≤ k)
    (hstrip : ∀ ρ ∈ positiveRepresentatives T,
      0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1) :
    CapturePreservesIntruderDefect T k
      ↔ (∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2) :=
  capture_defect_preservation_iff_critical_line T k hk hstrip

/-- The reconstructed `(position,gap)` grammar cannot acquire an independently
forbidden defect from an off-line member.  For every derived object and every defect
forbidden on the prime history, that implication is exactly the global critical-line
statement.  This blocks reintroducing the old `M^Z = M` contradiction route. -/
theorem bf_reconstructed_grammar_defect_is_target_strength
    {α : Type} (G : (ℕ → ℕ) → (ℕ → ℕ) → α) (D : α → Prop)
    (hprime : ¬ D (G p gnat)) :
    (∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
        (ρ : ℂ).re ≠ 1 / 2 → D (G zerosPrimePosition zerosPrimeGap))
      ↔ (∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, (ρ : ℂ).re = 1 / 2) :=
  offline_grammatical_defect_is_exactly_rh G D hprime

/-! ## BF-C — exact source-sensitive carrier used by the new experiment -/

/-- Prime-grammar covariation of the reflected row difference.  It uses the genuine
prime order and the canonical signed change weight, but retains the exact complex
row difference instead of projecting to a row-blind label.

The numerical BF experiment evaluates exactly this finite sum. -/
noncomputable def reflectedGrammarCovariation
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) : ℂ :=
  ∑ k ∈ Finset.range K,
    (grammarWeight n k : ℂ) *
      (reflectedResidueDifference ρ (p (n + k + 1) : ℝ)
        - reflectedResidueDifference ρ (p (n + k) : ℝ))

/-- The new carrier is not a new analytic object: it is exactly the difference of
the two already compiled grammar-weighted rows. -/
theorem bf_reflectedGrammarCovariation_eq_row_difference
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (n K : ℕ) :
    reflectedGrammarCovariation ρ n K
      = grammarVoiceRow ρ n K - grammarVoiceRow (reflectConjZero ρ) n K := by
  unfold reflectedGrammarCovariation grammarVoiceRow grammarVoiceStep
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  unfold zeroPrimeStepContribution reflectedResidueDifference
  ring

/-- An off-line reflected pair produces a nonzero one-step covariation on a genuine
prime change-family column.  This consumes the unconditional 10AV theorem; no new
compatibility hypothesis is introduced. -/
theorem bf_offline_gives_nonzero_one_step_covariation
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ})
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ n : ℕ, 2 ≤ n ∧ reflectedGrammarCovariation ρ n 1 ≠ 0 := by
  obtain ⟨n, hn, _hw, hstep⟩ := strong_change_family_defect_proved hoff
  refine ⟨n, hn, ?_⟩
  rw [bf_reflectedGrammarCovariation_eq_row_difference]
  -- `grammarVoiceRow _ n 1` is the single-term sum `grammarVoiceStep _ n 0`.
  have hrow : ∀ σ : {ρ : ℂ // IsNontrivialZetaZero ρ},
      grammarVoiceRow σ n 1 = grammarVoiceStep σ n 0 := by
    intro σ; unfold grammarVoiceRow; simp
  rw [hrow, hrow]
  exact sub_ne_zero.mpr hstep

/-! ## BF-D — anti-circularity guard for the new carrier -/

/-- Vanishing the source-sensitive one-step carrier at every genuine prime index.
This is deliberately named as a diagnostic and MUST NOT be used as a premise. -/
def OneStepReflectedGrammarCompatibility : Prop :=
  ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, ∀ n : ℕ, 2 ≤ n →
    reflectedGrammarCovariation ρ n 1 = 0

/-- The naive universal-vanishing law for the new carrier is already target-strength.
Therefore the next search must prove a genuinely weaker prime-side bound, sign,
positivity, non-compensation, or asymptotic law — not exact vanishing. -/
theorem bf_oneStepReflectedGrammarCompatibility_iff_global_critical_line :
    OneStepReflectedGrammarCompatibility
      ↔ (∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, (ρ : ℂ).re = 1 / 2) := by
  constructor
  · intro h ρ
    by_contra hoff
    obtain ⟨n, hn, hne⟩ := bf_offline_gives_nonzero_one_step_covariation ρ hoff
    exact hne (h ρ n hn)
  · intro hline ρ n hn
    have href : reflectConjZero ρ = ρ :=
      (reflectConjZero_eq_self_iff).2 (hline ρ)
    rw [bf_reflectedGrammarCovariation_eq_row_difference, href, sub_self]

/-! ## BF-E — exact next scientific obligation

The experiments are NOT premises.  They only falsify candidate bounds.  After the
four theorems above, an admissible terminal candidate must satisfy all of:

* it is produced independently from the prime history (not by rewriting
  `primeDeterminedZeroSource_eq_canonical`);
* it constrains a source-sensitive carrier, not only `(p, gnat)` labels;
* it is strictly weaker than universal zero-gap positivity / exact compatibility;
* it survives the genericity and compensation audits;
* it is violated by the closed-form off-line reflected pair for a proved reason.
-/

end RhGap

#print axioms RhGap.bf_prime_determined_real_zero_gaps_exact
#print axioms RhGap.bf_prime_determined_intrinsic_property_iff
#print axioms RhGap.bf_direct_gap_defect_capture_is_target_strength
#print axioms RhGap.bf_reconstructed_grammar_defect_is_target_strength
#print axioms RhGap.bf_reflectedGrammarCovariation_eq_row_difference
#print axioms RhGap.bf_offline_gives_nonzero_one_step_covariation
#print axioms RhGap.bf_oneStepReflectedGrammarCompatibility_iff_global_critical_line
