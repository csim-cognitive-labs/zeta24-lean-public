/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.Core
import RhGapCriterion.ZeroPrimeIntruderExclusion
import RhGapCriterion.PrimeDeterminedZeroCompleteGrammar

/-!
# Adversarial audit of the semantic specification

This module records, in Lean, the modelling mistakes that MUST NOT be used by the final proof.
It is intentionally hostile to the proof attempt: any shortcut that merely renames criticality
must be rejected.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap.ScientificRebuild20260828

/-- Audit A: OFF is not another entity. -/
theorem AUDIT_off_is_only_a_property
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1 / 2) :
    RhGap.IsNontrivialZetaZero (rho : ℂ) ∧ (rho : ℂ).re ≠ 1 / 2 :=
  ⟨rho.property, hoff⟩

/-- Audit B: the old intrinsic `zeroMemberState` is a terminal detector and therefore cannot
be the independent zero->prime grammar used in the closure. -/
theorem AUDIT_zeroMemberState_is_terminal_detector (rho : ℂ) :
    RhGap.zeroMemberState rho = 1 ↔ rho.re = 1 / 2 :=
  RhGap.zeroMemberState_eq_one_iff_critical_line rho

/-- Audit C: the old capture-defect preservation property is not an independent bridge. -/
theorem AUDIT_capturePreservesIntruderDefect_is_terminal_strength
    (T : ℝ) (k : ℕ)
    (hk : (RhGap.orderedPositiveRepresentatives T).length ≤ k)
    (hstrip : ∀ rho ∈ RhGap.positiveRepresentatives T,
      0 < (rho : ℂ).re ∧ (rho : ℂ).re < 1) :
    RhGap.CapturePreservesIntruderDefect T k ↔
      (∀ rho ∈ RhGap.positiveRepresentatives T, (rho : ℂ).re = 1 / 2) :=
  RhGap.capture_defect_preservation_iff_critical_line T k hk hstrip

/-- Audit D: the actual von-Mangoldt reconstructed prime grammar is exactly the immutable
canonical prime grammar.  Any OFF->prime-grammar-mutation model is wrong. -/
theorem AUDIT_prime_grammar_immutable (n k : ℕ) :
    vonMangoldtReconstructedGrammar n k = canonicalPrimeGrammar n k :=
  vonMangoldt_grammar_lock n k

/-- Audit E: the member-sensitive reflection return is itself a detector of criticality on a
nontrivial block.  It may be a conclusion of the von-Mangoldt/grammar composition, never a
premise inserted by hand. -/
theorem AUDIT_memberReflectionReturn_is_terminal_detector
    {M N : ℕ} (hM : 2 ≤ M) (hMN : M < N)
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    MemberReflectionReturn M N rho ↔ (rho : ℂ).re = 1 / 2 :=
  memberReflectionReturn_iff_critical hM hMN rho

/-- Audit F: the raw prime grammar return and the reflected same-zero return are distinct typed
propositions.  Lean must never rewrite one into the other without an independently proved
bridge. -/
theorem AUDIT_return_types_are_explicit
    (M N : ℕ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    PrimeGrammarReturn M N =
        ((∏ n ∈ Finset.Ico M N, (1 - 2 * RhGap.cross n)) = 1)
      ∧ MemberReflectionReturn M N rho =
        (‖memberGrammarReflection M N rho‖ = 1) :=
  ⟨rfl, rfl⟩

/-- Audit G: no rank equality is involved in the true contact-to-prime cocycle. -/
theorem AUDIT_contact_to_prime_keeps_same_zero
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) (k : Int) (n : Nat) :
    RhGap.transformedZeroScaleCocycle (rho : ℂ)
        (RhGap.trueZeroTangentContact rho k) (RhGap.p n : ℝ)
      = RhGap.towerCharacter (RhGap.p n : ℝ) (rho : ℂ)
          / RhGap.towerCharacter (RhGap.trueZeroTangentContact rho k) (rho : ℂ) :=
  trueZero_contact_to_prime_cocycle rho k n

/-- Audit H: source determination preserves the full true-zero source rather than replacing one
member by a synthetic representative. -/
theorem AUDIT_primes_determine_actual_zero_source
    (F : ℂ → ℂ) (hF : RhGap.IsPrimeDeterminedZetaContinuation F) :
    RhGap.primeDeterminedZeroSource F = RhGap.canonicalZetaZeroSource :=
  RhGap.primeDeterminedZeroSource_eq_canonical F hF

end RhGap.ScientificRebuild20260828

#print axioms RhGap.ScientificRebuild20260828.AUDIT_off_is_only_a_property
#print axioms RhGap.ScientificRebuild20260828.AUDIT_zeroMemberState_is_terminal_detector
#print axioms RhGap.ScientificRebuild20260828.AUDIT_capturePreservesIntruderDefect_is_terminal_strength
#print axioms RhGap.ScientificRebuild20260828.AUDIT_prime_grammar_immutable
#print axioms RhGap.ScientificRebuild20260828.AUDIT_memberReflectionReturn_is_terminal_detector
#print axioms RhGap.ScientificRebuild20260828.AUDIT_return_types_are_explicit
#print axioms RhGap.ScientificRebuild20260828.AUDIT_contact_to_prime_keeps_same_zero
#print axioms RhGap.ScientificRebuild20260828.AUDIT_primes_determine_actual_zero_source
