/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.Boundary
import RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosure

/-!
# Scientific rebuild — adversarial audit

This audit has two permanent roles:

* LEGACY P0 COMPATIBILITY: P0 remains exactly present and compilable as the historical interface.
* TERMINAL-STRENGTH QUARANTINE: P0, returnEq, field33, zeroMemberState,
  CapturePreservesIntruderDefect, `FINAL_SEMANTIC_LOCK`, criticality or RH may not be smuggled
  into the active proof as intermediate premises.

The previous text described the derivation of `FINAL_SEMANTIC_LOCK` as the final scientific
target.  That interpretation is now rejected: `FinalSemanticLockStrengthAudit.lean` proves that
this lock is equivalent to RH itself.  The active proof spine is relational and lives in
`RealObjectsSpine.lean`.
-/

open Complex Finset BigOperators

noncomputable section

namespace RhGap.ScientificRebuild20260828

namespace LegacyP0Audit

open RhGap.SemanticTransportClosure20260821

/-- P0 is still literally the historical proposition. -/
theorem p0_definition_exact :
    FirstReturnMemberSensitiveFidelityP0 =
      (∀ (T : ℝ) (X : FullyAlignedSameEventContext T),
        ‖RhGap.trueZeroCarrier X.zero X.finish‖
          = ‖RhGap.trueZeroCarrier X.zero X.start‖) :=
  rfl

#check FirstReturnMemberSensitiveFidelityP0
#check riemannHypothesis_of_P0
#check P0_of_riemannHypothesis
#check P0_iff_riemannHypothesis
#print axioms p0_definition_exact
#print axioms riemannHypothesis_of_P0
#print axioms P0_iff_riemannHypothesis

end LegacyP0Audit

namespace SpecificationAudit

/- Collective prime grammar is generated from the actual prime history. -/
#check canonicalPrimeGrammar
#check vonMangoldtReconstructedGrammar
#check vonMangoldt_grammar_lock
#check vonMangoldt_prime_count_lock
#check vonMangoldt_prime_position_lock
#check vonMangoldt_prime_gap_lock

/- Historical one-member diagnostics remain exact but nonterminal. -/
#check offLine_is_still_true_zero
#check trueZero_beta_from_contact
#check trueZero_gamma_from_contact_pair
#check trueZero_beta_from_contact_pair
#check trueOffLine_contact_ne_mirror
#check memberGrammarReflection
#check memberGrammarReflection_eq_tower
#check memberGrammarReflection_at_primeGrammarReturn
#check memberReflectionReturn_iff_critical
#check trueOffLine_primeReturn_reflectionFracture

/- Explicit rejection of historical shortcuts. -/
#check AUDIT_zeroMemberState_is_terminal_detector
#check AUDIT_capturePreservesIntruderDefect_is_terminal_strength
#check AUDIT_prime_grammar_immutable
#check AUDIT_return_types_are_explicit

/- Historical terminal-strength lock: retained only so its strength can be audited. -/
#check FINAL_SEMANTIC_LOCK
#check FINAL_SEMANTIC_LOCK_exact

#print axioms vonMangoldt_grammar_lock
#print axioms offLine_is_still_true_zero
#print axioms memberGrammarReflection_eq_tower
#print axioms memberReflectionReturn_iff_critical
#print axioms trueOffLine_primeReturn_reflectionFracture
#print axioms AUDIT_zeroMemberState_is_terminal_detector
#print axioms AUDIT_capturePreservesIntruderDefect_is_terminal_strength
#print axioms AUDIT_prime_grammar_immutable
#print axioms FINAL_SEMANTIC_LOCK_exact

end SpecificationAudit

end RhGap.ScientificRebuild20260828
