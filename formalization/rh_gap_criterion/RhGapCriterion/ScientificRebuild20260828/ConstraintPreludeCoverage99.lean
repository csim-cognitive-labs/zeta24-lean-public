/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260828.ConstraintRegistry99

/-!
# C01-C99 evidence coverage — direct same-event route

No evidence class refers to a determinacy constructor or historical OFF context. The only
non-final code status is source/projection replay of already identified relations.
-/

namespace RhGap.ScientificRebuild20260828

inductive ConstraintEvidence where
  | theoremBacked
  | sourceWrittenReplayPending
  | sameEventCompositionAlignment
  | experimentalOrTableBacked
  | proofIntegrityRule
  deriving DecidableEq, Repr

def constraintEvidence : ConstraintId → ConstraintEvidence
  | .C01 | .C02 | .C03 | .C04 | .C05 | .C06 | .C07 | .C08 | .C09
  | .C10 | .C11 | .C12 | .C13 | .C14 | .C15
  | .C18 | .C19 | .C20 | .C23 | .C24 | .C25 | .C26 | .C27 | .C28
  | .C29 | .C30 | .C31 | .C32 | .C33 | .C34 | .C35 | .C38 | .C39
  | .C41 | .C42 | .C43 | .C44 | .C45 | .C46 | .C47 | .C48 | .C49
  | .C50 | .C53 | .C54 | .C55 | .C69 | .C71 | .C75
      => .theoremBacked
  | .C16 | .C17 | .C21 | .C22 | .C36 | .C37 | .C40 | .C51 | .C52
  | .C56 | .C61 | .C62 | .C65 | .C66 | .C67 | .C68 | .C72 | .C73
      => .sourceWrittenReplayPending
  | .C57 | .C58 | .C59 | .C60 | .C63 | .C64 | .C70 | .C74 | .C76
  | .C91 | .C98
      => .sameEventCompositionAlignment
  | .C77 | .C78 | .C79 | .C80 | .C81 | .C82 | .C83 | .C84 | .C85
  | .C86 | .C87
      => .experimentalOrTableBacked
  | .C88 | .C89 | .C90 | .C92 | .C93 | .C94 | .C95 | .C96 | .C97
  | .C99
      => .proofIntegrityRule

theorem constraintEvidenceCoverage_length :
    (allConstraints.map constraintEvidence).length = 99 := by
  native_decide

theorem C16_is_zeroRegime :
    constraintPhase .C16 = .zeroRegime
      ∧ constraintEvidence .C16 = .sourceWrittenReplayPending := by
  decide

theorem C48_is_pivotTour :
    constraintPhase .C48 = .pivotTour
      ∧ constraintEvidence .C48 = .theoremBacked := by
  decide

theorem C57_no_selector_task :
    constraintPhase .C57 = .sameEventLocalization
      ∧ constraintEvidence .C57 = .sameEventCompositionAlignment := by
  decide

theorem C72_is_betaUniqueness :
    constraintPhase .C72 = .betaUniqueness
      ∧ constraintEvidence .C72 = .sourceWrittenReplayPending := by
  decide

theorem C98_is_composition_alignment :
    constraintPhase .C98 = .proofIntegrity
      ∧ constraintEvidence .C98 = .sameEventCompositionAlignment := by
  decide

#check trivialZero_complete_foundation
#check nontrivialZero_complete_foundation
#check zeroFamilies_beta_domains
#check zeroFamilies_height_domains
#check zeroRegimeTransition_joint_constraints
#check trueZero_contactWidth_from_height
#check trueZero_beta_from_height_and_leftContact
#check trueZero_height_beta_contact_coupling
#check beta_eq_of_same_height_and_same_leftContact
#check beta_eq_half_of_reflection_sameEvent_leftContact
#check vonMangoldt_weighted_count_lock
#check vonMangoldt_prime_count_lock
#check vonMangoldt_prime_position_lock
#check vonMangoldt_prime_gap_lock
#check primeCountLocal_exact
#check deltaPsiLocal_exact
#check tourPivotPrime_unique
#check tourPivot_vonMangoldt_position_lock
#check tourPivot_vonMangoldt_gap_lock
#check tourPivot_twoIncidences_sameMemberFactor
#check trueContact_to_tourPivot_cocycle
#check trueZero_pivot_vonMangoldt_contact_beta_spine
#check mirrorPair_sameEvent_pivot_vonMangoldt_contact_spine

end RhGap.ScientificRebuild20260828
