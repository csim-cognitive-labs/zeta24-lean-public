/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV4Lean

#print axioms RHV4Lean.thm_mirror_sameStage_displacement_exact
#print axioms RHV4Lean.thm_off_mirrorPhaseDisplacement_ne_zero
#print axioms RHV4Lean.thm_off_mirrorPhaseDisplacement_abs_pos
#print axioms RHV4Lean.thm_mirrorPhaseDisplacement_abs_lt_halfStep
#print axioms RHV4Lean.thm_off_mirrorPhaseDisplacement_lt_fullStep
#print axioms RHV4Lean.mirrorHeightGapZero
#print axioms RHV4Lean.thm_mirror_full_internal_step_and_small_separation
#print axioms RHV4Lean.thm_mirror_internal_step_not_bounded_by_separation
#print axioms RHV4Lean.thm_mirrorBudgetClosure_iff_riemannHypothesis
#print axioms RHV4Lean.riemannHypothesis_of_rhv4_allUpperCentral

#print axioms RHV4Lean.thm_authenticPair_mustSatisfyNext
#print axioms RHV4Lean.thm_sameHeight_interMemberSeparation_lt_halfStep
#print axioms RHV4Lean.thm_preOff_progression_necessary
#print axioms RHV4Lean.thm_noOff
#print axioms RHV4Lean.riemannHypothesis_rhv4
#check RHV4Lean.PENDING_ExperimentalInterMemberPiOverT
#print axioms RHV4Lean.thm_trueTower_tangent_contact
#print axioms RHV4Lean.thm_trueTower_logQuantum_to_angularQuantum

open Lean in
run_cmd do
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  let pending := `RHV4Lean.PENDING_ExperimentalInterMemberPiOverT
  let axioms ← collectAxioms `RHV4Lean.riemannHypothesis_rhv4
  let scientific := axioms.filter fun n => !standard.contains n
  unless scientific.size == 1 && scientific.contains pending do
    throwError "Unexpected scientific dependencies: {scientific}"
  for n in #[`RHV4Lean.thm_authenticPair_mustSatisfyNext,
      `RHV4Lean.thm_mirror_sameStage_displacement_exact,
      `RHV4Lean.thm_mirrorPhaseDisplacement_abs_lt_halfStep,
      `RHV4Lean.thm_sameHeight_interMemberSeparation_lt_halfStep,
      `RHV4Lean.thm_trueTower_tangent_contact,
      `RHV4Lean.thm_trueTower_logQuantum_to_angularQuantum] do
    let deps ← collectAxioms n
    unless deps.all standard.contains do
      throwError "Nonstandard dependency in independent parent {n}: {deps}"
  logInfo "SCIENTIFIC_PREMISE_COUNT=1"
  logInfo "RH_THEOREM=RHV4Lean.riemannHypothesis_rhv4"
  logInfo "RH_COMPILES_WITH_SINGLE_PREMISE=true; LEAN_FINAL_RH_CERTIFIED=false"
