/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV4Lean

#print axioms RHV4Lean.thm_primeEventSize_ge_one
#print axioms RHV4Lean.thm_firstPrimeEvent_two_three
#print axioms RHV4Lean.thm_primeEventSum_eq_terminal_sub_initial
#print axioms RHV4Lean.thm_primeEventSum_from_two_eq_terminal
#print axioms RHV4Lean.thm_primeEventSum_ne_zero_has_event_size_ge_one
#print axioms RHV4Lean.thm_canonicalPrimePath_from_two
#print axioms RHV4Lean.thm_occurrence_primeSideCounting
#print axioms RHV4Lean.thm_offMirror_twoPositions_twoBlocks_counted

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[`RHV4Lean.thm_primeEventSize_eq_abs,
      `RHV4Lean.thm_primeEventSize_ge_one,
      `RHV4Lean.thm_firstPrimeEvent_two_three,
      `RHV4Lean.thm_primeEventSum_eq_terminal_sub_initial,
      `RHV4Lean.thm_primeEventSum_from_two_eq_terminal,
      `RHV4Lean.thm_primeEventSum_ne_zero_has_event_size_ge_one,
      `RHV4Lean.thm_canonicalPrimePath_eventSum,
      `RHV4Lean.thm_canonicalPrimePath_from_two,
      `RHV4Lean.thm_gapEvent_toGrammarEvent_size,
      `RHV4Lean.thm_preOff_event_belongs_reconstructedPrimeHistory,
      `RHV4Lean.thm_reconstructedPrimeHistory_eventSum,
      `RHV4Lean.thm_reconstructedPrimeHistory_from_two,
      `RHV4Lean.thm_mirror_sameStage_cells_overlap,
      `RHV4Lean.thm_occurrence_primeSideCounting,
      `RHV4Lean.thm_offMirror_twoPositions_twoBlocks_counted] do
    let axs ← collectAxioms n
    unless axs.all standard.contains do
      throwError "Nonstandard axiom in discrete/weld parent {n}: {axs}"
  logInfo "DISCRETE_AND_WELD_SCIENTIFIC_AXIOM_COUNT=0"
  logInfo "LEAN_FINAL_RH_CERTIFIED=false"
