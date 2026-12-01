/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV4Lean.Bridge.MemberSensitivePreOffWeld
import RHV4Lean.Off.OffMirrorCountedEvent

#print axioms RHV4Lean.thm_occurrence_contacts_decode_same_member
#print axioms RHV4Lean.thm_occurrence_terminalPosition_eq_sameMemberM9Occurrence
#print axioms RHV4Lean.thm_occurrence_terminalPosition_eq_sameMemberCanonicalPosition
#print axioms RHV4Lean.thm_occurrence_terminalPosition_eq_primeAt_sameMemberIndex
#print axioms RHV4Lean.thm_terminalPrimePosition_belongs_reconstructedPrimeHistory
#print axioms RHV4Lean.thm_occurrence_primeSideCounting
#print axioms RHV4Lean.thm_offMirror_twoPositions_twoBlocks_counted

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let roots := #[
    `RHV4Lean.thm_occurrence_contacts_decode_same_member,
    `RHV4Lean.thm_occurrence_terminalPosition_eq_sameMemberM9Occurrence,
    `RHV4Lean.thm_occurrence_terminalPosition_eq_sameMemberCanonicalPosition,
    `RHV4Lean.thm_occurrence_terminalPosition_eq_primeAt_sameMemberIndex,
    `RHV4Lean.thm_terminalPrimePosition_belongs_reconstructedPrimeHistory,
    `RHV4Lean.thm_occurrence_primeSideCounting,
    `RHV4Lean.thm_offMirror_twoPositions_twoBlocks_counted]
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  let forbidden := #[
    `RHV4Lean.PENDING_ExperimentalInterMemberPiOverT,
    `RHV4Lean.thm_memberGrammarRank_succ_of_passage,
    `RHV3Lean.PMemberAnchorLandsInOwnCell,
    `RHV3Lean.nCellCentralPrime,
    `RHV3Lean.nCellCentralRank,
    `RHV3Lean.thm_cellFoundCount_eq_one_iff_existsUniquePrime]
  let env := (← getEnv).setExporting false
  let mut todo := roots
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing weld declaration {n}"
    let mut deps := ci.type.getUsedConstants
    if let some value := ci.value? (allowOpaque := true) then
      deps := deps ++ value.getUsedConstants
    todo := todo ++ deps
    if n.toString.startsWith "RHV4Lean." then
      logInfo m!"WELD_DEPENDENCY {n} -> {deps}"
  let hits := forbidden.filter seen.contains
  unless hits.isEmpty do
    throwError "Forbidden weld dependency: {hits}"
  for root in roots do
    let axs ← collectAxioms root
    unless axs.all standard.contains do
      throwError "Nonstandard weld axiom in {root}: {axs}"
  logInfo m!"WELD_ROOT_COUNT={roots.size}"
  logInfo m!"WELD_FORBIDDEN_DEPENDENCY_COUNT={hits.size}"
  logInfo "WELD_SCIENTIFIC_AXIOM_COUNT=0"
