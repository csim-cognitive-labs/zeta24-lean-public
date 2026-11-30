/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Event.OccurrenceReading
import RHV5Fresh.Diagnostics.P0P3DepAudit

/-!
# Certificat de dépendances P0–P6

Clôture transitive des constantes (type + preuve) des théorèmes normatifs de
`Event/FibreReading.lean` (P4) et `Event/OccurrenceReading.lean` (P5–P6). Contrôles
anti-déviation de la passe : aucune constante OFF (`PIsOffCriticalLine`, `trueOffMirror`,
`thm_transport_offPair`), aucun `S7S8Scope`/`thm_S9_*`, aucune `RiemannHypothesis`,
aucune `PFibreOccurrenceLaw`, aucun terminal ; `sorryAx` absent.
-/

open Lean Elab Command RHV5Fresh.DepAudit

def forbiddenP4P6 : List String :=
  ["Off", "trueOffMirror", "RiemannHypothesis", "S7", "S8", "S9", "FibreOccurrenceLaw",
   "CellExitLaw", "ProgressionLaw", "Terminal", "sorryAx", "SameEventRaccord",
   "Event.Transport", "RHV5Fresh.Bridge", "CountingChain", "SelectedState", "M1_pair"]

elab "#dep_audit_p4p6 " ids:ident* : command => do
  let env ← getEnv
  let roots ← ids.toList.mapM fun (id : TSyntax `ident) => do
    let cs ← liftCoreM (realizeGlobalConst id)
    pure cs.head!
  let cl := depClosure env roots
  let mut bad : Array (Name × String) := #[]
  let mut mods : NameSet := {}
  for n in cl.toList do
    match env.getModuleFor? n with
    | some m =>
      if m.toString.startsWith "RHV" then
        mods := mods.insert m
        for f in forbiddenP4P6 do
          if (n.toString.splitOn f).length > 1 then bad := bad.push (n, f)
          if (m.toString.splitOn f).length > 1 then bad := bad.push (n, s!"module:{f}")
    | none =>
      if n == ``sorryAx then bad := bad.push (n, "sorryAx")
  logInfo m!"roots = {roots}\nconstants in closure = {cl.size}\nRHV modules touched = {mods.toList}\nforbidden hits = {bad}"

-- P4
#dep_audit_p4p6 RHV5Fresh.thm_P4_heightNode_determines_event_iff_fibre_singleton
  RHV5Fresh.thm_P4_heightNode_fibrePosition_determine_event
  RHV5Fresh.thm_P4_heightIndex_reads_event RHV5Fresh.thm_P4_heightIndex_eq_iff_sameHeight
  RHV5Fresh.thm_P4_heightIndex_determines_event_iff_fibre_singleton
  RHV5Fresh.thm_P4_consecutive_height_dichotomy RHV5Fresh.thm_P4_T2_transports_observable_only
  RHV5Fresh.thm_P4_fibreLaterCount_reads_event
  RHV5Fresh.thm_P4_eventIndex_eq_heightIndex_add_fibreLater
  RHV5Fresh.thm_P4_fibreLaterCount_consecutive RHV5Fresh.thm_P4_eventIndex_determines_event
  RHV5Fresh.thm_P4_heightIndex_fibreLater_determine_event
  RHV5Fresh.thm_T6_fibre_iff_node RHV5Fresh.thm_T6_height_rank_le_member_rank
-- P5
#dep_audit_p4p6 RHV5Fresh.thm_P5_occurrenceOfEvent_chain
  RHV5Fresh.thm_P5_occurrenceOfEvent_eq_memberMZOccurrence
  RHV5Fresh.thm_P5_T4_state_event_occurrence RHV5Fresh.thm_P5_T5_node_occurrence
  RHV5Fresh.thm_P5_T5_occurrence_eq_event_occurrence_iff RHV5Fresh.thm_P5_two_readings_same_MZ
-- P6
#dep_audit_p4p6 RHV5Fresh.thm_P6_occurrenceOfEvent_eq_primeAtRank
  RHV5Fresh.thm_P6_occurrence_determines_event RHV5Fresh.thm_P6_consecutive_occurrence_succ
  RHV5Fresh.thm_P6_consecutive_occurrence_eq_primeSuccessor RHV5Fresh.thm_P6_full_chain

#print axioms RHV5Fresh.thm_P4_eventIndex_eq_heightIndex_add_fibreLater
#print axioms RHV5Fresh.thm_P4_eventIndex_determines_event
#print axioms RHV5Fresh.thm_P4_heightNode_determines_event_iff_fibre_singleton
#print axioms RHV5Fresh.thm_P5_occurrenceOfEvent_eq_memberMZOccurrence
#print axioms RHV5Fresh.thm_P5_T5_occurrence_eq_event_occurrence_iff
#print axioms RHV5Fresh.thm_P6_occurrenceOfEvent_eq_primeAtRank
#print axioms RHV5Fresh.thm_P6_consecutive_occurrence_succ
#print axioms RHV5Fresh.thm_P6_full_chain
#print axioms RHV3Lean.thm_M9aChannelIdentityOnNaturals_proved
#print axioms RHV3Lean.smoothed_riemann_explicit_formula
