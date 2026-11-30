/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Event.TowerReading
import Lean

/-!
# Certificat de dépendances P0–P3

Pour chaque théorème du socle (`Event/Foundation.lean`, `Event/TowerReading.lean`), on
calcule la clôture transitive des constantes utilisées (type + preuve) et on vérifie
qu'aucune constante des couches interdites (OFF, miroir, RH, terminal, premier, M9,
fibre, comptage, occurrence, loi) n'y apparaît. Sortie : modules RHV touchés et
liste (vide attendue) des constantes interdites.
-/

open Lean Elab Command

namespace RHV5Fresh.DepAudit

partial def depClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        for u in ci.getUsedConstantsAsSet.toList do
          if !seen.contains u then stack := u :: stack
      | none => pure ()
  return seen

def forbidden : List String :=
  ["Off", "Mirror", "RiemannHypothesis", "Terminal", "CellExit", "Fibre", "Fiber", "M9",
   "Prime", "Seam", "Occurrence", "HeightEvent", "Counting", "Anchor", "Law", "SamePrime",
   "Passage", "MZ", "Node"]

end RHV5Fresh.DepAudit

open RHV5Fresh.DepAudit in
elab "#dep_audit " ids:ident* : command => do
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
        for f in forbidden do
          if (n.toString.splitOn f).length > 1 then bad := bad.push (n, f)
    | none => pure ()
  logInfo m!"roots = {roots}\nconstants in closure = {cl.size}\nRHV modules touched = {mods.toList}\nforbidden-name hits = {bad}"

#dep_audit RHV5Fresh.thm_P0_member_is_true_zero RHV5Fresh.thm_P0_coordinates_determine_member
  RHV5Fresh.thm_P0_lt_iff_precedes RHV5Fresh.thm_P0_lt_iff_height_radial_lex
  RHV5Fresh.thm_P0_consecutive_iff RHV5Fresh.thm_P0_index_eq_ncard_Iio
#dep_audit RHV5Fresh.thm_P1_event_determines_member RHV5Fresh.thm_P1_event_ssubset_iff
  RHV5Fresh.thm_P1_eventIndex_eq_zeroSourceIndex RHV5Fresh.thm_P1_eventIndex_strictMono
#dep_audit RHV5Fresh.thm_P2_consecutive_event_succ RHV5Fresh.thm_P2_consecutive_eventIndex_succ
  RHV5Fresh.thm_P2_consecutive_zeroSourceIndex_succ RHV5Fresh.thm_P2_consecutive_events_distinct
#dep_audit RHV5Fresh.thm_P3_T1_state_transports_member RHV5Fresh.thm_P3_T1_decoded_member_injective
  RHV5Fresh.thm_P3_state_decodes_orderKey RHV5Fresh.thm_P3_states_order_iff
  RHV5Fresh.thm_P3_same_contacts_same_event RHV5Fresh.thm_P3_same_orderKey_same_event
  RHV5Fresh.thm_P3_cell_decodes_member RHV5Fresh.thm_P3_tower_state_chain
  RHV5Fresh.thm_P3_address_is_not_event RHV5Fresh.thm_P3_consecutive_states_read_succ

#print axioms RHV5Fresh.thm_P0_consecutive_iff
#print axioms RHV5Fresh.thm_P1_eventIndex_eq_zeroSourceIndex
#print axioms RHV5Fresh.thm_P2_consecutive_event_succ
#print axioms RHV5Fresh.thm_P2_consecutive_eventIndex_succ
#print axioms RHV5Fresh.thm_P3_consecutive_states_read_succ
#print axioms RHV5Fresh.thm_P3_address_is_not_event
#print axioms RHV5Fresh.thm_P3_same_contacts_same_event
