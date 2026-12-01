/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.TrapApplication
import RHV5Fresh.Diagnostics.P0P6DepAudit

/-!
# Certificat de dépendances du piège pré-OFF et de son application

* `thm_preOff_trap` (armement) : clôture sans OFF (`PIsOffCriticalLine`, module `Off.*`,
  `trueOffMirror`), RH, terminal, loi conditionnelle. `RHV5Fresh.Bridge` est retiré de la
  liste puisque `Bridge/MemberSensitivePreOffWeld` est précisément le raccord composé ; on
  vérifie à la place l'absence de `CellExit`, `FibreOccurrence`, `InterMemberProgression`.
  (Le motif « Off » nu est évité : il matche `PreOffTrap`/`PreOffWeld`.)
* `thm_offNoJump_iff_noOff`, `thm_offNoJump_forall_iff_riemannHypothesis` (portée C) :
  clôture sans `P...Law`, sans `sorryAx`.
-/

open Lean Elab Command RHV5Fresh.DepAudit

def forbiddenTrap : List String :=
  ["PIsOffCriticalLine", "RHV5Fresh.Off.", "OffCritical", "trueOffMirror", "RiemannHypothesis", "S7", "S8", "S9", "FibreOccurrenceLaw",
   "CellExitLaw", "ProgressionLaw", "Terminal", "sorryAx", "SameEventRaccord",
   "Event.Transport", "Bridge.CellExit", "Bridge.FibreOccurrence",
   "Bridge.InterMemberProgression", "CountingChain", "SelectedState", "M1_pair"]

def forbiddenScope : List String :=
  ["FibreOccurrenceLaw", "CellExitLaw", "ProgressionLaw", "sorryAx", "ConditionalRH",
   "S7S8Scope", "Bridge.CellExit", "Bridge.FibreOccurrence"]

elab "#dep_audit_named " fl:ident ids:ident* : command => do
  let env ← getEnv
  let forb ← liftCoreM (realizeGlobalConst fl)
  let forbidden : List String ←
    match forb.head! with
    | ``forbiddenTrap => pure forbiddenTrap
    | _ => pure forbiddenScope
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
          if (m.toString.splitOn f).length > 1 then bad := bad.push (n, s!"module:{f}")
    | none =>
      if n == ``sorryAx then bad := bad.push (n, "sorryAx")
  logInfo m!"roots = {roots}\nconstants in closure = {cl.size}\nRHV5 modules touched = {(mods.toList.filter fun m => m.toString.startsWith "RHV5")}\nforbidden hits = {bad}"

-- A : armement pré-OFF
#dep_audit_named forbiddenTrap RHV5Fresh.thm_preOff_trap RHV5Fresh.thm_preOff_trap_advance
  RHV5Fresh.thm_trap_terminalPosition_reads_event
-- B/C/D/E : application et portée
#dep_audit_named forbiddenScope RHV5Fresh.thm_off_passage_trap_advance
  RHV5Fresh.thm_off_passage_two_readings RHV5Fresh.thm_noJump_target_iff_false
  RHV5Fresh.thm_offNoJump_iff_noOff RHV5Fresh.thm_offNoJump_forall_iff_riemannHypothesis

#print axioms RHV5Fresh.thm_preOff_trap
#print axioms RHV5Fresh.thm_off_passage_trap_advance
#print axioms RHV5Fresh.thm_off_passage_two_readings
#print axioms RHV5Fresh.thm_offNoJump_iff_noOff
#print axioms RHV5Fresh.thm_offNoJump_forall_iff_riemannHypothesis
