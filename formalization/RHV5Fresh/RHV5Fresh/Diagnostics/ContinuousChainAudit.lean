/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.IntrinsicContactTransport
import RHV5Fresh.Diagnostics.ContactLawScope
import RHV5Fresh.Terminal.ConditionalRH
import Lean

/-!
# Audit de la route continue partielle

Les signatures affichent les états reçus, jamais construits depuis le zéro.
La clôture type + corps est contrôlée, et pas seulement la liste des imports.
Le contrôle échoue sur une dépendance scientifique discrète/arithmétique
dans le fragment géométrique, ou sur un axiome hors de la liste permise.
Les terminaux conditionnels sont imprimés uniquement pour constater leur portée.
-/

open Lean Elab Command

namespace RHV5Fresh.ContinuousAudit

partial def closure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while true do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for u in ci.getUsedConstantsAsSet.toList do
          if !seen.contains u then stack := u :: stack
  return seen

def forbidden : List String :=
  ["address", "window", "incidence", "basecontacts", "betatcontact",
   "principalbranch", "prime", "rank", "counting", "occurrence", "m9",
   "canonicalstate", "towerstateat", "cellExitLaw", "fibreOccurrenceLaw"]

elab "#continuous_audit " ids:ident* : command => do
  let env ← getEnv
  let roots ← ids.toList.mapM fun id => do
    let cs ← liftCoreM (realizeGlobalConst id)
    pure cs.head!
  let cl := closure env roots
  let mut bad : Array Name := #[]
  let mut axs : Array Name := #[]
  for n in cl.toList do
    if n.toString.startsWith "RHV" then
      if forbidden.any (fun s => (n.toString.toLower.splitOn s.toLower).length > 1) then
        bad := bad.push n
    if let some (.axiomInfo _) := env.find? n then
      axs := axs.push n
      if !([``propext, ``Classical.choice, ``Quot.sound].contains n) then
        bad := bad.push n
  for n in roots do
    if let some ci := env.find? n then
      let deps := ci.getUsedConstantsAsSet.toList.filter
        (fun d => d.toString.startsWith "RHV")
      logInfo m!"direct scientific dependencies: {n} -> {deps}"
  logInfo m!"closure size = {cl.size}; axioms = {axs}; forbidden = {bad}"
  if !bad.isEmpty then throwError "continuous chain dependency audit failed"

end RHV5Fresh.ContinuousAudit

open RHV3Lean RHV5Fresh RHV5Fresh.Diagnostics RHV5Fresh.ContinuousAudit

#check trueTowerCoordinates
#check tTowerState
#check thm_effectiveContacts_decode_source
#check thm_same_effectiveCell_sameMember
#check thm_sameHeight_sameEffectiveMinus_sameMember
#check trueOffMirror
#check thm_off_sourceTowers_distinct
#check thm_effectiveMirror_widths
#check thm_effectiveMirror_contactMinus_ne
#check thm_contactLaws_do_not_determine_state

#continuous_audit trueTowerCoordinates tTowerState
  thm_effectiveContacts_decode_height thm_effectiveContacts_decode_beta
  thm_effectiveContacts_decode_source thm_same_effectiveCell_sameMember
  thm_sameHeight_sameEffectiveMinus_sameMember
  trueOffMirror thm_off_sourceTowers_distinct
  thm_effectiveMirror_coordinates thm_effectiveMirror_widths
  thm_effectiveMirror_contactMinus_ne
  thm_sameHeight_contact_transport thm_contact_transport_reverse
  thm_effectiveMirror_transport

#print axioms thm_effectiveMirror_transport

#print axioms thm_effectiveMirror_contactMinus_ne
#print axioms thm_contactLawState_not_subsingleton
#print axioms riemannHypothesis_of_rhv4_allUpperCentral
#check riemannHypothesis_of_fibreOccurrenceLaw
#print riemannHypothesis_of_fibreOccurrenceLaw
#print axioms riemannHypothesis_of_fibreOccurrenceLaw
#check thm_fibreOccurrenceLaw_iff_riemannHypothesis

-- Ce type est habité par des contrôles analytiques ; il ne spécifie pas
-- l'authenticité événementielle. Ce #check ne prouve pas cette authenticité.
#check (∀ z : TUpperNonTrivialZetaZero, TTrueHarmonicTowerState z)

run_cmd do
  let env ← getEnv
  for n in [`RHV5Fresh.authenticTowerState, `RHV5Fresh.trueOffZero_impossible,
      `RHV5Fresh.riemannHypothesis] do
    logInfo m!"terminal-route declaration {n}: present = {(env.find? n).isSome}"
