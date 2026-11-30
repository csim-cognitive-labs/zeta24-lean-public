/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Tower.ZeroOnlyContacts
import RHV5Fresh.Diagnostics.ContinuousChainAudit

/-! Audit du producteur zéro-only : les incidences internes calculées sont autorisées,
mais aucune donnée première, occurrence, réception ou fenêtre ne le produit. -/

open Lean Elab Command
open RHV5Fresh RHV5Fresh.ContinuousAudit

elab "#zero_only_audit " ids:ident* : command => do
  let env ← getEnv
  let roots ← ids.toList.mapM fun id => do
    let cs ← liftCoreM (realizeGlobalConst id)
    pure cs.head!
  let cl := closure env roots
  let forbiddenNames := ["prime", "rank", "m9", "occurrence", "counting",
    "chainstate", "receptionstate", "canonicaladdress", "window", "principalbranch"]
  let mut bad : Array Name := #[]
  let mut axioms : Array Name := #[]
  for n in cl.toList do
    let name := n.toString.toLower
    -- Inclut aussi les noms privés préfixés par `_private`.
    if (name.splitOn "rhv").length > 1 then
      if forbiddenNames.any (fun s => (name.splitOn s).length > 1) then
        bad := bad.push n
    if let some (.axiomInfo _) := env.find? n then
      axioms := axioms.push n
      if !([``propext, ``Classical.choice, ``Quot.sound].contains n) then
        bad := bad.push n
  for n in roots do
    if let some ci := env.find? n then
      let ds := ci.getUsedConstantsAsSet.toList.filter
        (fun d => (d.toString.toLower.splitOn "rhv").length > 1)
      logInfo m!"direct scientific dependencies: {n} -> {ds}"
  logInfo m!"ZERO_ONLY closure={cl.size}; axioms={axioms}; forbidden={bad}"
  if !bad.isEmpty then throwError "zero-only selector audit failed"

#check thresholdStateFromZero
#print thresholdStateFromZero
#check thresholdContactMinus_eq_incidence
#check thresholdContactPlus_eq_nextIncidence
#check threshold_width
#check threshold_recover_height
#check threshold_tangent
#check threshold_recover_beta
#check threshold_recovers_member
#check threshold_decoded_span
#check thresholdSelector_exists_unique
#check thresholdContactMinus_minimal

#zero_only_audit thresholdStateFromZero thresholdContactMinus_eq_incidence
  thresholdContactPlus_eq_nextIncidence threshold_width threshold_recover_height
  threshold_tangent threshold_recover_beta threshold_recovers_member
  threshold_decoded_span thresholdSelector_exists_unique
  thresholdContactMinus_ge_two thresholdContactMinus_minimal

#print axioms thresholdStateFromZero
#print axioms threshold_recover_height
#print axioms threshold_recover_beta
#print axioms threshold_recovers_member
#print axioms thresholdSelector_exists_unique
