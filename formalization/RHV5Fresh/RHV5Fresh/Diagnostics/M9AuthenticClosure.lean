/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Diagnostics.AuthenticOrientationScope
import RHV5Fresh.Diagnostics.ContinuousChainAudit

/-!
Audit du nouveau contrat autorisant M9 en amont du sélecteur. Les terminaux
conditionnels ne sont utilisés que pour mesurer la portée logique du résidu,
jamais pour construire les contacts. Aucun théorème RH inconditionnel n'est déclaré.
-/

namespace RHV5Fresh.Diagnostics
open RHV3Lean

/-- Portée du raccord de nullité envisagé : ce n'est pas une loi acquise. -/
theorem mirrorOccurrenceEquality_iff_RH :
    (∀ z : TUpperNonTrivialZetaZero,
      memberMZOccurrence (zUpperMirrorZero z) = memberMZOccurrence z) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply riemannHypothesis_of_rhv4_allUpperCentral
    intro z
    by_contra hOff
    exact authentic_mirror_occurrences_distinct z hOff (h z)
  · intro hRH z
    exact (thm_fibreOccurrenceLaw_iff_riemannHypothesis.mpr hRH)
      z (zUpperMirrorZero z) (thm_mirror_sameHeight z.1)

end RHV5Fresh.Diagnostics

open Lean Elab Command RHV5Fresh RHV5Fresh.Diagnostics RHV5Fresh.ContinuousAudit

run_cmd do
  let env ← getEnv
  let roots := [``authenticStateFromZero, ``authentic_selector_formula,
    ``authentic_occurrence_localized, ``authentic_width,
    ``authentic_recover_height, ``authentic_recover_beta, ``authentic_recovers_member,
    ``authenticState_unique_under_selector, ``authenticState_unique_of_localization,
    ``authentic_cell_endpoints,
    ``authentic_mirror_occurrences_distinct, ``authentic_mirror_contacts_distinct,
    ``authentic_mirror_transport, ``authentic_mirror_displacement_exact,
    ``authentic_occurrence_successor, ``authentic_passage_positive,
    ``authentic_retreat_localizes_both_occurrences,
    ``authentic_retreat_excludes_successor_beyond_cell,
    ``authentic_mirror_retreat_iff_corrected_phase]
  let cl := closure env roots
  let mut bad : Array Name := #[]
  let mut axs : Array Name := #[]
  for n in cl.toList do
    if let some (.axiomInfo _) := env.find? n then
      axs := axs.push n
      if !([``propext, ``Classical.choice, ``Quot.sound].contains n) then
        bad := bad.push n
    if ["thresholdStateFromZero", "chainState", "receptionState", "PCellExitLaw",
        "PFibreOccurrenceLaw", "riemannHypothesis", "baseContacts"].any
        (fun s => (n.toString.splitOn s).length > 1) then
      bad := bad.push n
  logInfo m!"M9 authentic closure size = {cl.size}; axioms = {axs}; forbidden = {bad}"
  if !bad.isEmpty then throwError "M9 authentic dependency audit failed"
  let upstream := closure env [``memberMZOccurrence]
  if upstream.contains ``authenticStateFromZero || upstream.contains ``selectedState then
    throwError "circular dependency: occurrence depends on selected contacts"
  logInfo "Occurrence upstream of contacts: no reverse dependency."

#check authenticStateFromZero
#print authenticStateFromZero
#check authentic_selector_formula
#check authentic_recover_height
#check authentic_recover_beta
#check authentic_recovers_member
#check authentic_mirror_displacement_exact
#print axioms authenticStateFromZero
#print axioms authentic_mirror_transport
#print axioms authentic_passage_positive
#print axioms mirrorOccurrenceEquality_iff_RH

-- Signature exacte du raccord manquant, vérifiée comme type, sans terme fourni.
#check (∀ z : RHV3Lean.TUpperNonTrivialZetaZero,
  memberMZOccurrence (RHV3Lean.zUpperMirrorZero z) = memberMZOccurrence z)
