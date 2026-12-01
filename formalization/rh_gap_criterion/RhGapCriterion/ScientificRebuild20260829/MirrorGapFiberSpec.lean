/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260829.TrustedZetaSeamBridge
import RhGapCriterion.ScientificRebuild20260829.DirectMirrorZeroGap
import RhGapCriterion.ScientificRebuild20260828.VonMangoldtRigidGrammar
import RhGapCriterion.SemanticTransportClosure20260821.SameTrueZeroAlignedConstructors
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedContactBetaWeld

/-!
# Scientific rebuild 2026-08-29 — exact same-object fiber

This file contains ONLY independently constructible provenance attached to one genuine positive
OFF member.  It is intentionally incapable of manufacturing the terminal contradiction.

The following objects are never confused:

* the genuine zero `rho`;
* its genuine functional mirror `reflectConjZero rho`;
* the raw ordered zero-height relation `orderedInternalGapWithNext`;
* the same-event first-return prime cell;
* the zero-source reconstructed prime grammar `zerosPrime*`;
* the canonical prime grammar `p/gnat`.

In particular this structure contains NO field equating a real ordinate difference with a natural
prime difference.  The semantic same-entry law is represented later at the grammar-property level,
not as a cross-domain numerical identity.
-/

open Complex Finset

noncomputable section

namespace RhGap.ScientificRebuild20260829

abbrev FullyAlignedEvent (T : ℝ) :=
  RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext T

/-- All independently established data attached to one genuine positive OFF member. -/
structure FiberedMirrorGapEntry
    (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}) : Type where
  /-- The exact supplied genuine member belongs to the positive bounded constellation. -/
  zero_mem : rho ∈ RhGap.positiveRepresentatives T
  /-- This same member is the local OFF hypothesis. -/
  offLine : (rho : ℂ).re ≠ 1 / 2

  /-- Actual ordered relation forced directly by the genuine functional mirror. -/
  zeroGapIndex : ℕ
  zeroGap : RhGap.orderedInternalGapWithNext T zeroGapIndex = some 0

  /-- Strong same-object/same-event context canonically constructed from this exact `rho`. -/
  event : FullyAlignedEvent T
  event_zero : event.zero = rho
  event_mirror : event.mirror = RhGap.reflectConjZero rho

  /-- One true contact cell of the same member; no mirror contact is substituted for it. -/
  contactIndex : ℤ
  stage : ℕ
  stage_pos : 1 ≤ stage

namespace FiberedMirrorGapEntry

variable {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}

/-- Prime-history entry selected by the exact same-event context. -/
def primeGapIndex (E : FiberedMirrorGapEntry T rho) : ℕ := E.event.start

/-- The functional mirror retained by the event is genuine. -/
theorem mirror_is_genuine (E : FiberedMirrorGapEntry T rho) :
    RhGap.IsNontrivialZetaZero (RhGap.reflectConjZero rho : ℂ) :=
  trustedZetaSeam.mirror_is_nontrivial rho

/-- Same exact mirror height. -/
theorem mirror_same_height (E : FiberedMirrorGapEntry T rho) :
    (RhGap.reflectConjZero rho : ℂ).im = (rho : ℂ).im :=
  trustedZetaSeam.mirror_same_height rho

/-- Complementary real coordinate of the true functional mirror. -/
theorem mirror_complementary_re (E : FiberedMirrorGapEntry T rho) :
    (RhGap.reflectConjZero rho : ℂ).re = 1 - (rho : ℂ).re :=
  trustedZetaSeam.mirror_complementary_re rho

/-- The same true member contact pair recovers both primitive coordinates of `rho`. -/
theorem contact_pair_recovers_member (E : FiberedMirrorGapEntry T rho) :
    RhGap.e44TangentRecoveredBeta
        (RhGap.trueZeroTangentContact rho E.contactIndex)
        (RhGap.trueZeroTangentStageRight rho E.contactIndex E.stage) E.stage
        = (rho : ℂ).re
      ∧ RhGap.e44RecoveredGamma
        (RhGap.trueZeroTangentContact rho E.contactIndex)
        (RhGap.trueZeroTangentStageRight rho E.contactIndex E.stage) E.stage
        = (rho : ℂ).im := by
  simpa only [← E.event_zero] using
    E.event.sameZero_contact_pair_recovers_beta_gamma E.stage_pos E.contactIndex

/-- OFF remains visible in true contact geometry: member and mirror contacts differ. -/
theorem true_contacts_distinct (E : FiberedMirrorGapEntry T rho) :
    RhGap.trueZeroTangentContact rho E.contactIndex ≠
      RhGap.trueZeroTangentContact (RhGap.reflectConjZero rho) E.contactIndex := by
  simpa only [← E.event_zero] using
    E.event.sameZero_offLine_contact_ne_mirror E.contactIndex

/-- The localized partnership is literally attached to the same supplied zero. -/
theorem partnership_zero (E : FiberedMirrorGapEntry T rho) :
    E.event.partnership.zero = rho := by
  simpa [E.event_zero] using E.event.partnership_zero

/-- The localized partnership carries the true functional mirror of that same zero. -/
theorem partnership_mirror (E : FiberedMirrorGapEntry T rho) :
    E.event.partnership.mirror = RhGap.reflectConjZero rho := by
  calc
    E.event.partnership.mirror = E.event.mirror := rfl
    _ = RhGap.reflectConjZero rho := E.event_mirror

/-- The localized partnership uses the same first-return block. -/
theorem partnership_block (E : FiberedMirrorGapEntry T rho) :
    E.event.partnership.block = E.event.block :=
  E.event.partnership_block

/-- Exact currently compiled zero-channel reconstruction statement on the same block.

This concerns the ENCODED prime grammar reconstructed from the zero source.  It is not an equality
between raw zero-height gaps and prime gaps. -/
theorem reconstructedGrammar_eq_primeGrammar (E : FiberedMirrorGapEntry T rho) :
    RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
        E.event.block.pStart E.event.block.pLen
      = RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
          RhGap.zerosPrimeGap E.event.block.pStart E.event.block.pLen :=
  E.event.sameBlock_primeGrammar_eq_zeroReconstructedGrammar

/-- Same-member contact/Tower cocycle to the exact selected prime scale. -/
theorem tower_contact_to_same_prime (E : FiberedMirrorGapEntry T rho) :
    RhGap.transformedZeroScaleCocycle (rho : ℂ)
        (RhGap.trueZeroTangentContact rho E.contactIndex)
        (RhGap.p E.primeGapIndex : ℝ)
      = RhGap.towerCharacter (RhGap.p E.primeGapIndex : ℝ) (rho : ℂ)
          / RhGap.towerCharacter
              (RhGap.trueZeroTangentContact rho E.contactIndex) (rho : ℂ) := by
  simpa only [← E.event_zero] using
    E.event.sameZero_contact_to_prime_cocycle E.contactIndex E.primeGapIndex

/-- Independent von-Mangoldt reconstruction of the canonical prime gap at that prime-history
entry. -/
theorem vonMangoldt_prime_gap_exact (E : FiberedMirrorGapEntry T rho) :
    RhGap.zerosPrimeGap E.primeGapIndex = RhGap.gnat E.primeGapIndex :=
  RhGap.ScientificRebuild20260828.vonMangoldt_prime_gap_lock E.primeGapIndex

/-- Canonical consecutive-prime gaps are strictly positive. -/
theorem canonicalPrimeGapPositive (E : FiberedMirrorGapEntry T rho) :
    0 < RhGap.gnat E.primeGapIndex :=
  RhGap.gnat_pos E.primeGapIndex

end FiberedMirrorGapEntry

/-- Every positive genuine OFF member has the independently constructible event/provenance data. -/
def FiberedMirrorGapEventRepresentation : Prop :=
  ∀ (T : ℝ) (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}),
    rho ∈ RhGap.positiveRepresentatives T →
    (rho : ℂ).re ≠ 1 / 2 →
    Nonempty (FiberedMirrorGapEntry T rho)

#print axioms RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry.mirror_is_genuine
#print axioms RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry.reconstructedGrammar_eq_primeGrammar
#print axioms RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry.canonicalPrimeGapPositive

end RhGap.ScientificRebuild20260829
