/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/

import RhGapCriterion.ScientificRebuild20260829.MirrorGapStrengthAudit
import RhGapCriterion.MemberwiseHeightInverseContradiction
import RhGapCriterion.ScientificRebuild20260828.FinalSemanticLockStrengthAudit
import RhGapCriterion.SemanticTransportClosure20260821.PreR12MemberSensitiveAssemblyBoundary

/-!
# Four-route representation audit — corrected same-object model

This file audits formal representation only.  It does not modify or reopen the semantic master.

Route A keeps three objects separate: the raw mirror-produced zero relation, the zero-source
reconstructed prime gap, and the canonical prime gap.  The terminal fiber law is expressed only as
preservation of the grammar-level NULLITY property on the same entry.

Routes B-D retain their previous same-member provenance checks.
-/

open Complex Finset

noncomputable section

namespace RhGap.ScientificRebuild20260829

namespace FiberedMirrorGapEntry

variable {T : ℝ} {rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}}

/-- Route A boundary: the three independently proved facts coexist without object substitution. -/
theorem routeA_independent_gap_boundary (E : FiberedMirrorGapEntry T rho) :
    RhGap.orderedInternalGapWithNext T E.zeroGapIndex = some 0
      ∧ RhGap.zerosPrimeGap E.primeGapIndex = RhGap.gnat E.primeGapIndex
      ∧ 0 < RhGap.gnat E.primeGapIndex :=
  ⟨E.zeroGap, E.vonMangoldt_prime_gap_exact, E.canonicalPrimeGapPositive⟩

/-- On an assumed OFF event, nullity fidelity yields the terminal contradiction.  This is not a
numerical cross-domain equality. -/
theorem routeA_nullityFidelity_contradiction (E : FiberedMirrorGapEntry T rho) :
    E.FiberedGapNullityFidelity → False :=
  E.false_of_fiberedGapNullityFidelity

/-- Route B boundary: true member/mirror contacts remain distinct even though both exact cocycle
identities may be read at the same arbitrary canonical prime scale. -/
theorem routeB_samePrimeCocycles_coexist_with_distinctContacts
    (E : FiberedMirrorGapEntry T rho) (n : ℕ) :
    RhGap.trueZeroTangentContact rho E.contactIndex ≠
        RhGap.trueZeroTangentContact (RhGap.reflectConjZero rho) E.contactIndex
      ∧ RhGap.transformedZeroScaleCocycle (rho : ℂ)
          (RhGap.trueZeroTangentContact rho E.contactIndex) (RhGap.p n : ℝ)
        = RhGap.towerCharacter (RhGap.p n : ℝ) (rho : ℂ) /
            RhGap.towerCharacter
              (RhGap.trueZeroTangentContact rho E.contactIndex) (rho : ℂ)
      ∧ RhGap.transformedZeroScaleCocycle (RhGap.reflectConjZero rho : ℂ)
          (RhGap.trueZeroTangentContact
            (RhGap.reflectConjZero rho) E.contactIndex) (RhGap.p n : ℝ)
        = RhGap.towerCharacter (RhGap.p n : ℝ) (RhGap.reflectConjZero rho : ℂ) /
            RhGap.towerCharacter
              (RhGap.trueZeroTangentContact
                (RhGap.reflectConjZero rho) E.contactIndex)
              (RhGap.reflectConjZero rho : ℂ) :=
  ⟨E.true_contacts_distinct,
    RhGap.trueZero_tangentContact_to_prime_cocycle rho E.contactIndex n,
    RhGap.trueZero_tangentContact_to_prime_cocycle
      (RhGap.reflectConjZero rho) E.contactIndex n⟩

/-- Route C formal outcome: no height-only placement carried by this OFF event can also have a
memberwise left inverse on the same bounded genuine-zero constellation. -/
theorem routeC_no_heightDetermined_leftInverse
    (E : FiberedMirrorGapEntry T rho)
    {alpha : Type*}
    (Phi : {z : ℂ // RhGap.IsNontrivialZetaZero z} → alpha)
    (Psi : alpha → {z : ℂ // RhGap.IsNontrivialZetaZero z}) :
    ¬ (RhGap.HeightDetermined Phi ∧
      ∀ z, z ∈ RhGap.heightConstellation T → Psi (Phi z) = z) := by
  rintro ⟨hheight, hleft⟩
  have hno := RhGap.no_offline_of_heightDetermined_leftInverse
    T Phi Psi hheight hleft
  apply hno
  have hmem := E.zero_mem
  unfold RhGap.positiveRepresentatives at hmem
  rw [Finset.mem_filter] at hmem
  exact ⟨rho, hmem.1, E.offLine⟩

/-- The local member-sensitive return whose production would close Route D. -/
def RouteDLocalMemberReturn (E : FiberedMirrorGapEntry T rho) : Prop :=
  ‖RhGap.trueZeroCarrier E.event.zero E.event.finish‖ =
    ‖RhGap.trueZeroCarrier E.event.zero E.event.start‖

/-- Route D formal outcome: the independently established OFF event proves the negation of the
required local member return. -/
theorem routeD_localMemberReturn_refuted (E : FiberedMirrorGapEntry T rho) :
    ¬ E.RouteDLocalMemberReturn :=
  E.event.liftedMemberDoesNotReturn

end FiberedMirrorGapEntry

/-- Formal strength certificate for the corrected terminal fiber law. -/
theorem routeA_universal_fiberedMZEqM_iff_RH :
    FiberedMZEqM ↔ RiemannHypothesis :=
  fiberedMZEqM_iff_riemannHypothesis

/-- Strength certificate for Route D's universal member-return producer. -/
theorem routeD_universal_memberReturn_iff_RH :
    RhGap.ScientificRebuild20260828.FINAL_SEMANTIC_LOCK ↔ RiemannHypothesis :=
  RhGap.ScientificRebuild20260828.FINAL_SEMANTIC_LOCK_iff_riemannHypothesis

/-- Strength certificate for the weaker pre-R12 endpoint equality producer. -/
theorem routeD_endpointAssemblyProducer_iff_RH :
    RhGap.SemanticTransportClosure20260821.FirstReturnEndpointAssemblyProducer ↔
      RiemannHypothesis :=
  RhGap.SemanticTransportClosure20260821.firstReturnEndpointAssemblyProducer_iff_riemannHypothesis

#print axioms RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry.routeA_independent_gap_boundary
#print axioms RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry.routeA_nullityFidelity_contradiction
#print axioms RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry.routeB_samePrimeCocycles_coexist_with_distinctContacts
#print axioms RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry.routeC_no_heightDetermined_leftInverse
#print axioms RhGap.ScientificRebuild20260829.FiberedMirrorGapEntry.routeD_localMemberReturn_refuted
#print axioms RhGap.ScientificRebuild20260829.routeA_universal_fiberedMZEqM_iff_RH
#print axioms RhGap.ScientificRebuild20260829.routeD_universal_memberReturn_iff_RH
#print axioms RhGap.ScientificRebuild20260829.routeD_endpointAssemblyProducer_iff_RH

end RhGap.ScientificRebuild20260829
