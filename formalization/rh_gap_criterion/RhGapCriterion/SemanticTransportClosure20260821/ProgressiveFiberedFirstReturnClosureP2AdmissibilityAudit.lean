/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosureP2

/-!
# Gate 0 audit for the existing progressive P2 closure

This module does not change P2 and does not add a terminal premise.  It only exercises the
intrinsic admissibility and provenance theorems already available on the same fully-aligned
context, localized partnership, capture, and selected prime block.

The local contradiction at the end deliberately consumes the literal `h.p1.returnEq` field.
-/

open Complex Finset

noncomputable section

namespace RhGap.SemanticTransportClosure20260821
namespace ProgressiveFiberedFirstReturnClosureP2AdmissibilityAudit

/-! ## A0.1 — genuine member and zero domain -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    RhGap.IsNontrivialZetaZero (X.zero : ℂ) :=
  X.zero.property

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    (X.zero : ℂ).im ≠ 0 :=
  RhGap.nontrivial_zeta_zero_im_ne_zero X.zero.property

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    (X.zero : ℂ).re ∈ Set.Ioo (0 : ℝ) 1 :=
  RhGap.isNontrivialZetaZero_re_mem_Ioo X.zero.property

/-! ## A0.2 — positive context and cutoff -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    0 < (X.zero : ℂ).im := by
  have hmem := X.base.discovery.zero_mem
  unfold RhGap.positiveRepresentatives at hmem
  rw [Finset.mem_filter] at hmem
  exact hmem.2

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    |(X.zero : ℂ).im| < T :=
  RhGap.positiveRepresentative_height_lt X.base.discovery.zero_mem

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    |(X.partnership.zero : ℂ).im| < T := by
  change |(X.partnership.context.zero : ℂ).im| < T
  exact X.partnership.context.height_lt

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.zero = X.zero :=
  X.partnership_zero

/-! ## A0.3 — genuine local height fiber -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.context.members =
      RhGap.constellationHeightFiber RhGap.canonicalZetaZeroSource T
        (X.partnership.context.zero : ℂ).im :=
  X.partnership.context.members_eq

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    (X.partnership.zero : ℂ) ∈ X.partnership.context.members := by
  change (X.partnership.context.zero : ℂ) ∈ X.partnership.context.members
  exact X.partnership.context.zero_mem_members

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    ((RhGap.reflectConjZero X.partnership.context.zero :
      {z : ℂ // RhGap.IsNontrivialZetaZero z}) : ℂ) ∈
        X.partnership.context.members :=
  X.partnership.context.mirror_mem_members

example {T : ℝ} (X : FullyAlignedSameEventContext T) {z : ℂ}
    (hz : z ∈ X.partnership.context.members) :
    RhGap.IsNontrivialZetaZero z :=
  X.partnership.context.mem_members_isZero hz

example {T : ℝ} (X : FullyAlignedSameEventContext T) {z : ℂ}
    (hz : z ∈ X.partnership.context.members) :
    z.im = (X.partnership.context.zero : ℂ).im :=
  X.partnership.context.mem_members_height hz

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.context.members ⊆
      RhGap.zeroHeightFinset RhGap.canonicalZetaZeroSource T :=
  X.partnership.context.members_subset

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    (X.zero : ℂ) ∈ X.partnership.context.members := by
  simpa only [X.partnership_zero] using X.partnership.zero_mem_context

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    (X.mirror : ℂ) ∈ X.partnership.context.members := by
  change ((RhGap.reflectConjZero X.partnership.context.zero :
    {z : ℂ // RhGap.IsNontrivialZetaZero z}) : ℂ) ∈ X.partnership.context.members
  exact X.partnership.context.mirror_mem_members

/-! ## A0.4 — decoupled zero and prime indices -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    ∃ C : RhGap.DecoupledZeroPrimeCapture,
      C.source = RhGap.canonicalZetaZeroSource ∧ C.height = T ∧
      C.zeroStart = X.partnership.capture.zeroStart ∧
      C.zeroLength = X.partnership.capture.zeroLength ∧
      C.primeStart = X.partnership.capture.primeStart ∧
      C.primeLength = X.partnership.capture.primeLength :=
  RhGap.decoupled_capture_indices_are_free T
    X.partnership.capture.zeroStart X.partnership.capture.zeroLength
    X.partnership.capture.primeStart X.partnership.capture.primeLength

example (T : ℝ) (zs₁ zl₁ zs₂ zl₂ ps pl : ℕ) :
    (RhGap.canonicalDecoupledCapture T zs₁ zl₁ ps pl).primeSide =
      (RhGap.canonicalDecoupledCapture T zs₂ zl₂ ps pl).primeSide :=
  RhGap.decoupled_primeSide_independent_of_zero_window T zs₁ zl₁ zs₂ zl₂ ps pl

example (T : ℝ) (zs zl ps₁ pl₁ ps₂ pl₂ : ℕ) :
    (RhGap.canonicalDecoupledCapture T zs zl ps₁ pl₁).zeroSide =
      (RhGap.canonicalDecoupledCapture T zs zl ps₂ pl₂).zeroSide :=
  RhGap.decoupled_zeroSide_independent_of_prime_window T zs zl ps₁ pl₁ ps₂ pl₂

/-! ## A0.5 — admissible selected prime block -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    2 ≤ X.partnership.block.pStart :=
  X.partnership.block.start_ge_two

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    0 < X.partnership.block.pLen :=
  X.partnership.block.len_pos

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.block.pStart < X.partnership.block.pEnd :=
  X.partnership.block.start_lt_end

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    0 < X.partnership.block.ratio :=
  X.partnership.block.ratio_pos

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    1 < X.partnership.block.ratio :=
  X.partnership.block.one_lt_ratio

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    0 < Real.log X.partnership.block.ratio :=
  X.partnership.block.log_ratio_pos

/-! ## A0.6 — block and capture share the same anchors -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.block.pStart = X.partnership.capture.primeStart ∧
      X.partnership.block.pEnd =
        X.partnership.capture.primeStart + X.partnership.capture.primeLength :=
  X.partnership.block_identity

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.block.pStart = X.partnership.capture.primeStart :=
  X.partnership.block_start

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.block.pEnd =
      X.partnership.capture.primeStart + X.partnership.capture.primeLength :=
  X.partnership.block_pEnd

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.capture.primeSide.entry =
      RhGap.p X.partnership.capture.primeStart % 6 :=
  X.partnership.capture.primeSide_entry X.partnership.source_canonical

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    X.partnership.capture.primeSide.exitState =
      RhGap.p (X.partnership.capture.primeStart +
        X.partnership.capture.primeLength) % 6 :=
  X.partnership.capture.primeSide_exit X.partnership.source_canonical

/-! ## A0.7 — existing P2 source, complete capture, and M^Z = M fields -/

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) :
    X.partnership.capture.source = RhGap.canonicalZetaZeroSource :=
  h.sourceCanonical

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) :
    X.partnership.capture.zeroSide.members =
      RhGap.zeroOrderedMembers RhGap.canonicalZetaZeroSource T :=
  h.zeroCaptureComplete

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) :
    (X.zero : ℂ) ∈ X.partnership.capture.zeroSide.members :=
  h.sameZeroInCapture

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) :
    (X.mirror : ℂ) ∈ X.partnership.capture.zeroSide.members :=
  h.sameMirrorInCapture

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) :
    X.partnership.capture.primeSide =
      RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
        X.block.pStart X.block.pLen :=
  h.primeSideEqM

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) :
    X.partnership.capture.primeSide =
      RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
        RhGap.zerosPrimeGap X.block.pStart X.block.pLen :=
  h.primeSideEqMZ

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) :
    RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
        X.block.pStart X.block.pLen =
      RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
        RhGap.zerosPrimeGap X.block.pStart X.block.pLen :=
  h.primeSideEqM.symm.trans h.primeSideEqMZ

/-! ## A0.8 — unchanged P0/P1/P2 closure and literal terminal field -/

example (H : FirstReturnMemberSensitiveFidelityP2) :
    FirstReturnMemberSensitiveFidelityP1 :=
  P1_of_P2 H

example (H : FirstReturnMemberSensitiveFidelityP1) :
    FirstReturnMemberSensitiveFidelityP2 :=
  P2_of_P1 H

example : FirstReturnMemberSensitiveFidelityP2 ↔
    FirstReturnMemberSensitiveFidelityP1 :=
  P2_iff_P1

example : FirstReturnMemberSensitiveFidelityP2 ↔
    FirstReturnMemberSensitiveFidelityP0 :=
  P2_iff_P0

example (H : FirstReturnMemberSensitiveFidelityP2) : RiemannHypothesis :=
  riemannHypothesis_of_P2 H

example : FirstReturnMemberSensitiveFidelityP2 ↔ RiemannHypothesis :=
  P2_iff_riemannHypothesis

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) :
    ‖RhGap.trueZeroCarrier X.zero X.finish‖ =
      ‖RhGap.trueZeroCarrier X.zero X.start‖ :=
  h.p1.returnEq

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) : False :=
  X.liftedMemberDoesNotReturn h.p1.returnEq

/-!
RED dependency audit: the preceding proof is literal.  This module introduces no zero/prime
index equality, replacement terminal statement, R12 premise, oriented-fidelity premise, or RH
premise.  Those facts are checked syntactically in the mission report in addition to replay.
-/

#print axioms RhGap.SemanticTransportClosure20260821.P2_iff_P1
#print axioms RhGap.SemanticTransportClosure20260821.P2_iff_P0
#print axioms RhGap.SemanticTransportClosure20260821.riemannHypothesis_of_P2
#print axioms RhGap.SemanticTransportClosure20260821.P2_iff_riemannHypothesis
#print axioms
  RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.contradiction_of_P2

end ProgressiveFiberedFirstReturnClosureP2AdmissibilityAudit
end RhGap.SemanticTransportClosure20260821
