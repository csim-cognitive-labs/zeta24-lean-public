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
# TDD — progressive fibered first-return closure P2

These tests exercise only the conservative C4/C5 absorption from P1 to P2 and verify that
the local contradiction still consumes the literal `p1.returnEq` field.
-/

open Complex Finset

noncomputable section

namespace RhGap.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosureP2TDD

/-! T1 — P1 still compiles and closes RH. -/

example (H : FirstReturnMemberSensitiveFidelityP1) : RiemannHypothesis :=
  riemannHypothesis_of_P1 H

/-! T2 — P2 contains exactly the same P1 object. -/

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) : FiberedFirstReturnClosureP1At X :=
  h.p1

/-! T3 — P2 records the canonical source of the same capture. -/

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) :
    X.partnership.capture.source = RhGap.canonicalZetaZeroSource :=
  h.sourceCanonical

/-! T4 — P2 records the complete canonical zero capture. -/

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) :
    X.partnership.capture.zeroSide.members
      = RhGap.zeroOrderedMembers RhGap.canonicalZetaZeroSource T :=
  h.zeroCaptureComplete

/-! T5 — the same `X.zero` belongs to that capture. -/

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) :
    (X.zero : ℂ) ∈ X.partnership.capture.zeroSide.members :=
  h.sameZeroInCapture

/-! T6 — the same `X.mirror` belongs to the same capture. -/

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) :
    (X.mirror : ℂ) ∈ X.partnership.capture.zeroSide.members :=
  h.sameMirrorInCapture

/-! T7 — the same prime side is the canonical real prime history `M`. -/

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) :
    X.partnership.capture.primeSide
      = RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat
          X.block.pStart X.block.pLen :=
  h.primeSideEqM

/-! T8 — that literal same prime side is the zero-reconstructed history `M^Z`. -/

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) :
    X.partnership.capture.primeSide
      = RhGap.completeGrammarBlockOf RhGap.zerosPrimeCount RhGap.zerosPrimePosition
          RhGap.zerosPrimeGap X.block.pStart X.block.pLen :=
  h.primeSideEqMZ

/-! T9 — P2 projects to P1. -/

example (H : FirstReturnMemberSensitiveFidelityP2) :
    FirstReturnMemberSensitiveFidelityP1 :=
  P1_of_P2 H

/-! T10 — P1 enriches automatically to P2. -/

example (H : FirstReturnMemberSensitiveFidelityP1) :
    FirstReturnMemberSensitiveFidelityP2 :=
  P2_of_P1 H

/-! T11 — P2 and P1 are equivalent. -/

example : FirstReturnMemberSensitiveFidelityP2 ↔
    FirstReturnMemberSensitiveFidelityP1 :=
  P2_iff_P1

/-! T12 — P2 and P0 are equivalent. -/

example : FirstReturnMemberSensitiveFidelityP2 ↔
    FirstReturnMemberSensitiveFidelityP0 :=
  P2_iff_P0

/-! T13 — P2 still closes RH through P1/P0. -/

example (H : FirstReturnMemberSensitiveFidelityP2) : RiemannHypothesis :=
  riemannHypothesis_of_P2 H

/-! T14 — P2 remains exactly RH-strength. -/

example : FirstReturnMemberSensitiveFidelityP2 ↔ RiemannHypothesis :=
  P2_iff_riemannHypothesis

/-! T15 — local contradiction uses literal `p1.returnEq` versus non-return. -/

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) : False :=
  X.liftedMemberDoesNotReturn h.p1.returnEq

/-! RED — P2 exposes no replacement terminal statement: its proof is literally P1's field. -/

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP2At X) :
    ‖RhGap.trueZeroCarrier X.zero X.finish‖
      = ‖RhGap.trueZeroCarrier X.zero X.start‖ :=
  h.p1.returnEq

#print axioms RhGap.SemanticTransportClosure20260821.P2_iff_P1
#print axioms RhGap.SemanticTransportClosure20260821.P2_iff_P0
#print axioms RhGap.SemanticTransportClosure20260821.riemannHypothesis_of_P2
#print axioms RhGap.SemanticTransportClosure20260821.P2_iff_riemannHypothesis

end RhGap.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosureP2TDD
