/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosure

/-!
# TDD — progressive fibered first-return closure P0/P1

These tests exercise the restored P0 closure, the single P1 provenance refinement, and the
literal same-term contradiction against `liftedMemberDoesNotReturn`.
-/

open Complex Finset

noncomputable section

namespace RhGap.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosureTDD

/-! T1 — P0 still closes RH. -/

example (H : FirstReturnMemberSensitiveFidelityP0) : RiemannHypothesis :=
  riemannHypothesis_of_P0 H

/-! T2 — P0 remains exactly RH-strength. -/

example : FirstReturnMemberSensitiveFidelityP0 ↔ RiemannHypothesis :=
  P0_iff_riemannHypothesis

/-! T3 — P1 explicitly contains the partnership of the same case and its endpoints. -/

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP1At X) : X.partnership.zero = X.zero :=
  h.partnershipZero

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP1At X) : X.partnership.block = X.block :=
  h.partnershipBlock

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP1At X) : X.partnership.block.pStart = X.start :=
  h.partnershipStart

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP1At X) : X.partnership.block.pEnd = X.finish :=
  h.partnershipFinish

/-! T4 — P1 projects to P0 without a carrier conversion. -/

example (H : FirstReturnMemberSensitiveFidelityP1) :
    FirstReturnMemberSensitiveFidelityP0 :=
  P0_of_P1 H

/-! T5 — P0 enriches automatically to P1. -/

example (H : FirstReturnMemberSensitiveFidelityP0) :
    FirstReturnMemberSensitiveFidelityP1 :=
  P1_of_P0 H

/-! T6 — P1 and P0 are equivalent. -/

example : FirstReturnMemberSensitiveFidelityP1 ↔
    FirstReturnMemberSensitiveFidelityP0 :=
  P1_iff_P0

/-! T7 — P1 still closes RH. -/

example (H : FirstReturnMemberSensitiveFidelityP1) : RiemannHypothesis :=
  riemannHypothesis_of_P1 H

/-! T8 — P1 remains exactly RH-strength. -/

example : FirstReturnMemberSensitiveFidelityP1 ↔ RiemannHypothesis :=
  P1_iff_riemannHypothesis

/-! T9 — the local contradiction keeps the literal zero, endpoints and carrier terms. -/

example {T : ℝ} (X : FullyAlignedSameEventContext T)
    (h : FiberedFirstReturnClosureP1At X) : False :=
  X.liftedMemberDoesNotReturn h.returnEq

/-! T10 — RED: non-return is the exact negation of the unchanged P1 field. -/

example {T : ℝ} (X : FullyAlignedSameEventContext T) :
    ¬ (‖RhGap.trueZeroCarrier X.zero X.finish‖
      = ‖RhGap.trueZeroCarrier X.zero X.start‖) :=
  X.liftedMemberDoesNotReturn

#print axioms RhGap.SemanticTransportClosure20260821.riemannHypothesis_of_P0
#print axioms RhGap.SemanticTransportClosure20260821.P0_iff_riemannHypothesis
#print axioms RhGap.SemanticTransportClosure20260821.P1_iff_P0
#print axioms RhGap.SemanticTransportClosure20260821.riemannHypothesis_of_P1
#print axioms RhGap.SemanticTransportClosure20260821.P1_iff_riemannHypothesis

end RhGap.SemanticTransportClosure20260821.ProgressiveFiberedFirstReturnClosureTDD
