/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV4Lean.Off.ExactMirrorDisplacement
import RHV4Lean.Terminal.Universalization

/-! F19 diagnostic: this is NOT an assumption and does NOT prove RH.
The numerical obligation needed to contradict MIR-TRAP is equivalent to RH
when universally required on OFF zeros. It cannot be smuggled into GP3.
-/
namespace RHV4Lean
open RHV3Lean

theorem thm_mirrorBudgetClosure_iff_riemannHypothesis :
    (∀ z : TUpperNonTrivialZetaZero,
      rZeroRadialPosition z.1 ≠ (1 : ℝ) / 2 →
      Real.pi / rZeroHeight z.1 ≤ |mirrorPhaseDisplacement z|) ↔
    RiemannHypothesis := by
  constructor
  · intro h
    apply riemannHypothesis_of_rhv4_allUpperCentral
    intro z
    by_contra hOff
    exact (not_le.mpr (thm_mirrorPhaseDisplacement_lt_fullStep z)) (h z hOff)
  · intro hRH z hOff
    exact (hOff (thm_zeroRadialPosition_half_of_riemannHypothesis hRH z.1)).elim

end RHV4Lean
