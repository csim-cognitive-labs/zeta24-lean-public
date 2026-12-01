/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Direct.Raccords
import RHV6Fresh.Terminal.OnRegimeInduction

/-! Independent audit tools. All new premises remain visible; no ON law is assumed
to be an arithmetic theorem. The final lemma uses the actual zero succession. -/
namespace RHV6Fresh.TransportReductionAudit
open RHV3Lean

theorem affine_on_source_iff {j e A b : ℝ}
    (hlaw : j = A * e + b) (he : e = 0) : j = 0 ↔ b = 0 := by
  simp [hlaw, he]

theorem source_at_zero_only {Q : Type*} (F : Q → ℝ → ℝ)
    (q : Q) {e j : ℝ} (h : j = F q e) (he : e = 0)
    (hsource : F q 0 = 0) : j = 0 := by
  simpa [he, hsource] using h

theorem coercive_energy_closes {j V A e : ℝ}
    (hcoerce : j ^ 2 ≤ V) (hbudget : V ≤ A * e ^ 2)
    (he : e = 0) : j = 0 := by
  rw [he] at hbudget
  nlinarith [sq_nonneg j]

theorem absorbed_residual_closes {j e A b q : ℝ}
    (hlaw : j = A * e + b) (he : e = 0)
    (hres : |b| ≤ q * |j|) (hq : q < 1) : j = 0 := by
  have hjb : j = b := by simpa [he] using hlaw
  have hz : |j| = 0 := by
    rw [← hjb] at hres
    nlinarith [abs_nonneg j]
  exact abs_eq_zero.mp hz

theorem arbitrarily_small_residual_closes {j : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → |j| ≤ ε) : j = 0 := by
  by_contra hn
  have hp : 0 < |j| := abs_pos.mpr hn
  have hb := h (|j| / 2) (by linarith)
  linarith

theorem odd_update_preserves_zero {Q : Type*} (F : Q → ℝ → ℝ)
    (q : Q) (hodd : ∀ x, F q (-x) = -F q x) : F q 0 = 0 := by
  have h := hodd 0
  simp only [neg_zero] at h
  linarith

theorem balanced_cycle_can_leave_zero :
    ∃ J : Fin 3 → ℝ, J 0 = 0 ∧ J 2 = 0 ∧ J 1 ≠ 0 := by
  refine ⟨fun i => if i = 1 then 1 else 0, ?_⟩
  norm_num [Fin.ext_iff]

theorem symmetric_fibre_need_not_be_fixed :
    (∀ x : ℝ, (x = -1 ∨ x = 1) → (-x = -1 ∨ -x = 1)) ∧
      ∃ x : ℝ, (x = -1 ∨ x = 1) ∧ -x ≠ x := by
  constructor
  · intro x hx
    rcases hx with h | h <;> rw [h] <;> norm_num
  · exact ⟨1, Or.inr rfl, by norm_num⟩

/-- Genuine succession obstruction: reflected admissibility is impossible at an
OFF output of an ON input, by successor uniqueness. This supplies no arithmetic
proof of reflected admissibility. -/
theorem authentic_off_output_excludes_reflected_successor {e l : TrueZero}
    (h : PZeroMembersConsecutive e.1 l.1)
    (he : rZeroRadialPosition e.1 = 1 / 2)
    (hl : rZeroRadialPosition l.1 ≠ 1 / 2) :
    ¬ PZeroMembersConsecutive (mirrorMember e).1 (mirrorMember l).1 := by
  intro hm
  have hfix := (mirrorMember_eq_self_iff e).mpr he
  rw [hfix] at hm
  have hout : mirrorMember l = l := consecutive_successor_unique hm h
  exact hl ((mirrorMember_eq_self_iff l).mp hout)

end RHV6Fresh.TransportReductionAudit

#print axioms RHV6Fresh.TransportReductionAudit.affine_on_source_iff
#print axioms RHV6Fresh.TransportReductionAudit.source_at_zero_only
#print axioms RHV6Fresh.TransportReductionAudit.coercive_energy_closes
#print axioms RHV6Fresh.TransportReductionAudit.absorbed_residual_closes
#print axioms RHV6Fresh.TransportReductionAudit.arbitrarily_small_residual_closes
#print axioms RHV6Fresh.TransportReductionAudit.odd_update_preserves_zero
#print axioms RHV6Fresh.TransportReductionAudit.balanced_cycle_can_leave_zero
#print axioms RHV6Fresh.TransportReductionAudit.symmetric_fibre_need_not_be_fixed
#print axioms RHV6Fresh.TransportReductionAudit.authentic_off_output_excludes_reflected_successor
