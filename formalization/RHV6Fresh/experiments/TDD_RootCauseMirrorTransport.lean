/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Direct.Raccords
import RHV6Fresh.Terminal.OnRegimeInduction

/-! Logical audit interfaces, not an independent ON propagation law. -/
namespace RHV6Fresh.RootCause
open RHV3Lean

theorem fixed_output_of_equivariant_unique {α : Type*} (M : α → α)
    (P : α → α → Prop) {e l : α}
    (h : P e l) (hfixed : M e = e)
    (hequiv : ∀ a b, P a b → P (M a) (M b))
    (hunique : ∀ b c, P e b → P e c → b = c) : M l = l := by
  have hm := hequiv e l h
  rw [hfixed] at hm
  exact hunique _ _ hm h

/-- Actual successor uniqueness discharges determination, but mirror admissibility
    is exactly ON of the output, not a weaker arithmetic premise. -/
theorem mirrored_successor_iff_on {e l : TrueZero}
    (h : PZeroMembersConsecutive e.1 l.1)
    (he : rZeroRadialPosition e.1 = 1 / 2) :
    PZeroMembersConsecutive (mirrorMember e).1 (mirrorMember l).1 ↔
      rZeroRadialPosition l.1 = 1 / 2 := by
  have hfix := (mirrorMember_eq_self_iff e).mpr he
  rw [hfix]
  constructor
  · intro hm
    exact (mirrorMember_eq_self_iff l).mp (consecutive_successor_unique hm h)
  · intro hl
    rwa [(mirrorMember_eq_self_iff l).mpr hl]

/-- Reflection reverses the radial order inside a fixed-height fibre. -/
theorem mirror_reverses_same_height {e l : TrueZero}
    (hT : rZeroHeight e.1 = rZeroHeight l.1)
    (hβ : rZeroRadialPosition e.1 < rZeroRadialPosition l.1) :
    PZeroMemberPrecedes (mirrorMember l).1 (mirrorMember e).1 := by
  rw [thm_zeroMemberPrecedes_iff_height_radial_lex]
  right
  constructor
  · simpa only [mirrorMember_ordinate] using hT.symm
  · simp only [mirrorMember_radial]
    linarith

/-- Exact cell-coordinate bounds. The integer displacement still has to be
    bounded independently before this yields an arithmetic height bound. -/
theorem cell_span_bounds {r v d η₀ η₁ : ℝ}
    (hv : 0 < v) (h₀ : 0 < η₀) (h₀' : η₀ ≤ 1)
    (h₁ : 0 < η₁) (h₁' : η₁ ≤ 1)
    (h : r / v = d + η₁ - η₀) :
    (d - 1) * v < r ∧ r < (d + 1) * v := by
  have he : r = (d + η₁ - η₀) * v := (div_eq_iff hv.ne').mp h
  constructor <;> nlinarith

end RHV6Fresh.RootCause
#print axioms RHV6Fresh.RootCause.fixed_output_of_equivariant_unique
#print axioms RHV6Fresh.RootCause.mirrored_successor_iff_on
#print axioms RHV6Fresh.RootCause.mirror_reverses_same_height
#print axioms RHV6Fresh.RootCause.cell_span_bounds
