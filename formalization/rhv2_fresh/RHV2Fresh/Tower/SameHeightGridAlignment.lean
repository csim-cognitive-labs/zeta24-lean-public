/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Tower.Core

/-!
# RHV2 Fresh — cross-member grid alignment at equal height

Authority: `docs/RHV2_STRATEGIE_SEMANTIQUE.md` §2.6, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md` §§2–5, then
`docs/RHV2_STRATEGIE_LEAN.md`.

Every result proved before this module relates a member to *itself*: its phase,
its rays, its contacts, its cell.  The mathematical master §12bis records that
the missing `T2-REL` obligation is *relational* — it constrains two distinct
members of the same passage — and that no per-member faithfulness statement can
produce a relation.

This module produces a genuine **cross-member** law, and it is prime-free:
nothing here mentions a prime, `T1`, `C3`, a rank, `psi`, or the conclusion.

The law is a rigidity of the phase.  For every genuine upper member the phase
`φ = arctan (T / β)` lies in `(0, π/2)` because `T > 0` and `β > 0`.  The ray
grid of a member has successor spacing exactly `π / T`.  Hence two members of
the *same* height carry ray grids that are offset by strictly **less than half
a spacing** — the offset can never reach a full ray.

The consequence, `sameHeight_cells_overlap`, is the first statement in the
project that forces two *distinct* members to share algebraic-axis territory.
It is strictly upstream of `NULLITY`: `NULLITY` asks that two same-height
members read the *same* prime, and this law shows their cells cannot be
disjoint, which is a necessary condition for that.  It does not prove `NULLITY`
and is not presented as proving it.
-/

namespace RHV2Fresh

/-! ## 1. The phase of any genuine upper member lies in a half-period -/

/-- Two genuine upper members never differ in phase by a full half-turn.  This
holds for arbitrary members, at equal height or not, because every phase lies
in the open interval `(0, π/2)`. -/
theorem thm_phase_offset_lt_halfPeriod
    (zZero wZero : TUpperNonTrivialZetaZero) :
    |rTowerPhase zZero - rTowerPhase wZero| < Real.pi / 2 := by
  have hz0 : 0 < rTowerPhase zZero := thm_rTowerPhase_positive zZero
  have hw0 : 0 < rTowerPhase wZero := thm_rTowerPhase_positive wZero
  have hz1 : rTowerPhase zZero < Real.pi / 2 := thm_rTowerPhase_lt_piDivTwo zZero
  have hw1 : rTowerPhase wZero < Real.pi / 2 := thm_rTowerPhase_lt_piDivTwo wZero
  rw [abs_lt]
  constructor <;> linarith

/-! ## 1bis. The sharp phase window: every phase is within `arctan (1/T)` of `π/2`

The bound of §1 is crude.  The critical strip gives much more: `β < 1` forces
every genuine member's phase into a window whose width *shrinks* with height. -/

/-- Complementary form of the phase.  `φ = π/2 - arctan (β / T)`. -/
theorem thm_rTowerPhase_eq_halfPi_sub_arctan
    (zZero : TUpperNonTrivialZetaZero) :
    rTowerPhase zZero =
      Real.pi / 2 - Real.arctan (rZeroRadialPosition zZero.1 / rZeroHeight zZero.1) := by
  have hb : 0 < rZeroRadialPosition zZero.1 := thm_towerRadialPosition_positive zZero
  have hT : 0 < rZeroHeight zZero.1 := thm_towerHeight_positive zZero
  have hpos : 0 < rZeroRadialPosition zZero.1 / rZeroHeight zZero.1 := div_pos hb hT
  rw [rTowerPhase, ← Real.arctan_inv_of_pos hpos, inv_div]

/-- **Sharp phase window.**  Because the member lies in the open critical strip,
`β < 1`, its phase exceeds `π/2 - arctan (1/T)`. -/
theorem thm_rTowerPhase_gt_halfPi_sub_arctan_inv
    (zZero : TUpperNonTrivialZetaZero) :
    Real.pi / 2 - Real.arctan (1 / rZeroHeight zZero.1) < rTowerPhase zZero := by
  have hT : 0 < rZeroHeight zZero.1 := thm_towerHeight_positive zZero
  have hb1 : rZeroRadialPosition zZero.1 < 1 :=
    lem_nonTrivialZetaZero_realPartLessThanOne zZero.1
  have hlt : rZeroRadialPosition zZero.1 / rZeroHeight zZero.1 < 1 / rZeroHeight zZero.1 :=
    (div_lt_div_iff_of_pos_right hT).2 hb1
  have hmono := Real.arctan_strictMono hlt
  rw [thm_rTowerPhase_eq_halfPi_sub_arctan]
  linarith

/-- **Sharp cross-member phase law.**  Two genuine upper members of the same
height differ in phase by strictly less than `arctan (1/T)`.

This is far stronger than §1 and it is the law §7.3 of the production contract
asks for: as the height grows, `arctan (1/T) → 0`, so the phases — and hence the
whole ray grids — of *all* members at a common height become asymptotically
identical.  Applied to the OFF mirror pair `ρ, 1-ρ̄`, which share their height by
construction, it says the two grids collapse onto each other as `T → ∞`. -/
theorem thm_sameHeight_phase_offset_lt_arctan_inv
    (zZero wZero : TUpperNonTrivialZetaZero)
    (hHeight : rZeroHeight zZero.1 = rZeroHeight wZero.1) :
    |rTowerPhase zZero - rTowerPhase wZero| <
      Real.arctan (1 / rZeroHeight zZero.1) := by
  have hzLow := thm_rTowerPhase_gt_halfPi_sub_arctan_inv zZero
  have hwLow := thm_rTowerPhase_gt_halfPi_sub_arctan_inv wZero
  rw [← hHeight] at hwLow
  have hzHigh : rTowerPhase zZero < Real.pi / 2 := thm_rTowerPhase_lt_piDivTwo zZero
  have hwHigh : rTowerPhase wZero < Real.pi / 2 := thm_rTowerPhase_lt_piDivTwo wZero
  rw [abs_lt]
  constructor <;> linarith

/-- The grid offset, measured in units of the ray spacing `π / T`, is bounded by
`arctan (1/T) / π`, which tends to `0` as the height grows. -/
theorem thm_sameHeight_logIncidence_offset_lt_arctan_inv_div_height
    (zZero wZero : TUpperNonTrivialZetaZero)
    (hHeight : rZeroHeight zZero.1 = rZeroHeight wZero.1)
    (kAddress : ℤ) :
    |rTowerLogIncidence zZero kAddress - rTowerLogIncidence wZero kAddress| <
      Real.arctan (1 / rZeroHeight zZero.1) / rZeroHeight zZero.1 := by
  have hT : (0 : ℝ) < rZeroHeight zZero.1 := thm_towerHeight_positive zZero
  have hdiff :
      rTowerLogIncidence zZero kAddress - rTowerLogIncidence wZero kAddress =
        (rTowerPhase zZero - rTowerPhase wZero) / rZeroHeight zZero.1 := by
    rw [rTowerLogIncidence, rTowerLogIncidence, ← hHeight, div_sub_div_same]
    congr 1
    ring
  rw [hdiff, abs_div, abs_of_pos hT, div_lt_div_iff_of_pos_right hT]
  exact thm_sameHeight_phase_offset_lt_arctan_inv zZero wZero hHeight

/-! ## 2. At equal height the two ray grids are offset by less than half a ray -/

/-- **Cross-member grid alignment.**  Two genuine upper members of exactly the
same height carry logarithmic ray grids offset by strictly less than half the
successor spacing `π / T` of `thm_rTowerLogIncidence_successor`.

The offset is independent of the address `kAddress`: the two grids are rigid
translates of each other. -/
theorem thm_sameHeight_logIncidence_offset_lt_halfSpacing
    (zZero wZero : TUpperNonTrivialZetaZero)
    (hHeight : rZeroHeight zZero.1 = rZeroHeight wZero.1)
    (kAddress : ℤ) :
    |rTowerLogIncidence zZero kAddress - rTowerLogIncidence wZero kAddress| <
      Real.pi / rZeroHeight zZero.1 / 2 := by
  have hT : (0 : ℝ) < rZeroHeight zZero.1 := thm_towerHeight_positive zZero
  have hdiff :
      rTowerLogIncidence zZero kAddress - rTowerLogIncidence wZero kAddress =
        (rTowerPhase zZero - rTowerPhase wZero) / rZeroHeight zZero.1 := by
    rw [rTowerLogIncidence, rTowerLogIncidence, ← hHeight, div_sub_div_same]
    congr 1
    ring
  rw [hdiff, abs_div, abs_of_pos hT, div_lt_iff₀ hT]
  have hpi : Real.pi / rZeroHeight zZero.1 / 2 * rZeroHeight zZero.1 = Real.pi / 2 := by
    field_simp
  rw [hpi]
  exact thm_phase_offset_lt_halfPeriod zZero wZero

/-! ## 3. Same-height members with the same discrete coordinates overlap -/

/-- **The first forced cross-member contact of the project.**

If two genuine upper members share their exact height, their entry address and
their positive span, then their two logarithmic terminal cells necessarily
overlap: neither can end before the other begins.

This is a consequence of §2 alone, because a span of at least one ray is
strictly wider than the maximal possible grid offset of half a ray. -/
theorem thm_sameHeight_cells_overlap
    (zZero wZero : TUpperNonTrivialZetaZero)
    (hHeight : rZeroHeight zZero.1 = rZeroHeight wZero.1)
    (kAddress : ℤ) (nSpan : ℕ) (hSpan : 0 < nSpan) :
    rTowerLogIncidence zZero kAddress <
        rTowerLogIncidence wZero (kAddress + (nSpan : ℤ)) ∧
      rTowerLogIncidence wZero kAddress <
        rTowerLogIncidence zZero (kAddress + (nSpan : ℤ)) := by
  have hT : (0 : ℝ) < rZeroHeight zZero.1 := thm_towerHeight_positive zZero
  have hspanR : (1 : ℝ) ≤ (nSpan : ℝ) := by exact_mod_cast hSpan
  -- each member advances by exactly `nSpan * π / T` across its own cell
  have hshiftZ := thm_rTowerLogIncidence_shift zZero kAddress nSpan
  have hshiftW := thm_rTowerLogIncidence_shift wZero kAddress nSpan
  rw [← hHeight] at hshiftW
  -- a full span is at least one ray
  have hray : Real.pi / rZeroHeight zZero.1 ≤
      (nSpan : ℝ) * Real.pi / rZeroHeight zZero.1 := by
    rw [div_le_div_iff_of_pos_right hT]
    nlinarith [Real.pi_pos]
  -- the grid offset is under half a ray, in both directions
  have hoff := thm_sameHeight_logIncidence_offset_lt_halfSpacing zZero wZero hHeight kAddress
  rw [abs_lt] at hoff
  constructor <;> linarith [hoff.1, hoff.2]

/-! ## 4. Surface audit -/

#check @thm_phase_offset_lt_halfPeriod
#check @thm_rTowerPhase_eq_halfPi_sub_arctan
#check @thm_rTowerPhase_gt_halfPi_sub_arctan_inv
#check @thm_sameHeight_phase_offset_lt_arctan_inv
#check @thm_sameHeight_logIncidence_offset_lt_arctan_inv_div_height
#check @thm_sameHeight_logIncidence_offset_lt_halfSpacing
#check @thm_sameHeight_cells_overlap

end RHV2Fresh
