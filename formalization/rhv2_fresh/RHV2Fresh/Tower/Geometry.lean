/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Tower.RaysContacts

/-!
# RHV2 Fresh: exact tower geometry

This module derives half-turns, full turns, and positive composite spans from
the integer-indexed orbit.  Both the source zero and the full integer winding
address remain explicit in every composite occurrence.
-/

namespace RHV2Fresh

/-- A composite tower-cell occurrence.  Its boundaries are derived from its
source, integer start address, and positive natural span. -/
structure TCompositeTowerCell where
  sourceZero : TUpperNonTrivialZetaZero
  startAddress : ℤ
  span : ℕ
  span_pos : 0 < span

/-- Construct a composite occurrence from explicit coordinates. -/
def tCompositeTowerCell
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) (nSpan : ℕ)
    (hSpan : 0 < nSpan) : TCompositeTowerCell :=
  ⟨zZero, kAddress, nSpan, hSpan⟩

/-- The left boundary is derived at the retained start address. -/
noncomputable def TCompositeTowerCell.left (cell : TCompositeTowerCell) : ℝ :=
  rTowerIncidence cell.sourceZero cell.startAddress

/-- The right boundary is derived at the shifted integer address. -/
noncomputable def TCompositeTowerCell.right (cell : TCompositeTowerCell) : ℝ :=
  rTowerIncidence cell.sourceZero (cell.startAddress + (cell.span : ℤ))

/-- The composite cell keeps the fixed half-open convention. -/
noncomputable def TCompositeTowerCell.carrier (cell : TCompositeTowerCell) : Set ℝ :=
  Set.Ioc cell.left cell.right

/-- Initial state of a composite occurrence. -/
def TCompositeTowerCell.initialState (cell : TCompositeTowerCell) : TTowerState :=
  tTowerState cell.sourceZero cell.startAddress

/-- Terminal state of a composite occurrence. -/
def TCompositeTowerCell.terminalState (cell : TCompositeTowerCell) : TTowerState :=
  tTowerState cell.sourceZero (cell.startAddress + (cell.span : ℤ))

/-- Logarithmic diameter derived from the boundary ratio. -/
noncomputable def TCompositeTowerCell.logDiameter
    (cell : TCompositeTowerCell) : ℝ :=
  Real.log (cell.right / cell.left)

/-- Diameter per half-turn, derived using the positive explicit span. -/
noncomputable def TCompositeTowerCell.normalizedLogDiameter
    (cell : TCompositeTowerCell) : ℝ :=
  cell.logDiameter / (cell.span : ℝ)

/-- A half-turn advances logarithmic position by exactly `π / T`. -/
theorem thm_rTower_halfTurn_logShift_pi_over_height
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerLogIncidence zZero (kAddress + 1) -
        rTowerLogIncidence zZero kAddress =
      Real.pi / rZeroHeight zZero.1 :=
  thm_rTowerLogIncidence_successor zZero kAddress

/-- A half-turn advances logarithmic position by exactly `1 / ν`. -/
theorem thm_rTower_halfTurn_logShift_one_over_density
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerLogIncidence zZero (kAddress + 1) -
        rTowerLogIncidence zZero kAddress =
      1 / rTowerDensity zZero := by
  rw [thm_rTower_halfTurn_logShift_pi_over_height, rTowerDensity]
  field_simp [(thm_towerHeight_positive zZero).ne', Real.pi_ne_zero]

/-- The incidence ratio across a half-turn is `exp (π / T)`. -/
theorem thm_rTower_halfTurn_ratio_pi_over_height
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerIncidence zZero (kAddress + 1) /
        rTowerIncidence zZero kAddress =
      Real.exp (Real.pi / rZeroHeight zZero.1) := by
  rw [rTowerIncidence, rTowerIncidence, ← Real.exp_sub]
  rw [thm_rTower_halfTurn_logShift_pi_over_height]

/-- The same half-turn ratio is `exp (1 / ν)`. -/
theorem thm_rTower_halfTurn_ratio_one_over_density
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerIncidence zZero (kAddress + 1) /
        rTowerIncidence zZero kAddress =
      Real.exp (1 / rTowerDensity zZero) := by
  rw [thm_rTower_halfTurn_ratio_pi_over_height]
  congr 1
  rw [rTowerDensity]
  field_simp [(thm_towerHeight_positive zZero).ne', Real.pi_ne_zero]

/-- A full turn advances logarithmic position by exactly `2π / T`. -/
theorem thm_rTower_fullTurn_logShift_two_pi_over_height
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerLogIncidence zZero (kAddress + 2) -
        rTowerLogIncidence zZero kAddress =
      2 * Real.pi / rZeroHeight zZero.1 := by
  simpa using thm_rTowerLogIncidence_shift zZero kAddress 2

/-- A full turn advances logarithmic position by exactly `2 / ν`. -/
theorem thm_rTower_fullTurn_logShift_two_over_density
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerLogIncidence zZero (kAddress + 2) -
        rTowerLogIncidence zZero kAddress =
      2 / rTowerDensity zZero := by
  rw [thm_rTower_fullTurn_logShift_two_pi_over_height, rTowerDensity]
  field_simp [(thm_towerHeight_positive zZero).ne', Real.pi_ne_zero]

/-- A full turn is exactly the sum of its two successive half-turns. -/
theorem thm_rTower_fullTurn_eq_two_successive_halfTurns
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerLogIncidence zZero (kAddress + 2) -
        rTowerLogIncidence zZero kAddress =
      (rTowerLogIncidence zZero (kAddress + 1) -
        rTowerLogIncidence zZero kAddress) +
      (rTowerLogIncidence zZero (kAddress + 2) -
        rTowerLogIncidence zZero (kAddress + 1)) := by
  ring

/-- The incidence ratio across a full turn is `exp (2π / T)`. -/
theorem thm_rTower_fullTurn_ratio_two_pi_over_height
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerIncidence zZero (kAddress + 2) /
        rTowerIncidence zZero kAddress =
      Real.exp (2 * Real.pi / rZeroHeight zZero.1) := by
  rw [rTowerIncidence, rTowerIncidence, ← Real.exp_sub]
  rw [thm_rTower_fullTurn_logShift_two_pi_over_height]

/-- The same full-turn ratio is `exp (2 / ν)`. -/
theorem thm_rTower_fullTurn_ratio_two_over_density
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) :
    rTowerIncidence zZero (kAddress + 2) /
        rTowerIncidence zZero kAddress =
      Real.exp (2 / rTowerDensity zZero) := by
  rw [thm_rTower_fullTurn_ratio_two_pi_over_height]
  congr 1
  rw [rTowerDensity]
  field_simp [(thm_towerHeight_positive zZero).ne', Real.pi_ne_zero]

/-- Exact logarithmic shift of a composite positive span. -/
theorem thm_compositeTowerCell_logShift
    (cell : TCompositeTowerCell) :
    rTowerLogIncidence cell.sourceZero
          (cell.startAddress + (cell.span : ℤ)) -
        rTowerLogIncidence cell.sourceZero cell.startAddress =
      (cell.span : ℝ) * Real.pi / rZeroHeight cell.sourceZero.1 :=
  thm_rTowerLogIncidence_shift cell.sourceZero cell.startAddress cell.span

/-- The left boundary of a composite occurrence is positive. -/
theorem thm_compositeTowerCell_left_positive (cell : TCompositeTowerCell) :
    0 < cell.left :=
  thm_rTowerIncidence_positive cell.sourceZero cell.startAddress

/-- The right boundary of a composite occurrence is positive. -/
theorem thm_compositeTowerCell_right_positive (cell : TCompositeTowerCell) :
    0 < cell.right :=
  thm_rTowerIncidence_positive cell.sourceZero
    (cell.startAddress + (cell.span : ℤ))

/-- Positive spans orient every composite cell strictly left-to-right. -/
theorem thm_compositeTowerCell_strictOrder (cell : TCompositeTowerCell) :
    cell.left < cell.right := by
  apply thm_rTowerIncidence_strictOrder cell.sourceZero
  have hSpanInt : (0 : ℤ) < (cell.span : ℤ) := by
    exact_mod_cast cell.span_pos
  omega

/-- The logarithmic diameter is exactly `mπ / T`. -/
theorem thm_compositeTowerCell_logDiameter_eq_span_pi_over_height
    (cell : TCompositeTowerCell) :
    cell.logDiameter =
      (cell.span : ℝ) * Real.pi / rZeroHeight cell.sourceZero.1 := by
  rw [TCompositeTowerCell.logDiameter, Real.log_div
    (ne_of_gt (thm_compositeTowerCell_right_positive cell))
    (ne_of_gt (thm_compositeTowerCell_left_positive cell))]
  simp only [TCompositeTowerCell.right, TCompositeTowerCell.left,
    rTowerIncidence, Real.log_exp]
  exact thm_compositeTowerCell_logShift cell

/-- The logarithmic diameter is exactly `m / ν`. -/
theorem thm_compositeTowerCell_logDiameter_eq_span_over_density
    (cell : TCompositeTowerCell) :
    cell.logDiameter = (cell.span : ℝ) / rTowerDensity cell.sourceZero := by
  rw [thm_compositeTowerCell_logDiameter_eq_span_pi_over_height,
    rTowerDensity]
  field_simp [(thm_towerHeight_positive cell.sourceZero).ne', Real.pi_ne_zero]

/-- Every composite logarithmic diameter is strictly positive. -/
theorem thm_compositeTowerCell_logDiameter_positive
    (cell : TCompositeTowerCell) : 0 < cell.logDiameter := by
  rw [thm_compositeTowerCell_logDiameter_eq_span_pi_over_height]
  exact div_pos (mul_pos (by exact_mod_cast cell.span_pos) Real.pi_pos)
    (thm_towerHeight_positive cell.sourceZero)

/-- The normalized diameter is exactly `π / T`. -/
theorem thm_compositeTowerCell_normalizedLogDiameter_eq_pi_over_height
    (cell : TCompositeTowerCell) :
    cell.normalizedLogDiameter =
      Real.pi / rZeroHeight cell.sourceZero.1 := by
  rw [TCompositeTowerCell.normalizedLogDiameter,
    thm_compositeTowerCell_logDiameter_eq_span_pi_over_height]
  have hSpanNe : (cell.span : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt cell.span_pos)
  field_simp [hSpanNe]

/-- The normalized diameter is exactly `1 / ν`. -/
theorem thm_compositeTowerCell_normalizedLogDiameter_eq_one_over_density
    (cell : TCompositeTowerCell) :
    cell.normalizedLogDiameter = 1 / rTowerDensity cell.sourceZero := by
  rw [thm_compositeTowerCell_normalizedLogDiameter_eq_pi_over_height,
    rTowerDensity]
  field_simp [(thm_towerHeight_positive cell.sourceZero).ne', Real.pi_ne_zero]

/-- Every normalized logarithmic diameter is strictly positive. -/
theorem thm_compositeTowerCell_normalizedLogDiameter_positive
    (cell : TCompositeTowerCell) : 0 < cell.normalizedLogDiameter := by
  rw [thm_compositeTowerCell_normalizedLogDiameter_eq_pi_over_height]
  exact div_pos Real.pi_pos (thm_towerHeight_positive cell.sourceZero)

/-- For one source, normalized diameter is independent of start and positive span. -/
theorem thm_compositeTowerCell_normalizedLogDiameter_independent
    (zZero : TUpperNonTrivialZetaZero)
    (kAddress jAddress : ℤ) (mSpan nSpan : ℕ)
    (hM : 0 < mSpan) (hN : 0 < nSpan) :
    (tCompositeTowerCell zZero kAddress mSpan hM).normalizedLogDiameter =
      (tCompositeTowerCell zZero jAddress nSpan hN).normalizedLogDiameter := by
  rw [thm_compositeTowerCell_normalizedLogDiameter_eq_pi_over_height,
    thm_compositeTowerCell_normalizedLogDiameter_eq_pi_over_height]
  rfl

/-- The terminal state of `(k,m)` is the initial state of `(k+m,n)`. -/
theorem thm_compositeTowerCell_terminal_eq_shifted_initial
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ)
    (mSpan nSpan : ℕ) (hM : 0 < mSpan) (hN : 0 < nSpan) :
    (tCompositeTowerCell zZero kAddress mSpan hM).terminalState =
      (tCompositeTowerCell zZero (kAddress + (mSpan : ℤ)) nSpan hN).initialState :=
  rfl

/-- Span composition glues the shared boundary exactly. -/
theorem thm_compositeTowerCell_spanComposition_boundary
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ)
    (mSpan nSpan : ℕ) (hM : 0 < mSpan) (hN : 0 < nSpan) :
    (tCompositeTowerCell zZero kAddress mSpan hM).right =
      (tCompositeTowerCell zZero (kAddress + (mSpan : ℤ)) nSpan hN).left :=
  rfl

/-- The composite span `m+n` has the same outer boundaries as the two glued
occurrences and retains the same source zero. -/
theorem thm_compositeTowerCell_spanComposition_outer
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ)
    (mSpan nSpan : ℕ) (hM : 0 < mSpan) (hN : 0 < nSpan) :
    let first := tCompositeTowerCell zZero kAddress mSpan hM
    let second := tCompositeTowerCell zZero (kAddress + (mSpan : ℤ)) nSpan hN
    let joined := tCompositeTowerCell zZero kAddress (mSpan + nSpan)
      (Nat.add_pos_left hM nSpan)
    joined.left = first.left ∧ joined.right = second.right ∧
      joined.sourceZero = zZero := by
  dsimp only
  constructor
  · rfl
  constructor
  · change rTowerIncidence zZero (kAddress + ((mSpan + nSpan : ℕ) : ℤ)) =
      rTowerIncidence zZero ((kAddress + (mSpan : ℤ)) + (nSpan : ℤ))
    apply congrArg (rTowerIncidence zZero)
    omega
  · rfl

/-- Construction preserves the exact source zero. -/
theorem thm_compositeTowerCell_sourceZero
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) (nSpan : ℕ)
    (hSpan : 0 < nSpan) :
    (tCompositeTowerCell zZero kAddress nSpan hSpan).sourceZero = zZero :=
  rfl

/-- Construction preserves the exact integer winding/start address. -/
theorem thm_compositeTowerCell_startAddress
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) (nSpan : ℕ)
    (hSpan : 0 < nSpan) :
    (tCompositeTowerCell zZero kAddress nSpan hSpan).startAddress = kAddress :=
  rfl

/-- Construction preserves the exact positive span. -/
theorem thm_compositeTowerCell_span
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) (nSpan : ℕ)
    (hSpan : 0 < nSpan) :
    (tCompositeTowerCell zZero kAddress nSpan hSpan).span = nSpan :=
  rfl

/-- Equal explicit coordinates derive identical boundaries. -/
theorem thm_compositeTowerCell_sameCoordinates_sameBoundaries
    (zZero : TUpperNonTrivialZetaZero) (kAddress : ℤ) (nSpan : ℕ)
    (hFirst hSecond : 0 < nSpan) :
    let first := tCompositeTowerCell zZero kAddress nSpan hFirst
    let second := tCompositeTowerCell zZero kAddress nSpan hSecond
    first.left = second.left ∧ first.right = second.right := by
  simp [tCompositeTowerCell, TCompositeTowerCell.left,
    TCompositeTowerCell.right]

/-- Distinct integer winding addresses remain distinct initial states. -/
theorem thm_compositeTowerCell_distinct_winding
    (zZero : TUpperNonTrivialZetaZero) (kAddress jAddress : ℤ)
    (mSpan nSpan : ℕ) (hM : 0 < mSpan) (hN : 0 < nSpan)
    (hAddress : kAddress ≠ jAddress) :
    (tCompositeTowerCell zZero kAddress mSpan hM).initialState ≠
      (tCompositeTowerCell zZero jAddress nSpan hN).initialState := by
  intro hEqual
  have := congrArg TTowerState.address hEqual
  exact hAddress this

end RHV2Fresh
