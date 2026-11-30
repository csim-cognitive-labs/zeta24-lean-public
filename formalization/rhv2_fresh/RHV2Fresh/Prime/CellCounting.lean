/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Tower.Geometry
import RHV2Fresh.Prime.Canonical

/-!
# RHV2 Fresh: exact prime content of a composite tower cell

The tower geometry supplies the cell before arithmetic is inspected.  This
module reads the prime content of that already-constructed cell with the fixed
half-open convention `(left, right]`.  It does not distinguish or select any
cell occurrence.
-/

namespace RHV2Fresh

/-- The finite set of primes in the already-constructed cell `(left, right]`.
The natural floors translate its positive real boundaries; they do not choose
any tower coordinate. -/
noncomputable def TCompositeTowerCell.primesInCell
    (cell : TCompositeTowerCell) : Finset ℕ :=
  (Nat.floor cell.right).primesLE \ (Nat.floor cell.left).primesLE

/-- Exact membership in the cell-prime finset.  The left boundary is strict
and the right boundary is inclusive. -/
theorem thm_primesInCell_membership_iff (cell : TCompositeTowerCell) (p : ℕ) :
    p ∈ cell.primesInCell ↔
      Nat.Prime p ∧ cell.left < (p : ℝ) ∧ (p : ℝ) ≤ cell.right := by
  rw [TCompositeTowerCell.primesInCell, Finset.mem_sdiff,
    Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpRight, hpPrime⟩, hpNotLeft⟩
    have hpFloorLeft : Nat.floor cell.left < p := by
      exact Nat.lt_of_not_ge fun hpLeft ↦ hpNotLeft ⟨hpLeft, hpPrime⟩
    exact ⟨hpPrime,
      (Nat.floor_lt (le_of_lt (thm_compositeTowerCell_left_positive cell))).mp
        hpFloorLeft,
      (Nat.le_floor_iff
        (le_of_lt (thm_compositeTowerCell_right_positive cell))).mp hpRight⟩
  · rintro ⟨hpPrime, hpLeft, hpRight⟩
    have hpFloorRight : p ≤ Nat.floor cell.right :=
      (Nat.le_floor_iff
        (le_of_lt (thm_compositeTowerCell_right_positive cell))).mpr hpRight
    refine ⟨⟨hpFloorRight, hpPrime⟩, ?_⟩
    rintro ⟨hpFloorLeft, _hpPrimeAgain⟩
    have hpAtOrBelowLeft : (p : ℝ) ≤ cell.left :=
      (Nat.le_floor_iff
        (le_of_lt (thm_compositeTowerCell_left_positive cell))).mp hpFloorLeft
    exact (not_lt_of_ge hpAtOrBelowLeft) hpLeft

/-- The exact predicate represented by `primesInCell` is finite. -/
theorem thm_primesInCell_predicate_finite (cell : TCompositeTowerCell) :
    Set.Finite {p : ℕ |
      Nat.Prime p ∧ cell.left < (p : ℝ) ∧ (p : ℝ) ≤ cell.right} := by
  have hSet :
      {p : ℕ | Nat.Prime p ∧ cell.left < (p : ℝ) ∧ (p : ℝ) ≤ cell.right} =
        (cell.primesInCell : Set ℕ) := by
    ext p
    exact (thm_primesInCell_membership_iff cell p).symm
  rw [hSet]
  exact cell.primesInCell.finite_toSet

/-- Every member of the finite cell content is prime. -/
theorem thm_primesInCell_member_isPrime {cell : TCompositeTowerCell} {p : ℕ}
    (hp : p ∈ cell.primesInCell) : Nat.Prime p :=
  (thm_primesInCell_membership_iff cell p).mp hp |>.1

/-- Every member lies strictly above the left boundary. -/
theorem thm_primesInCell_member_aboveLeft {cell : TCompositeTowerCell} {p : ℕ}
    (hp : p ∈ cell.primesInCell) : cell.left < (p : ℝ) :=
  (thm_primesInCell_membership_iff cell p).mp hp |>.2.1

/-- Every member lies at or below the right boundary. -/
theorem thm_primesInCell_member_atOrBelowRight
    {cell : TCompositeTowerCell} {p : ℕ}
    (hp : p ∈ cell.primesInCell) : (p : ℝ) ≤ cell.right :=
  (thm_primesInCell_membership_iff cell p).mp hp |>.2.2

/-- An integer prime exactly on the strict left boundary is excluded. -/
theorem thm_primesInCell_left_integer_prime_boundary_excluded
    (cell : TCompositeTowerCell) (p : ℕ)
    (_hpPrime : Nat.Prime p) (hpBoundary : (p : ℝ) = cell.left) :
    p ∉ cell.primesInCell := by
  intro hpMem
  have hpAbove := thm_primesInCell_member_aboveLeft hpMem
  exact (lt_irrefl cell.left) (hpBoundary ▸ hpAbove)

/-- An integer prime exactly on the inclusive right boundary is included. -/
theorem thm_primesInCell_right_integer_prime_boundary_included
    (cell : TCompositeTowerCell) (p : ℕ)
    (hpPrime : Nat.Prime p) (hpBoundary : (p : ℝ) = cell.right) :
    p ∈ cell.primesInCell := by
  apply (thm_primesInCell_membership_iff cell p).mpr
  refine ⟨hpPrime, ?_, hpBoundary.le⟩
  calc
    cell.left < cell.right := thm_compositeTowerCell_strictOrder cell
    _ = (p : ℝ) := hpBoundary.symm

/-- The geometric prime count is the cardinal of its exact finite content. -/
noncomputable def TCompositeTowerCell.primeCount
    (cell : TCompositeTowerCell) : ℕ :=
  cell.primesInCell.card

/-- The count unfolds to the cardinal of `primesInCell`. -/
theorem thm_primeCount_eq_card (cell : TCompositeTowerCell) :
    cell.primeCount = cell.primesInCell.card :=
  rfl

/-- Exact inclusive-prime-counting identity for the convention `(left,right]`. -/
theorem thm_primeCount_eq_primeCounting_difference
    (cell : TCompositeTowerCell) :
    cell.primeCount =
      Nat.primeCounting (Nat.floor cell.right) -
        Nat.primeCounting (Nat.floor cell.left) := by
  rw [thm_primeCount_eq_card, TCompositeTowerCell.primesInCell]
  have hFloor : Nat.floor cell.left ≤ Nat.floor cell.right :=
    Nat.floor_mono (le_of_lt (thm_compositeTowerCell_strictOrder cell))
  rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono hFloor),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]

/-- A cell has count zero exactly when it contains no prime. -/
theorem thm_primeCount_zero_iff_no_prime_in_cell (cell : TCompositeTowerCell) :
    cell.primeCount = 0 ↔
      ¬ ∃ p : ℕ,
        Nat.Prime p ∧ cell.left < (p : ℝ) ∧ (p : ℝ) ≤ cell.right := by
  constructor
  · intro hZero
    have hEmpty : cell.primesInCell = ∅ :=
      Finset.card_eq_zero.mp (thm_primeCount_eq_card cell ▸ hZero)
    rintro ⟨p, hp⟩
    have hpMem := (thm_primesInCell_membership_iff cell p).mpr hp
    rw [hEmpty] at hpMem
    exact Finset.notMem_empty p hpMem
  · intro hNoPrime
    rw [thm_primeCount_eq_card, Finset.card_eq_zero]
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hpMem
    exact hNoPrime ⟨p, (thm_primesInCell_membership_iff cell p).mp hpMem⟩

/-- A cell has count one exactly when its prime-content predicate has a unique
witness.  This is generic cardinal combinatorics and asserts no count value for
any distinguished occurrence. -/
theorem thm_primeCount_one_iff_existsUnique_prime_in_cell
    (cell : TCompositeTowerCell) :
    cell.primeCount = 1 ↔
      ∃! p : ℕ,
        Nat.Prime p ∧ cell.left < (p : ℝ) ∧ (p : ℝ) ≤ cell.right := by
  rw [thm_primeCount_eq_card, Finset.card_eq_one_iff_existsUnique]
  constructor
  · rintro ⟨p, hpMem, hpUnique⟩
    exact ⟨p, (thm_primesInCell_membership_iff cell p).mp hpMem,
      fun q hq ↦ hpUnique q ((thm_primesInCell_membership_iff cell q).mpr hq)⟩
  · rintro ⟨p, hp, hpUnique⟩
    exact ⟨p, (thm_primesInCell_membership_iff cell p).mpr hp,
      fun q hq ↦ hpUnique q ((thm_primesInCell_membership_iff cell q).mp hq)⟩

end RHV2Fresh
