/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Prime.CellCounting
import Mathlib.NumberTheory.Chebyshev

/-!
# RHV2 Fresh: the Von Mangoldt/Chebyshev channel of a tower cell

This module reads arithmetic mass from an already-constructed composite tower
cell.  Its interval convention is `(left, right]`.  In particular, `psi` is
kept distinct from prime counting: its support consists of all prime powers.
-/

namespace RHV2Fresh

open Finset

/-- Von Mangoldt is nonnegative at every natural number. -/
theorem thm_vonMangoldt_nonneg (n : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt n :=
  ArithmeticFunction.vonMangoldt_nonneg

/-- Von Mangoldt vanishes exactly away from prime powers. -/
theorem thm_vonMangoldt_zero_off_primePowers (n : ℕ) :
    ArithmeticFunction.vonMangoldt n = 0 ↔ ¬ IsPrimePow n :=
  ArithmeticFunction.vonMangoldt_eq_zero_iff

/-- At a prime, Von Mangoldt has the expected logarithmic value. -/
theorem thm_vonMangoldt_at_prime_eq_log {p : ℕ} (hp : Nat.Prime p) :
    ArithmeticFunction.vonMangoldt p = Real.log p :=
  ArithmeticFunction.vonMangoldt_apply_prime hp

/-- At a nonzero power of a prime, Von Mangoldt is the logarithm of the base. -/
theorem thm_vonMangoldt_at_primePower_eq_log_base {p k : ℕ}
    (hp : Nat.Prime p) (hk : k ≠ 0) :
    ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk,
    ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- The exact finite set of prime powers in the already-constructed cell. -/
noncomputable def TCompositeTowerCell.primePowersInCell
    (cell : TCompositeTowerCell) : Finset ℕ :=
  (Finset.Ioc (Nat.floor cell.left) (Nat.floor cell.right)).filter IsPrimePow

/-- The exact finite set of proper prime powers in the cell. -/
noncomputable def TCompositeTowerCell.properPrimePowersInCell
    (cell : TCompositeTowerCell) : Finset ℕ :=
  cell.primePowersInCell.filter fun n ↦ ¬ Nat.Prime n

/-- Membership in `primePowersInCell` has the exact `(left, right]` bounds. -/
theorem thm_primePowersInCell_membership_iff
    (cell : TCompositeTowerCell) (n : ℕ) :
    n ∈ cell.primePowersInCell ↔
      IsPrimePow n ∧ cell.left < (n : ℝ) ∧ (n : ℝ) ≤ cell.right := by
  rw [TCompositeTowerCell.primePowersInCell, Finset.mem_filter,
    Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hnLeft, hnRight⟩, hnPower⟩
    exact ⟨hnPower,
      (Nat.floor_lt (le_of_lt (thm_compositeTowerCell_left_positive cell))).mp hnLeft,
      (Nat.le_floor_iff
        (le_of_lt (thm_compositeTowerCell_right_positive cell))).mp hnRight⟩
  · rintro ⟨hnPower, hnLeft, hnRight⟩
    exact ⟨⟨
      (Nat.floor_lt (le_of_lt (thm_compositeTowerCell_left_positive cell))).mpr hnLeft,
      (Nat.le_floor_iff
        (le_of_lt (thm_compositeTowerCell_right_positive cell))).mpr hnRight⟩,
      hnPower⟩

/-- Membership in the proper-prime-power content is likewise exact. -/
theorem thm_properPrimePowersInCell_membership_iff
    (cell : TCompositeTowerCell) (n : ℕ) :
    n ∈ cell.properPrimePowersInCell ↔
      IsPrimePow n ∧ ¬ Nat.Prime n ∧
        cell.left < (n : ℝ) ∧ (n : ℝ) ≤ cell.right := by
  rw [TCompositeTowerCell.properPrimePowersInCell, Finset.mem_filter,
    thm_primePowersInCell_membership_iff]
  aesop

/-- Every prime occurrence in the cell is among its prime-power occurrences. -/
theorem thm_primesInCell_subset_primePowersInCell (cell : TCompositeTowerCell) :
    cell.primesInCell ⊆ cell.primePowersInCell := by
  intro p hp
  have hpData := (thm_primesInCell_membership_iff cell p).mp hp
  exact (thm_primePowersInCell_membership_iff cell p).mpr
    ⟨hpData.1.isPrimePow, hpData.2⟩

/-- Prime powers split, occurrence by occurrence, into primes and proper powers. -/
theorem thm_primePower_partition_prime_vs_proper (cell : TCompositeTowerCell) :
    cell.primePowersInCell =
      cell.primesInCell ∪ cell.properPrimePowersInCell := by
  ext n
  rw [thm_primePowersInCell_membership_iff, Finset.mem_union,
    thm_primesInCell_membership_iff,
    thm_properPrimePowersInCell_membership_iff]
  constructor
  · intro hn
    by_cases hp : Nat.Prime n
    · exact Or.inl ⟨hp, hn.2⟩
    · exact Or.inr ⟨hn.1, hp, hn.2⟩
  · rintro (hn | hn)
    · exact ⟨hn.1.isPrimePow, hn.2⟩
    · exact ⟨hn.1, hn.2.2⟩

/-- The prime and proper-prime-power pieces are disjoint. -/
theorem thm_primesInCell_disjoint_properPrimePowersInCell
    (cell : TCompositeTowerCell) :
    Disjoint cell.primesInCell cell.properPrimePowersInCell := by
  rw [Finset.disjoint_left]
  intro n hnPrime hnProper
  exact ((thm_properPrimePowersInCell_membership_iff cell n).mp hnProper).2.1
    ((thm_primesInCell_membership_iff cell n).mp hnPrime).1

/-- Total Von Mangoldt mass on the natural occurrences in `(left, right]`. -/
noncomputable def TCompositeTowerCell.vonMangoldtMass
    (cell : TCompositeTowerCell) : ℝ :=
  ∑ n ∈ Finset.Ioc (Nat.floor cell.left) (Nat.floor cell.right),
    ArithmeticFunction.vonMangoldt n

/-- Logarithmic mass of only the prime occurrences identified in F11. -/
noncomputable def TCompositeTowerCell.primeLogMass
    (cell : TCompositeTowerCell) : ℝ :=
  ∑ p ∈ cell.primesInCell, Real.log p

/-- Von Mangoldt mass of the proper prime powers in the cell. -/
noncomputable def TCompositeTowerCell.properPrimePowerMass
    (cell : TCompositeTowerCell) : ℝ :=
  ∑ q ∈ cell.properPrimePowersInCell, ArithmeticFunction.vonMangoldt q

/-- Terms away from prime powers vanish, so the local mass restricts to its support. -/
theorem thm_vonMangoldtMass_support_restricts_to_primePowers
    (cell : TCompositeTowerCell) :
    cell.vonMangoldtMass =
      ∑ n ∈ cell.primePowersInCell, ArithmeticFunction.vonMangoldt n := by
  rw [TCompositeTowerCell.vonMangoldtMass,
    TCompositeTowerCell.primePowersInCell, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _hn
  by_cases hnPower : IsPrimePow n
  · simp [hnPower]
  · simp [hnPower,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnPower]

/-- Local Von Mangoldt mass is nonnegative. -/
theorem thm_vonMangoldtMass_nonneg (cell : TCompositeTowerCell) :
    0 ≤ cell.vonMangoldtMass := by
  unfold TCompositeTowerCell.vonMangoldtMass
  exact Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- Proper-prime-power mass is nonnegative. -/
theorem thm_properPrimePowerMass_nonneg (cell : TCompositeTowerCell) :
    0 ≤ cell.properPrimePowerMass := by
  unfold TCompositeTowerCell.properPrimePowerMass
  exact Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- Exact decomposition of local mass into primes and proper prime powers. -/
theorem thm_vonMangoldtMass_split_primes_properPowers
    (cell : TCompositeTowerCell) :
    cell.vonMangoldtMass = cell.primeLogMass + cell.properPrimePowerMass := by
  rw [thm_vonMangoldtMass_support_restricts_to_primePowers,
    thm_primePower_partition_prime_vs_proper,
    Finset.sum_union (thm_primesInCell_disjoint_properPrimePowersInCell cell)]
  congr 1
  · unfold TCompositeTowerCell.primeLogMass
    apply Finset.sum_congr rfl
    intro p hp
    exact ArithmeticFunction.vonMangoldt_apply_prime
      (thm_primesInCell_member_isPrime hp)

/-- The Chebyshev increment across the already-constructed cell. -/
noncomputable def TCompositeTowerCell.psiIncrement
    (cell : TCompositeTowerCell) : ℝ :=
  Chebyshev.psi cell.right - Chebyshev.psi cell.left

/-- The `(left,right]` Chebyshev increment is exactly the local Von Mangoldt mass. -/
theorem thm_psiIncrement_eq_vonMangoldtMass (cell : TCompositeTowerCell) :
    cell.psiIncrement = cell.vonMangoldtMass := by
  have hFloor : Nat.floor cell.left ≤ Nat.floor cell.right :=
    Nat.floor_mono (le_of_lt (thm_compositeTowerCell_strictOrder cell))
  have hSubset :
      Finset.Ioc 0 (Nat.floor cell.left) ⊆
        Finset.Ioc 0 (Nat.floor cell.right) :=
    Finset.Ioc_subset_Ioc le_rfl hFloor
  rw [TCompositeTowerCell.psiIncrement, Chebyshev.psi,
    Chebyshev.psi, ← Finset.sum_sdiff_eq_sub hSubset,
    TCompositeTowerCell.vonMangoldtMass]
  apply Finset.sum_congr
  · ext n
    simp only [Finset.mem_sdiff, Finset.mem_Ioc]
    omega
  · intro _ _
    rfl

/-- The Chebyshev increment is nonnegative. -/
theorem thm_psiIncrement_nonneg (cell : TCompositeTowerCell) :
    0 ≤ cell.psiIncrement := by
  rw [thm_psiIncrement_eq_vonMangoldtMass]
  exact thm_vonMangoldtMass_nonneg cell

/-- The increment is prime-log mass plus the exact proper-power correction. -/
theorem thm_psiIncrement_eq_primeLogMass_add_properPrimePowerMass
    (cell : TCompositeTowerCell) :
    cell.psiIncrement = cell.primeLogMass + cell.properPrimePowerMass := by
  rw [thm_psiIncrement_eq_vonMangoldtMass,
    thm_vonMangoldtMass_split_primes_properPowers]

/-- With no proper prime powers, the increment reduces to prime-log mass. -/
theorem thm_psiIncrement_eq_primeLogMass_if_no_properPowers
    (cell : TCompositeTowerCell)
    (hNoProper : cell.properPrimePowersInCell = ∅) :
    cell.psiIncrement = cell.primeLogMass := by
  rw [thm_psiIncrement_eq_primeLogMass_add_properPrimePowerMass]
  have hMassZero : cell.properPrimePowerMass = 0 := by
    simp [TCompositeTowerCell.properPrimePowerMass, hNoProper]
  rw [hMassZero, add_zero]

/-- Count one and absence of proper powers give one uniquely weighted prime. -/
theorem thm_count_one_no_properPowers_gives_unique_prime_weight
    (cell : TCompositeTowerCell)
    (hCount : cell.primeCount = 1)
    (hNoProper : cell.properPrimePowersInCell = ∅) :
    ∃! p : ℕ,
      Nat.Prime p ∧ cell.left < (p : ℝ) ∧ (p : ℝ) ≤ cell.right ∧
        cell.psiIncrement = Real.log p := by
  obtain ⟨p, hp, hpUnique⟩ :=
    (thm_primeCount_one_iff_existsUnique_prime_in_cell cell).mp hCount
  have hpMem : p ∈ cell.primesInCell :=
    (thm_primesInCell_membership_iff cell p).mpr hp
  have hPrimes : cell.primesInCell = {p} := by
    ext q
    constructor
    · intro hq
      have hqp := hpUnique q ((thm_primesInCell_membership_iff cell q).mp hq)
      simp [hqp]
    · intro hq
      rw [Finset.mem_singleton] at hq
      subst q
      exact hpMem
  have hPsi : cell.psiIncrement = Real.log p := by
    rw [thm_psiIncrement_eq_primeLogMass_if_no_properPowers cell hNoProper,
      TCompositeTowerCell.primeLogMass, hPrimes]
    simp
  refine ⟨p, ⟨hp.1, hp.2.1, hp.2.2, hPsi⟩, ?_⟩
  intro q hq
  exact hpUnique q ⟨hq.1, hq.2.1, hq.2.2.1⟩

/-- A positive `psi` increment detects a prime-power occurrence, not necessarily a prime. -/
theorem thm_positive_psiIncrement_gives_primePower
    (cell : TCompositeTowerCell) (hPositive : 0 < cell.psiIncrement) :
    ∃ n : ℕ,
      IsPrimePow n ∧ cell.left < (n : ℝ) ∧ (n : ℝ) ≤ cell.right := by
  have hPositive' :
      0 < ∑ n ∈ cell.primePowersInCell,
        ArithmeticFunction.vonMangoldt n := by
    rw [← thm_vonMangoldtMass_support_restricts_to_primePowers,
      ← thm_psiIncrement_eq_vonMangoldtMass]
    exact hPositive
  have hNonempty : cell.primePowersInCell.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty] at hPositive'
    simp at hPositive'
  obtain ⟨n, hn⟩ := hNonempty
  exact ⟨n, (thm_primePowersInCell_membership_iff cell n).mp hn⟩

/-- Positive `psi`, together with exclusion of proper powers, detects a prime. -/
theorem thm_positive_psi_plus_no_properPowers_gives_prime
    (cell : TCompositeTowerCell)
    (hPositive : 0 < cell.psiIncrement)
    (hNoProper : cell.properPrimePowersInCell = ∅) :
    ∃ p : ℕ,
      Nat.Prime p ∧ cell.left < (p : ℝ) ∧ (p : ℝ) ≤ cell.right := by
  obtain ⟨n, hnPower, hnBounds⟩ :=
    thm_positive_psiIncrement_gives_primePower cell hPositive
  have hnPrime : Nat.Prime n := by
    by_contra hnNotPrime
    have hnProper : n ∈ cell.properPrimePowersInCell :=
      (thm_properPrimePowersInCell_membership_iff cell n).mpr
        ⟨hnPower, hnNotPrime, hnBounds⟩
    rw [hNoProper] at hnProper
    exact Finset.notMem_empty n hnProper
  exact ⟨n, hnPrime, hnBounds⟩

end RHV2Fresh
