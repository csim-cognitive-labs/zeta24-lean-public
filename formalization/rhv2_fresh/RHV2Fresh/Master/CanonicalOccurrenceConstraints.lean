/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.T1ArithmeticConsequence
import Mathlib.NumberTheory.Bertrand

/-!
# RHV2 Fresh — exact constraints that T1 imposes on the canonical occurrence

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, then `docs/RHV2_STRATEGIE_LEAN.md`.

Mathematical master §12 posits an entry incidence `kappa(rho)` and a positive
span `m(rho)` without giving a defining equation.  Before any candidate
architecture for that occurrence can be implemented, one must know what T1
actually demands of it (§13 of the mission: confront the produced cell with T1).

This module derives those demands **exactly**, in the kernel:

* no asymptotics;
* no prime-number-theorem input;
* no rank alignment between zeros and primes;
* no numerical evidence.

Everything below is a theorem about an arbitrary `TCanonicalTowerState`
together with T1 on that state.  Nothing here selects a Tower, an address or a
span, and no prime is used as an input to the geometry.

The two constraints are:

    T1                       ->  2 <= C_+                      (the cell reaches
                                                                the primes)
    T1  and  1 <= C_-        ->  m * pi / T  <  2 * log 2      (the cell cannot
                                                                be too wide)

The second is the exact, Bertrand-based form of the informal statement "a wide
multiplicative cell cannot isolate a single prime".  It replaces the asymptotic
argument of the first Opus appendix, which was retracted.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

variable {zZero : TUpperNonTrivialZetaZero}

/-! ## 1. T1 forces the cell to reach the primes -/

/-- Under T1 the right contact is at least `2`: the unique prime of the cell is
a prime, hence at least `2`, and it is bounded by `C_+`. -/
theorem thm_T1_forces_contactPlus_ge_two
    (state : TCanonicalTowerState zZero)
    (hT1 : PCanonicalTerminalPrimeCountOne state) :
    (2 : ℝ) ≤ state.contactPlus := by
  have hSpec := canonicalC3OfState_spec state hT1
  have hTwoLe : (2 : ℕ) ≤ canonicalC3OfState state hT1 := hSpec.1.two_le
  have hTwoLeReal : (2 : ℝ) ≤ ((canonicalC3OfState state hT1 : ℕ) : ℝ) := by
    exact_mod_cast hTwoLe
  exact le_trans hTwoLeReal hSpec.2.2

/-! ## 2. Two Bertrand steps forbid a cell of ratio 4

If the cell starts at or above `1` and its multiplicative ratio reaches `4`,
Bertrand's postulate produces two distinct primes inside it, so the count
cannot be `1`. -/

/-- Explicit two-prime witness inside a cell of ratio at least `4`. -/
theorem thm_ratio_four_cell_contains_two_primes
    {rLeft rRight : ℝ}
    (hOne : 1 ≤ rLeft)
    (hRatio : 4 * rLeft ≤ rRight) :
    ∃ p q : ℕ,
      Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧
        rLeft < (p : ℝ) ∧ (q : ℝ) ≤ rRight := by
  have hLeftNonneg : (0 : ℝ) ≤ rLeft := le_trans zero_le_one hOne
  set n : ℕ := ⌊rLeft⌋₊ with hn
  have hFloorLe : (n : ℝ) ≤ rLeft := Nat.floor_le hLeftNonneg
  have hLtFloorSucc : rLeft < (n : ℝ) + 1 := by
    simpa using Nat.lt_floor_add_one rLeft
  have hnPos : 0 < n := Nat.floor_pos.mpr hOne
  have hnNe : n ≠ 0 := hnPos.ne'
  obtain ⟨p, hpPrime, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n hnNe
  have hpNe : p ≠ 0 := hpPrime.pos.ne'
  obtain ⟨q, hqPrime, hpq, hq2p⟩ := Nat.exists_prime_lt_and_le_two_mul p hpNe
  refine ⟨p, q, hpPrime, hqPrime, hpq, ?_, ?_⟩
  · -- `rLeft < n + 1 <= p`
    have hSucc : (n : ℝ) + 1 ≤ (p : ℝ) := by
      have : n + 1 ≤ p := hnp
      exact_mod_cast this
    linarith
  · -- `q <= 2p <= 4n <= 4*rLeft <= rRight`
    have hpReal : (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hp2n
    have hqReal : (q : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hq2p
    have hFour : (q : ℝ) ≤ 4 * (n : ℝ) := by linarith
    have hFourLeft : 4 * (n : ℝ) ≤ 4 * rLeft := by linarith
    linarith

/-- **Exact width constraint.**  If the canonical cell starts at or above `1`,
T1 forces its logarithmic diameter to be strictly below `2 log 2`.

Equivalently `m * pi / T < 2 * log 2`, i.e. the canonical span satisfies
`m < (2 log 2 / pi) * T`.  This is the exact statement replacing the retracted
asymptotic argument: it uses only Bertrand's postulate. -/
theorem thm_T1_forces_logDiameter_lt_two_log_two
    (state : TCanonicalTowerState zZero)
    (hT1 : PCanonicalTerminalPrimeCountOne state)
    (hOne : 1 ≤ state.contactMinus) :
    (state.span : ℝ) * Real.pi / rZeroHeight zZero.1 < 2 * Real.log 2 := by
  by_contra hWide
  push Not at hWide
  -- the logarithmic diameter is exactly `m * pi / T`
  have hLeftPos : 0 < state.contactMinus :=
    thm_compositeTowerCell_left_positive state.terminalCell
  have hRightPos : 0 < state.contactPlus :=
    thm_compositeTowerCell_right_positive state.terminalCell
  have hDiameter :
      Real.log state.contactPlus - Real.log state.contactMinus =
        (state.span : ℝ) * Real.pi / rZeroHeight zZero.1 := by
    have hCellRightPos : 0 < state.terminalCell.right :=
      thm_compositeTowerCell_right_positive state.terminalCell
    have hCellLeftPos : 0 < state.terminalCell.left :=
      thm_compositeTowerCell_left_positive state.terminalCell
    have hCell := state.logDiameter_eq_span_pi_over_height
    rw [TCompositeTowerCell.logDiameter,
      Real.log_div hCellRightPos.ne' hCellLeftPos.ne'] at hCell
    exact hCell
  -- hence `C_+ >= 4 * C_-`
  have hLogFour : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hLogLe :
      Real.log (4 * state.contactMinus) ≤ Real.log state.contactPlus := by
    rw [Real.log_mul (by norm_num) hLeftPos.ne', hLogFour]
    linarith
  have hFourLe : 4 * state.contactMinus ≤ state.contactPlus := by
    have hFourPos : 0 < 4 * state.contactMinus := by linarith
    exact (Real.log_le_log_iff hFourPos hRightPos).mp hLogLe
  -- Bertrand twice: two distinct primes in the cell
  obtain ⟨p, q, hpPrime, hqPrime, hpq, hpLeft, hqRight⟩ :=
    thm_ratio_four_cell_contains_two_primes hOne hFourLe
  have hpqReal : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  have hpRight : (p : ℝ) ≤ state.contactPlus := le_of_lt (lt_of_lt_of_le hpqReal hqRight)
  have hqLeft : state.contactMinus < (q : ℝ) := lt_trans hpLeft hpqReal
  have hpEq := thm_T1_prime_in_cell_eq_C3 state hT1 hpPrime hpLeft hpRight
  have hqEq := thm_T1_prime_in_cell_eq_C3 state hT1 hqPrime hqLeft hqRight
  omega

/-- Span form of the same constraint: T1 bounds the canonical span by the
member's own height. -/
theorem thm_T1_forces_span_lt_height_bound
    (state : TCanonicalTowerState zZero)
    (hT1 : PCanonicalTerminalPrimeCountOne state)
    (hOne : 1 ≤ state.contactMinus) :
    (state.span : ℝ) <
      2 * Real.log 2 * rZeroHeight zZero.1 / Real.pi := by
  have hHeight : 0 < rZeroHeight zZero.1 := thm_towerHeight_positive zZero
  have hPi : 0 < Real.pi := Real.pi_pos
  have hMain := thm_T1_forces_logDiameter_lt_two_log_two state hT1 hOne
  rw [div_lt_iff₀ hHeight] at hMain
  rw [lt_div_iff₀ hPi]
  nlinarith [hMain]

/-! ## 3. Consequence for candidate architectures

Together with `Master/PrimeLocalization.lean`'s
`subPrimeAuditReadout_primeCount_eq_zero`, the two constraints delimit every
admissible zero-only rule for `kappa, m`:

* the rule must place `C_+` at or above `2` — a rule anchoring the cell just
  above `1` (for instance "the first incidence with `x_k >= 1`") is refuted for
  every member of height `T > pi / log 2`;
* the rule must keep the logarithmic diameter below `2 log 2` whenever the cell
  starts at or above `1`.

Neither constraint determines `kappa` or `m`.  They are necessary conditions,
recorded so that a candidate occurrence can be tested against T1 before being
adopted. -/

/-- A canonical state whose cell lies entirely below `2` violates T1.  This is
the exact obstruction to any "anchor the Tower at its first incidence above 1"
rule. -/
theorem thm_cellBelowTwo_contradicts_T1
    (state : TCanonicalTowerState zZero)
    (hSmall : state.contactPlus < 2) :
    ¬ PCanonicalTerminalPrimeCountOne state := by
  intro hT1
  have hTwo := thm_T1_forces_contactPlus_ge_two state hT1
  linarith

/-! Surface audit. -/

#check thm_T1_forces_contactPlus_ge_two
#check thm_ratio_four_cell_contains_two_primes
#check thm_T1_forces_logDiameter_lt_two_log_two
#check thm_T1_forces_span_lt_height_bound
#check thm_cellBelowTwo_contradicts_T1

end RHV2Fresh
