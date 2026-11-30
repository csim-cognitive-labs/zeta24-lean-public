/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.PrimeLocalization

/-!
# RHV2 Fresh — the exact arithmetic consequence of T1

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md`, then `docs/RHV2_STRATEGIE_LEAN.md`.

Mathematical master §21 (T1) asserts `N_P(rho) = 1` on the terminal cell
`I_C = (C_-, C_+]` produced by the member's own Tower, and §12/§14 fix that
cell's exact logarithmic diameter at `m * pi / T` with `m >= 1`.

This module derives, from T1 alone, the exact arithmetic statement that T1
makes about the prime neighbourhood of `C3`.  It introduces no new object, no
selector and no hypothesis beyond T1 itself: the neighbours of `C3` are the
canonical predecessor and successor of §21.

The consequence is a **separation** statement: T1 forces the two canonical
neighbours of `C3` to be pushed strictly outside a multiplicative window whose
width is fixed by the member's height alone.

    log P^+  -  log P^-  >  m * pi / T  >=  pi / T .

This is the exact arithmetic price of T1.  It is stated here so that T1 can be
confronted with the canonical prime sequence rather than assumed.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

variable {zZero : TUpperNonTrivialZetaZero}

/-- Under T1, a prime of the terminal cell is `C3` itself. -/
theorem thm_T1_prime_in_cell_eq_C3
    (state : TCanonicalTowerState zZero)
    (hT1 : PCanonicalTerminalPrimeCountOne state)
    {q : ℕ}
    (hq : Nat.Prime q)
    (hLeft : state.contactMinus < (q : ℝ))
    (hRight : (q : ℝ) ≤ state.contactPlus) :
    q = canonicalC3OfState state hT1 :=
  (Exists.choose_spec
    ((thm_canonicalTerminalPrimeCountOne_iff_existsUnique state).mp hT1)).2
    q ⟨hq, hLeft, hRight⟩

/-- Under T1, every prime strictly above `C3` is strictly above the right
contact: the successor is expelled from the cell. -/
theorem thm_T1_expels_primes_above_C3
    (state : TCanonicalTowerState zZero)
    (hT1 : PCanonicalTerminalPrimeCountOne state)
    {q : ℕ}
    (hq : Nat.Prime q)
    (hAbove : canonicalC3OfState state hT1 < q) :
    state.contactPlus < (q : ℝ) := by
  by_contra hLe
  push Not at hLe
  have hC3Left : state.contactMinus < (canonicalC3OfState state hT1 : ℝ) :=
    (canonicalC3OfState_spec state hT1).2.1
  have hqAbove : ((canonicalC3OfState state hT1 : ℕ) : ℝ) < (q : ℝ) := by
    exact_mod_cast hAbove
  have hLeft : state.contactMinus < (q : ℝ) := lt_trans hC3Left hqAbove
  have hEq := thm_T1_prime_in_cell_eq_C3 state hT1 hq hLeft hLe
  omega

/-- Under T1, every prime strictly below `C3` is at or below the left contact:
the predecessor is expelled from the cell. -/
theorem thm_T1_expels_primes_below_C3
    (state : TCanonicalTowerState zZero)
    (hT1 : PCanonicalTerminalPrimeCountOne state)
    {q : ℕ}
    (hq : Nat.Prime q)
    (hBelow : q < canonicalC3OfState state hT1) :
    (q : ℝ) ≤ state.contactMinus := by
  by_contra hGt
  push Not at hGt
  have hC3Right : ((canonicalC3OfState state hT1 : ℕ) : ℝ) ≤
      state.contactPlus :=
    (canonicalC3OfState_spec state hT1).2.2
  have hqBelow : (q : ℝ) < ((canonicalC3OfState state hT1 : ℕ) : ℝ) := by
    exact_mod_cast hBelow
  have hRight : (q : ℝ) ≤ state.contactPlus := le_of_lt (lt_of_lt_of_le hqBelow hC3Right)
  have hEq := thm_T1_prime_in_cell_eq_C3 state hT1 hq hGt hRight
  omega

/-- **Exact arithmetic price of T1.**

If `P^-` and `P^+` are any primes bracketing `C3` strictly, then T1 forces
their logarithmic separation to exceed the member's own cell diameter
`m * pi / T`.

The bound depends only on the member's height and span; no prime selects it. -/
theorem thm_T1_forces_neighbour_logSeparation
    (state : TCanonicalTowerState zZero)
    (hT1 : PCanonicalTerminalPrimeCountOne state)
    {pMinus pPlus : ℕ}
    (hMinusPrime : Nat.Prime pMinus)
    (hPlusPrime : Nat.Prime pPlus)
    (hMinusBelow : pMinus < canonicalC3OfState state hT1)
    (hPlusAbove : canonicalC3OfState state hT1 < pPlus) :
    (state.span : ℝ) * Real.pi / rZeroHeight zZero.1 <
      Real.log (pPlus : ℝ) - Real.log (pMinus : ℝ) := by
  have hLeftPos : 0 < state.contactMinus :=
    thm_compositeTowerCell_left_positive state.terminalCell
  have hMinusPos : (0 : ℝ) < (pMinus : ℝ) := by
    exact_mod_cast hMinusPrime.pos
  have hMinusLe : (pMinus : ℝ) ≤ state.contactMinus :=
    thm_T1_expels_primes_below_C3 state hT1 hMinusPrime hMinusBelow
  have hPlusGt : state.contactPlus < (pPlus : ℝ) :=
    thm_T1_expels_primes_above_C3 state hT1 hPlusPrime hPlusAbove
  have hRightPos : 0 < state.contactPlus :=
    thm_compositeTowerCell_right_positive state.terminalCell
  have hLogMinus : Real.log (pMinus : ℝ) ≤ Real.log state.contactMinus :=
    Real.log_le_log hMinusPos hMinusLe
  have hLogPlus : Real.log state.contactPlus < Real.log (pPlus : ℝ) :=
    Real.log_lt_log hRightPos hPlusGt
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
  linarith

/-- Weakest span-free form: T1 forces every bracketing prime pair to be
separated by more than `pi / T` in logarithmic coordinate. -/
theorem thm_T1_forces_neighbour_logSeparation_pi_over_height
    (state : TCanonicalTowerState zZero)
    (hT1 : PCanonicalTerminalPrimeCountOne state)
    {pMinus pPlus : ℕ}
    (hMinusPrime : Nat.Prime pMinus)
    (hPlusPrime : Nat.Prime pPlus)
    (hMinusBelow : pMinus < canonicalC3OfState state hT1)
    (hPlusAbove : canonicalC3OfState state hT1 < pPlus) :
    Real.pi / rZeroHeight zZero.1 <
      Real.log (pPlus : ℝ) - Real.log (pMinus : ℝ) := by
  have hHeight : 0 < rZeroHeight zZero.1 := thm_towerHeight_positive zZero
  have hSpan : (1 : ℝ) ≤ (state.span : ℝ) := by
    exact_mod_cast state.span_pos
  have hMain :=
    thm_T1_forces_neighbour_logSeparation state hT1
      hMinusPrime hPlusPrime hMinusBelow hPlusAbove
  have hMono :
      Real.pi / rZeroHeight zZero.1 ≤
        (state.span : ℝ) * Real.pi / rZeroHeight zZero.1 := by
    have hNum : Real.pi ≤ (state.span : ℝ) * Real.pi := by
      nlinarith [Real.pi_pos]
    exact div_le_div_of_nonneg_right hNum hHeight.le
  linarith

/-! Surface audit. -/

#check thm_T1_expels_primes_above_C3
#check thm_T1_expels_primes_below_C3
#check thm_T1_forces_neighbour_logSeparation
#check thm_T1_forces_neighbour_logSeparation_pi_over_height

end RHV2Fresh
