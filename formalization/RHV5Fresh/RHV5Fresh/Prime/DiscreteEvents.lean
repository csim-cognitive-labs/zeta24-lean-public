/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Arithmetic components of EVENT-MIN, EVENT-SUM and EVENT-ORIGIN.
These objects do not assert a correspondence with zeros or Tower contacts.
Oriented increments live in ℤ so subtraction also handles reverse traversal.
-/
namespace RHV5Fresh

structure PrimeGrammarEvent where
  initial : ℕ
  terminal : ℕ
  initial_prime : Nat.Prime initial
  terminal_prime : Nat.Prime terminal
  distinct : initial ≠ terminal

def primeEventSize (e : PrimeGrammarEvent) : ℕ :=
  e.terminal - e.initial + (e.initial - e.terminal)

theorem thm_primeEventSize_eq_abs (e : PrimeGrammarEvent) :
    (primeEventSize e : ℤ) = |(e.terminal : ℤ) - e.initial| := by
  unfold primeEventSize
  rcases le_total e.initial e.terminal with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h,
      abs_of_nonneg (by omega)]
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h,
      abs_of_nonpos (by omega)]
    omega

theorem thm_primeEventSize_ge_one (e : PrimeGrammarEvent) :
    1 ≤ primeEventSize e := by
  have := e.distinct
  unfold primeEventSize
  omega

def firstPrimeEvent : PrimeGrammarEvent :=
  ⟨2, 3, by norm_num, by norm_num, by decide⟩

theorem thm_firstPrimeEvent_two_three :
    primeEventSize firstPrimeEvent = 1 := by decide

theorem thm_firstPrimeEvent_endpoints :
    firstPrimeEvent.initial = 2 ∧ firstPrimeEvent.terminal = 3 := ⟨rfl, rfl⟩

/-- The primality condition concerns positions only, with no zero adjacency. -/
abbrev PrimeHistoryPosition := {p : ℕ // Nat.Prime p}

def primeEventSum (p : ℕ → PrimeHistoryPosition) (r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range r, (((p (j + 1)).val : ℤ) - (p j).val)

theorem thm_primeEventSum_eq_terminal_sub_initial
    (p : ℕ → PrimeHistoryPosition) (r : ℕ) :
    primeEventSum p r = ((p r).val : ℤ) - (p 0).val := by
  induction r with
  | zero => simp [primeEventSum]
  | succ r ih =>
    unfold primeEventSum at *
    rw [Finset.sum_range_succ, ih]
    ring

theorem thm_primeEventSum_from_two_eq_terminal
    (p : ℕ → PrimeHistoryPosition) (r : ℕ) (hOrigin : (p 0).val = 2) :
    2 + primeEventSum p r = ((p r).val : ℤ) := by
  rw [thm_primeEventSum_eq_terminal_sub_initial, hOrigin]
  ring

/-- A nonzero net displacement requires a traversed nonzero increment. -/
theorem thm_primeEventSum_ne_zero_has_event
    (p : ℕ → PrimeHistoryPosition) (r : ℕ)
    (hBond : primeEventSum p r ≠ 0) :
    ∃ j < r, (p j).val ≠ (p (j + 1)).val := by
  by_contra h
  apply hBond
  unfold primeEventSum
  apply Finset.sum_eq_zero
  intro j hj
  have heq : (p j).val = (p (j + 1)).val := by
    by_contra hn
    exact h ⟨j, Finset.mem_range.mp hj, hn⟩
  rw [heq, sub_self]

theorem thm_primeEventSum_ne_zero_has_event_size_ge_one
    (p : ℕ → PrimeHistoryPosition) (r : ℕ)
    (hBond : primeEventSum p r ≠ 0) :
    ∃ j < r, ∃ e : PrimeGrammarEvent,
      e.initial = (p j).val ∧ e.terminal = (p (j + 1)).val ∧
        1 ≤ primeEventSize e := by
  obtain ⟨j, hj, hd⟩ := thm_primeEventSum_ne_zero_has_event p r hBond
  let e : PrimeGrammarEvent := ⟨(p j).val, (p (j + 1)).val,
    (p j).property, (p (j + 1)).property, hd⟩
  exact ⟨j, hj, e, rfl, rfl, thm_primeEventSize_ge_one e⟩

end RHV5Fresh
