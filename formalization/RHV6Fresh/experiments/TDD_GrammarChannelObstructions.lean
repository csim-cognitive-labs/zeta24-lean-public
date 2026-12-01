/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.PrimeTransitionDecomposition

/-! Additive audit of the four-transition proposal. These algebraic witnesses are
not alternative prime sequences or zeta zeros. No RH premise is introduced. -/
namespace RHV6Fresh.GrammarChannelAudit

/-- Same canonical transition type as `transitionSum`. -/
abbrev Transition := Bool × Bool

def common (v : Transition → ℝ) : ℝ :=
  v (true,true) + v (true,false) + v (false,true) + v (false,false)
def sourceDifference (v : Transition → ℝ) : ℝ :=
  v (true,true) + v (true,false) - v (false,true) - v (false,false)
def targetDifference (v : Transition → ℝ) : ℝ :=
  v (true,true) - v (true,false) + v (false,true) - v (false,false)
def correlation (v : Transition → ℝ) : ℝ :=
  v (true,true) - v (true,false) - v (false,true) + v (false,false)

theorem four_transition_types : Fintype.card Transition = 4 := by decide

/-- Three differential coordinates do not determine the common coordinate.
This is a linear-algebra statement, not arithmetic independence. -/
theorem common_shift (v : Transition → ℝ) (c : ℝ) :
    common (fun t => v t + c) = common v + 4*c ∧
    sourceDifference (fun t => v t + c) = sourceDifference v ∧
    targetDifference (fun t => v t + c) = targetDifference v ∧
    correlation (fun t => v t + c) = correlation v := by
  unfold common sourceDifference targetDifference correlation
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Even positive masses with all three differences zero have unbounded total. -/
theorem positive_common_unbounded (B : ℝ) :
    ∃ v : Transition → ℝ, (∀ t, 0 ≤ v t) ∧
      sourceDifference v = 0 ∧ targetDifference v = 0 ∧
      correlation v = 0 ∧ B < common v := by
  refine ⟨fun _ => |B| + 1, fun _ => by positivity, ?_, ?_, ?_, ?_⟩
  · simp [sourceDifference]
  · simp [targetDifference]
  · simp [correlation]
  · simp only [common]
    have := le_abs_self B
    have := abs_nonneg B
    linarith

/-- The existing arithmetic identity retains the actual Mangoldt weights. -/
theorem authentic_common_mass (N : ℕ) :
    primePart N = boundaryPart N + ∑ t : Transition, transitionSum N t :=
  primePart_four_transitions N

/-- Summation by parts: a weighted coboundary carries an interior term.
Valid for every length, not a finite experimental assertion. -/
theorem weighted_coboundary (s w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, w i * (s (i+1) - s i)) =
      w n * s n - w 0 * s 0 -
        ∑ i ∈ Finset.range n, (w (i+1) - w i) * s (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    rw [ih]
    ring

/-- Monotonicity and an initial zero allow a permanent later defect. -/
theorem monotone_defect_countermodel :
    ∃ W : ℕ → ℕ, Monotone W ∧ W 0 = 0 ∧ W 1 = 1 := by
  refine ⟨fun n => min n 1, ?_, by decide, by decide⟩
  intro a b hab
  exact min_le_min_right 1 hab

/-- A genuine infinite criterion: cofinal subunit bounds kill an integer defect.
The cofinal bound itself is NOT established for the zeta counter. -/
theorem cofinal_subunit_defect (W : ℝ → ℕ) (hmono : Monotone W)
    (hsmall : ∀ T, ∃ U, T ≤ U ∧ W U < 1) : ∀ T, W T = 0 := by
  intro T
  obtain ⟨U, hTU, hU⟩ := hsmall T
  have := hmono hTU
  omega

#print axioms four_transition_types
#print axioms common_shift
#print axioms positive_common_unbounded
#print axioms authentic_common_mass
#print axioms weighted_coboundary
#print axioms monotone_defect_countermodel
#print axioms cofinal_subunit_defect
end RHV6Fresh.GrammarChannelAudit
