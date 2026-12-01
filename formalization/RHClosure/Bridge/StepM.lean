import Bridge.StepL

/-!
# E487, module L3 : le niveau un et la somme tordue

Au niveau 1 les poids sont `Λ(ν)(1 − (ν/d))` : notre somme sur tous les premiers moins sa tordue par le
symbole de Legendre. La fenêtre `[t, t²]` et le lemme de fenêtre sont ceux d'Alpöge avec Claude ; aucune
hypothèse sur les zéros.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- Modulus one: every natural number is in the class `1`. -/
theorem residueClass_modulus_one (k : ℕ) :
    ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 1) k = ArithmeticFunction.vonMangoldt k :=
  Set.indicator_of_mem (show k ∈ {n : ℕ | (n : ZMod 1) = 1} from Subsingleton.elim _ _) _

/-- Helper, form with `chiK`. -/
theorem lambdaClass_level_one_chiK (d : ℕ) [Fact d.Prime] (k : ℕ) :
    lambdaClass d 1 k = ArithmeticFunction.vonMangoldt k * (1 - (chiK d k : ℝ)) := by
  unfold lambdaClass
  rw [residueClass_modulus_one]

/-- **L3a.** -/
theorem lambdaClass_level_one (d : ℕ) [Fact d.Prime] (k : ℕ) :
    lambdaClass d 1 k = ArithmeticFunction.vonMangoldt k * (1 - (legendreSym d k : ℝ)) := by
  rw [lambdaClass_level_one_chiK, chiK_eq_legendreSym]

/-- **L3b.** -/
theorem twisted_sum_window_at_meetings :
    ∀ᶠ n : ℕ in atTop, ∃ u ∈ Set.Icc (alpogeT n) (alpogeT n ^ 2),
      ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊,
          ArithmeticFunction.vonMangoldt k * (1 - (legendreSym 7 k : ℝ)) * (Real.exp u / k - 1)
        ≤ Real.exp u * (u + (logDerivMean 7 1 1).re) + Real.exp u * Real.exp (-alpogeT n) := by
  filter_upwards [alpoge_window_level_one_at_meetings] with n hn
  obtain ⟨u, hu, h⟩ := hn
  refine ⟨u, hu, ?_⟩
  have hx : 0 < Real.exp u := Real.exp_pos u
  have e := classSum_eq 7 1 hx
  simp only [primeError, Real.log_exp, Nat.totient_one, Nat.cast_one, div_one] at h
  have h2 := mul_le_mul_of_nonneg_left (show lambdaSum 7 1 0 (Real.exp u) - lambdaSum 7 1 1 (Real.exp u) ≤
      u + (logDerivMean 7 1 1).re + Real.exp (-alpogeT n) by linarith) hx.le
  have e2 : ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊,
      ArithmeticFunction.vonMangoldt k * (1 - (legendreSym 7 k : ℝ)) * (Real.exp u / k - 1) =
      ∑ k ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, lambdaClass 7 1 k * (Real.exp u / k - 1) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [lambdaClass_level_one]
  rw [e2, ← e]
  linarith

end RHClosure

assert_avoids RHClosure.lambdaClass_level_one : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.twisted_sum_window_at_meetings : New.grh riemannHypothesis RiemannHypothesis
#print axioms RHClosure.lambdaClass_level_one
#print axioms RHClosure.twisted_sum_window_at_meetings
