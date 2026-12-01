import Bridge.StepQ

/-!
# E492 (côté premiers) : l'écart de corde de la somme, écrit exactement en noyau tente

La somme `primeError`, les poids `lambdaClass` sont de Alpöge avec Claude (paquet externe `GRH`, Apache 2.0).
Notre part, avec `F x = x·R(x) + x·log x/φ(M) + x·c` :

* R0 : identité par terme, `((b−x)(a/ν−1)⁺ + (x−a)(b/ν−1)⁺)/(b−a) − (x/ν−1)⁺ = K(ν)/ν` sur `a < ν < b`, `0` ailleurs ;
* R1 : l'écart de corde de `F` en `x` est la somme exacte `Σ λ(ν)·K(ν)/ν` sur `a < ν < b` ;
* R2 : à un entier `p`, le terme `ν = p` est la trace de la cassure, le reste est une somme à part ;
* R2' : ce reste est positif ou nul.

Ni `New.grh` ni `riemannHypothesis` ne sont appelés.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- Noyau tente de sommets `a`, `p`, `b` (valeur `0` en `a` et en `b`). -/
noncomputable def tentKernel (a p b t : ℝ) : ℝ :=
  if t ≤ p then (t - a) * (b - p) / (b - a) else (p - a) * (b - t) / (b - a)

/-- Le noyau tente est positif ou nul entre `a` et `b`. -/
theorem tentKernel_nonneg {a p b t : ℝ} (hap : a < p) (hpb : p < b) (hat : a < t) (htb : t < b) :
    0 ≤ tentKernel a p b t := by
  unfold tentKernel
  split_ifs with h
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- La valeur du noyau tente au sommet. -/
theorem tentKernel_at_peak (a p b : ℝ) : tentKernel a p b p = (p - a) * (b - p) / (b - a) := by
  unfold tentKernel
  rw [if_pos le_rfl]

/-- **R0.** Identité par terme : la combinaison de corde des trois rampes est le noyau tente sur `a < ν < b`. -/
theorem chord_term_eq_tent (ν : ℕ) (hν : 1 ≤ ν) {a x b : ℝ} (ha : 0 < a) (hax : a < x) (hxb : x < b) :
    ((b - x) * (a / ν - 1)⁺ + (x - a) * (b / ν - 1)⁺) / (b - a) - (x / ν - 1)⁺ =
      if a < ν ∧ (ν : ℝ) < b then tentKernel a x b ν / ν else 0 := by
  have hn1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hn0 : (0 : ℝ) < ν := by linarith
  have hnne : (ν : ℝ) ≠ 0 := hn0.ne'
  have hba : 0 < b - a := by linarith
  have hbane : b - a ≠ 0 := hba.ne'
  have pp : ∀ t : ℝ, 0 ≤ t → t⁺ = t := fun t ht => by
    rw [posPart_real_eq]; exact sup_eq_left.2 ht
  have pn : ∀ t : ℝ, t ≤ 0 → t⁺ = 0 := fun t ht => by
    rw [posPart_real_eq]; exact sup_eq_right.2 ht
  by_cases h1 : (ν : ℝ) ≤ a
  · have e1 : 0 ≤ a / ν - 1 := by
      have := (one_le_div hn0).2 h1; linarith
    have e2 : 0 ≤ b / ν - 1 := by
      have := (one_le_div hn0).2 (by linarith : (ν : ℝ) ≤ b); linarith
    have e3 : 0 ≤ x / ν - 1 := by
      have := (one_le_div hn0).2 (by linarith : (ν : ℝ) ≤ x); linarith
    have hc : ¬ (a < (ν : ℝ) ∧ (ν : ℝ) < b) := fun h => by linarith [h.1]
    rw [pp _ e1, pp _ e2, pp _ e3, if_neg hc]
    first | (field_simp; ring) | field_simp
  by_cases h2 : b ≤ (ν : ℝ)
  · have e1 : a / ν - 1 ≤ 0 := by
      have := (div_le_one hn0).2 (by linarith : a ≤ (ν : ℝ)); linarith
    have e2 : b / ν - 1 ≤ 0 := by
      have := (div_le_one hn0).2 h2; linarith
    have e3 : x / ν - 1 ≤ 0 := by
      have := (div_le_one hn0).2 (by linarith : x ≤ (ν : ℝ)); linarith
    have hc : ¬ (a < (ν : ℝ) ∧ (ν : ℝ) < b) := fun h => by linarith [h.2]
    rw [pn _ e1, pn _ e2, pn _ e3, if_neg hc]
    simp
  push_neg at h1 h2
  have hc : a < (ν : ℝ) ∧ (ν : ℝ) < b := ⟨h1, h2⟩
  have e1 : a / ν - 1 ≤ 0 := by
    have := (div_le_one hn0).2 h1.le; linarith
  have e2 : 0 ≤ b / ν - 1 := by
    have := (one_le_div hn0).2 h2.le; linarith
  rw [pn _ e1, pp _ e2, if_pos hc]
  by_cases h3 : (ν : ℝ) ≤ x
  · have e3 : 0 ≤ x / ν - 1 := by
      have := (one_le_div hn0).2 h3; linarith
    rw [pp _ e3]
    unfold tentKernel
    rw [if_pos h3]
    first | (field_simp; ring) | field_simp
  · push_neg at h3
    have e3 : x / ν - 1 ≤ 0 := by
      have := (div_le_one hn0).2 h3.le; linarith
    rw [pn _ e3]
    unfold tentKernel
    rw [if_neg (not_le.2 h3)]
    first | (field_simp; ring) | field_simp

/-- **R1.** Écart de corde de la somme `F` : somme exacte `Σ_{a<ν<b} λ(ν)·K(ν)/ν`. Égalité, pas inégalité. -/
theorem chord_gap_eq_tent_sum (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (A : ℕ) {a x b : ℝ}
    (ha : 0 < a) (hax : a < x) (hxb : x < b) (hbA : b ≤ A) :
    ((b - x) * (a * primeError d M a + a * Real.log a / (Nat.totient M : ℝ) + a * (logDerivMean d M 1).re) +
        (x - a) * (b * primeError d M b + b * Real.log b / (Nat.totient M : ℝ) +
          b * (logDerivMean d M 1).re)) / (b - a) -
      (x * primeError d M x + x * Real.log x / (Nat.totient M : ℝ) + x * (logDerivMean d M 1).re) =
    ∑ ν ∈ (Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b),
      lambdaClass d M ν * (tentKernel a x b ν / ν) := by
  have hx0 : 0 < x := ha.trans hax
  have hb0 : 0 < b := hx0.trans hxb
  have hba : 0 < b - a := by linarith
  have ea := primeErrorHat_eq_sum d M A ha (by linarith : a ≤ (A : ℝ))
  have eb := primeErrorHat_eq_sum d M A hb0 hbA
  have ex := primeErrorHat_eq_sum d M A hx0 (by linarith : x ≤ (A : ℝ))
  rw [ea, eb, ex, Finset.sum_filter]
  calc ((b - x) * ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (a / ν - 1)⁺ +
        (x - a) * ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (b / ν - 1)⁺) / (b - a) -
        ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (x / ν - 1)⁺
      = (b - x) / (b - a) * ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (a / ν - 1)⁺ +
        (x - a) / (b - a) * ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (b / ν - 1)⁺ -
        ∑ ν ∈ Icc 1 A, lambdaClass d M ν * (x / ν - 1)⁺ := by ring
    _ = ∑ ν ∈ Icc 1 A, lambdaClass d M ν *
        (((b - x) * (a / ν - 1)⁺ + (x - a) * (b / ν - 1)⁺) / (b - a) - (x / ν - 1)⁺) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ν _
      ring
    _ = ∑ ν ∈ Icc 1 A, if a < ν ∧ (ν : ℝ) < b then lambdaClass d M ν * (tentKernel a x b ν / ν) else 0 := by
      apply Finset.sum_congr rfl
      intro ν hν
      rw [chord_term_eq_tent ν (Finset.mem_Icc.1 hν).1 ha hax hxb]
      split_ifs <;> simp

/-- **R2.** À un entier `p` entre `a` et `b`, l'écart de corde est la trace de la cassure `λ(p)/p·(p−a)(b−p)/(b−a)`
plus la somme des autres termes. -/
theorem chord_gap_eq_break_trace_add (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (A : ℕ) (p : ℕ) {a b : ℝ}
    (ha : 0 < a) (hap : a < p) (hpb : (p : ℝ) < b) (hbA : b ≤ A) :
    ((b - p) * (a * primeError d M a + a * Real.log a / (Nat.totient M : ℝ) + a * (logDerivMean d M 1).re) +
        (p - a) * (b * primeError d M b + b * Real.log b / (Nat.totient M : ℝ) +
          b * (logDerivMean d M 1).re)) / (b - a) -
      ((p : ℝ) * primeError d M p + (p : ℝ) * Real.log p / (Nat.totient M : ℝ) +
        (p : ℝ) * (logDerivMean d M 1).re) =
    lambdaClass d M p / p * ((p - a) * (b - p) / (b - a)) +
      ∑ ν ∈ ((Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b)).erase p,
        lambdaClass d M ν * (tentKernel a p b ν / ν) := by
  have hp0 : (0 : ℝ) < p := ha.trans hap
  have hp1 : 1 ≤ p := Nat.cast_pos.1 hp0
  have hpA : p ≤ A := by
    have : (p : ℝ) ≤ A := by linarith
    exact_mod_cast this
  have hpS : p ∈ (Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp1, hpA⟩, hap, hpb⟩
  have h : lambdaClass d M p * (tentKernel a p b p / p) +
      ∑ ν ∈ ((Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b)).erase p,
        lambdaClass d M ν * (tentKernel a p b ν / ν) =
      ∑ ν ∈ (Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b),
        lambdaClass d M ν * (tentKernel a p b ν / ν) :=
    Finset.add_sum_erase _ (fun ν : ℕ ↦ lambdaClass d M ν * (tentKernel a p b ν / ν)) hpS
  rw [chord_gap_eq_tent_sum d M A ha hap hpb hbA, ← h, tentKernel_at_peak]
  ring

/-- **R2'.** La somme des autres termes est positive ou nulle. -/
theorem tent_sum_erase_nonneg (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (A : ℕ) (p : ℕ) {a b : ℝ}
    (hap : a < p) (hpb : (p : ℝ) < b) :
    0 ≤ ∑ ν ∈ ((Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b)).erase p,
      lambdaClass d M ν * (tentKernel a p b ν / ν) := by
  apply Finset.sum_nonneg
  intro ν hν
  have hνS := Finset.mem_filter.1 (Finset.mem_of_mem_erase hν)
  exact mul_nonneg (lambdaClass_nonneg_and_abs_le d M ν).1
    (div_nonneg (tentKernel_nonneg hap hpb hνS.2.1 hνS.2.2) (Nat.cast_nonneg ν))

end RHClosure

assert_avoids RHClosure.chord_term_eq_tent : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.chord_gap_eq_tent_sum : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.chord_gap_eq_break_trace_add : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.tent_sum_erase_nonneg : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.chord_term_eq_tent : RHClosure.classCeiling eventually_primeError_le_rpow entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.chord_gap_eq_tent_sum : RHClosure.classCeiling eventually_primeError_le_rpow entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.chord_gap_eq_break_trace_add : RHClosure.classCeiling eventually_primeError_le_rpow entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.tent_sum_erase_nonneg : RHClosure.classCeiling eventually_primeError_le_rpow entireL_ne_zero_of_primeError_le
#print axioms RHClosure.chord_term_eq_tent
#print axioms RHClosure.chord_gap_eq_tent_sum
#print axioms RHClosure.chord_gap_eq_break_trace_add
#print axioms RHClosure.tent_sum_erase_nonneg
