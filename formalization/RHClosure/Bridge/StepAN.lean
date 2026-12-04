import Bridge.StepAG

/-!
# E500 (AN) : le dernier point de poids avant un témoin de dépassement, et l'inégalité signée sur la pente sortante

Les définitions `lambdaClass`, `lambdaSum`, `primeError` sont de Levent Alpöge avec Claude (paquet externe GRH,
Apache 2.0). Aucun zéro, aucun porteur : énoncés sur la somme filtrée seule.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **AN1.** S'il existe un point de poids dans `[1, x]`, il existe un dernier point de poids `p ≤ x` : aucun poids
sur les entiers de `]p, x]`. -/
theorem exists_last_weight_point (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {x : ℝ}
    (h : ∃ ν : ℕ, 1 ≤ ν ∧ (ν : ℝ) ≤ x ∧ lambdaClass d M ν ≠ 0) :
    ∃ p : ℕ, 1 ≤ p ∧ (p : ℝ) ≤ x ∧ lambdaClass d M p ≠ 0 ∧
      ∀ ν : ℕ, (p : ℝ) < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0 := by
  classical
  obtain ⟨ν₀, h1, h2, h3⟩ := h
  have hx : 0 ≤ x := le_trans (Nat.cast_nonneg ν₀) h2
  set S : Finset ℕ := (Icc 1 ⌊x⌋₊).filter (fun ν ↦ lambdaClass d M ν ≠ 0) with hS
  have hmem0 : ν₀ ∈ S := by
    rw [hS, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h1, (Nat.le_floor_iff hx).2 h2⟩, h3⟩
  have hne : S.Nonempty := ⟨ν₀, hmem0⟩
  have hmx : S.max' hne ∈ S := Finset.max'_mem S hne
  have hmx' : S.max' hne ∈ (Icc 1 ⌊x⌋₊).filter (fun ν ↦ lambdaClass d M ν ≠ 0) := hmx
  rw [Finset.mem_filter, Finset.mem_Icc] at hmx'
  refine ⟨S.max' hne, hmx'.1.1, (Nat.le_floor_iff hx).1 hmx'.1.2, hmx'.2, ?_⟩
  intro ν hlt hle
  by_contra hc
  have hν1 : 1 ≤ ν := by
    have : (0 : ℝ) < ν := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
    exact_mod_cast this
  have hmem : ν ∈ S := by
    rw [hS, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hν1, (Nat.le_floor_iff hx).2 hle⟩, hc⟩
  have hle' : ν ≤ S.max' hne := Finset.le_max' S ν hmem
  have : (ν : ℝ) ≤ (S.max' hne : ℕ) := by exact_mod_cast hle'
  linarith

/-- **AN2.** Un point de poids est une puissance de premier congrue à `1` modulo `M` (forme de Mathlib :
`(p : ZMod M) = 1`, ensemble `{n | (n : ZMod M) = 1}` de `residueClass`). -/
theorem weight_point_shape (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {p : ℕ}
    (h : lambdaClass d M p ≠ 0) : IsPrimePow p ∧ (p : ZMod M) = 1 := by
  have h1 : @ArithmeticFunction.vonMangoldt.residueClass M 1 p ≠ 0 := left_ne_zero_of_mul h
  by_cases hm : (p : ZMod M) = 1
  · refine ⟨ArithmeticFunction.vonMangoldt_ne_zero_iff.1 ?_, hm⟩
    intro h0
    apply h1
    simp [ArithmeticFunction.vonMangoldt.residueClass, hm, h0]
  · exfalso
    apply h1
    simp [ArithmeticFunction.vonMangoldt.residueClass, hm]

/-- **AN3.** Inégalité signée sur la pente sortante : un plafond `C₀ p^θ` en `p` et un dépassement `C x^θ` en `x`
donnent `C x^θ − C₀ p^θ < (1 − p/x)(lambdaSum 1 p − 1/φ)`. -/
theorem outgoing_slope_signed_inequality (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M]
    {p x θ C C₀ : ℝ} (hp : 0 < p) (hpx : p ≤ x)
    (hvan : ∀ ν : ℕ, p < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0)
    (hceil : primeError d M p ≤ C₀ * p ^ θ) (hexc : C * x ^ θ < primeError d M x) :
    C * x ^ θ - C₀ * p ^ θ <
      (1 - p / x) * (lambdaSum d M 1 p - 1 / (Nat.totient M : ℝ)) := by
  have := excess_carried_by_junction d M hp hpx hvan hexc
  linarith

/-- **AN3b.** Même constante des deux côtés : `p < x` et la borne inférieure de la pente est `≤ 0` (ce n'est pas un
énoncé de positivité). -/
theorem outgoing_slope_lower_bound_same_constant (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M]
    {p x θ C : ℝ} (hp : 0 < p) (hpx : p ≤ x) (hθ : θ ≤ 0) (hC : 0 ≤ C)
    (hvan : ∀ ν : ℕ, p < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0)
    (hceil : primeError d M p ≤ C * p ^ θ) (hexc : C * x ^ θ < primeError d M x) :
    p < x ∧ -(C * (p ^ θ - x ^ θ)) <
      (1 - p / x) * (lambdaSum d M 1 p - 1 / (Nat.totient M : ℝ)) ∧
      0 ≤ C * (p ^ θ - x ^ θ) := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    have hpe : p = x := le_antisymm hpx (not_lt.1 hlt)
    subst hpe
    linarith
  · have := outgoing_slope_signed_inequality d M hp hpx hvan hceil hexc
    linarith
  · exact mul_nonneg hC (sub_nonneg.2 (Real.rpow_le_rpow_of_nonpos hp hpx hθ))

/-- **AN4a.** Sans aucun poids dans `[1, x]`, le reste est `−log x/φ − Re logDerivMean`. -/
theorem primeError_of_no_weight (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {x : ℝ} (hx : 0 < x)
    (hno : ∀ ν : ℕ, 1 ≤ ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0) :
    primeError d M x = - Real.log x / (Nat.totient M : ℝ) - (logDerivMean d M 1).re := by
  have hz : ∀ r : ℕ, ∑ k ∈ Icc 1 ⌊x⌋₊, lambdaClass d M k / (k : ℝ) * (k : ℝ) ^ r = 0 := by
    intro r
    refine Finset.sum_eq_zero (fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    rw [hno k hk.1 ((Nat.le_floor_iff hx.le).1 hk.2)]
    simp
  unfold primeError lambdaSum
  rw [hz 0, hz 1]
  ring

/-- **AN4b.** Pour `x ≥ exp(|Re logDerivMean| φ)` et `B ≥ 0`, tout dépassement `B < primeError x` possède un dernier
point de poids `p ≤ x`. -/
theorem excess_witness_has_last_weight_point (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {x B : ℝ}
    (hx1 : 1 ≤ x)
    (hxk : Real.exp (|(logDerivMean d M 1).re| * (Nat.totient M : ℝ)) ≤ x) (hB : 0 ≤ B)
    (hexc : B < primeError d M x) :
    ∃ p : ℕ, 1 ≤ p ∧ (p : ℝ) ≤ x ∧ lambdaClass d M p ≠ 0 ∧
      ∀ ν : ℕ, (p : ℝ) < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0 := by
  apply exists_last_weight_point d M
  by_contra hcon
  have hno : ∀ ν : ℕ, 1 ≤ ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0 := by
    intro ν h1 h2
    by_contra hne
    exact hcon ⟨ν, h1, h2, hne⟩
  have hx : 0 < x := by linarith
  have hφ : (0 : ℝ) < (Nat.totient M : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hR := primeError_of_no_weight d M hx hno
  have hlog : |(logDerivMean d M 1).re| * (Nat.totient M : ℝ) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx).2 hxk
  have hq : |(logDerivMean d M 1).re| ≤ Real.log x / (Nat.totient M : ℝ) :=
    (le_div_iff₀ hφ).2 hlog
  have hneg : - Real.log x / (Nat.totient M : ℝ) = -(Real.log x / (Nat.totient M : ℝ)) := neg_div _ _
  have habs : -|(logDerivMean d M 1).re| ≤ (logDerivMean d M 1).re := neg_abs_le _
  linarith

/-- **AN5.** Paquet de raccord : témoin de dépassement `C x^θ < primeError x` avec plafond global `C₀ y^θ` ⟹ dernier
point de poids `p`, puissance de premier ≡ 1 mod `M`, sans poids dans `]p, x]`, et l'inégalité signée sur la pente
sortante. -/
theorem excess_witness_junction_package (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M]
    {x θ C C₀ : ℝ} (hx1 : 1 ≤ x)
    (hxk : Real.exp (|(logDerivMean d M 1).re| * (Nat.totient M : ℝ)) ≤ x) (hC : 0 < C)
    (hceil : ∀ y : ℝ, 1 ≤ y → primeError d M y ≤ C₀ * y ^ θ)
    (hexc : C * x ^ θ < primeError d M x) :
    ∃ p : ℕ, 1 ≤ p ∧ (p : ℝ) ≤ x ∧ IsPrimePow p ∧ (p : ZMod M) = 1 ∧ lambdaClass d M p ≠ 0 ∧
      (∀ ν : ℕ, (p : ℝ) < ν → (ν : ℝ) ≤ x → lambdaClass d M ν = 0) ∧
      C * x ^ θ - C₀ * (p : ℝ) ^ θ <
        (1 - (p : ℝ) / x) * (lambdaSum d M 1 (p : ℝ) - 1 / (Nat.totient M : ℝ)) := by
  have hx : 0 < x := by linarith
  have hB : 0 ≤ C * x ^ θ := mul_nonneg hC.le (Real.rpow_nonneg hx.le _)
  obtain ⟨p, hp1, hpx, hne, hvan⟩ := excess_witness_has_last_weight_point d M hx1 hxk hB hexc
  have hp1' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  obtain ⟨hpp, hpm⟩ := weight_point_shape d M hne
  exact ⟨p, hp1, hpx, hpp, hpm, hne, hvan,
    outgoing_slope_signed_inequality d M hp0 hpx hvan (hceil (p : ℝ) hp1') hexc⟩

end RHClosure

assert_avoids RHClosure.exists_last_weight_point : New.grh riemannHypothesis eventually_primeError_le_rpow IsPolar.landau isPolar_primeError entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.weight_point_shape : New.grh riemannHypothesis eventually_primeError_le_rpow IsPolar.landau isPolar_primeError entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.outgoing_slope_signed_inequality : New.grh riemannHypothesis eventually_primeError_le_rpow IsPolar.landau isPolar_primeError entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.outgoing_slope_lower_bound_same_constant : New.grh riemannHypothesis eventually_primeError_le_rpow IsPolar.landau isPolar_primeError entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.primeError_of_no_weight : New.grh riemannHypothesis eventually_primeError_le_rpow IsPolar.landau isPolar_primeError entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.excess_witness_has_last_weight_point : New.grh riemannHypothesis eventually_primeError_le_rpow IsPolar.landau isPolar_primeError entireL_ne_zero_of_primeError_le
assert_avoids RHClosure.excess_witness_junction_package : New.grh riemannHypothesis eventually_primeError_le_rpow IsPolar.landau isPolar_primeError entireL_ne_zero_of_primeError_le

#print axioms RHClosure.exists_last_weight_point
#print axioms RHClosure.weight_point_shape
#print axioms RHClosure.outgoing_slope_signed_inequality
#print axioms RHClosure.outgoing_slope_lower_bound_same_constant
#print axioms RHClosure.primeError_of_no_weight
#print axioms RHClosure.excess_witness_has_last_weight_point
#print axioms RHClosure.excess_witness_junction_package
