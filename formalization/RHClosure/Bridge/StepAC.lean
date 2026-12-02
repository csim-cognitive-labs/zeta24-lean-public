import Bridge.StepAB

/-!
# E496 : l'écart de corde aux trois rencontres consécutives, valeur exacte

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E496_Q475_CHAINE_A_REBOURS_DU_THEOREME_TERMINAL_20261202.md`.
`lambdaClass`, `primeError` : paquet externe GRH (Levent Alpöge avec Claude, Apache 2.0).
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- **AC1.** Le poids `λ` est nul hors des puissances de nombres premiers. -/
theorem lambdaClass_eq_zero_of_not_isPrimePow (d : ℕ) [Fact d.Prime] (M : ℕ) (ν : ℕ)
    (h : ¬ IsPrimePow ν) : lambdaClass d M ν = 0 := by
  by_cases hm : (ν : ZMod M) = 1
  · unfold lambdaClass
    have hi : (@ArithmeticFunction.vonMangoldt.residueClass M 1) ν = ArithmeticFunction.vonMangoldt ν :=
      Set.indicator_of_mem (show ν ∈ {n : ℕ | (n : ZMod M) = 1} from hm) _
    rw [hi, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 h]
    simp
  · exact lambdaClass_eq_zero_of_not_class d M ν hm

/-- **AC3.** Le seul premier strictement entre `M_n` et `M_{n+2}` est `M_{n+1}`. -/
theorem prime_between_meetings (n ν : ℕ) (hν : ν.Prime) (h1 : meetingScale n < ν)
    (h2 : (ν : ℝ) < meetingScale (n + 2)) : ν = fnPrimeAtRank (n + 2) := by
  obtain ⟨k, hk⟩ : ∃ k, Nat.nth Nat.Prime k = ν := ⟨_, Nat.nth_count hν⟩
  subst hk
  simp only [meetingScale, fnPrimeAtRank] at h1 h2 ⊢
  have h1' : Nat.nth Nat.Prime (n + 1) < Nat.nth Nat.Prime k := by exact_mod_cast h1
  have h2' : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (n + 2 + 1) := by exact_mod_cast h2
  have a1 := (Nat.nth_lt_nth Nat.infinite_setOf_prime).1 h1'
  have a2 := (Nat.nth_lt_nth Nat.infinite_setOf_prime).1 h2'
  have hk2 : k = n + 2 := by omega
  subst hk2
  rfl

private theorem sum_split_at_meetings (d : ℕ) [Fact d.Prime] (M : ℕ) (A : ℕ) (a b : ℝ) (pn : ℕ)
    (ha : 0 < a) (hap : a < (pn : ℝ)) (hpb : (pn : ℝ) < b) (hbA : b ≤ A)
    (hprime : ∀ ν : ℕ, a < (ν : ℝ) → (ν : ℝ) < b → ν.Prime → ν = pn) :
    ∑ ν ∈ (Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b),
        lambdaClass d M ν * (tentKernel a pn b ν / ν) =
      lambdaClass d M pn / pn * ((pn - a) * (b - pn) / (b - a)) +
        ∑ ν ∈ (Finset.Icc 1 A).filter
            (fun ν : ℕ ↦ (a < ν ∧ (ν : ℝ) < b) ∧ ν ≠ pn ∧ IsPrimePow ν ∧ ¬ ν.Prime),
          lambdaClass d M ν * (tentKernel a pn b ν / ν) := by
  have hp0 : (0 : ℝ) < pn := ha.trans hap
  have hp1 : 1 ≤ pn := Nat.cast_pos.1 hp0
  have hpA : pn ≤ A := by
    have : (pn : ℝ) ≤ A := by linarith
    exact_mod_cast this
  have hpS : pn ∈ (Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp1, hpA⟩, hap, hpb⟩
  have h1 : lambdaClass d M pn * (tentKernel a pn b pn / pn) +
      ∑ ν ∈ ((Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b)).erase pn,
        lambdaClass d M ν * (tentKernel a pn b ν / ν) =
      ∑ ν ∈ (Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b),
        lambdaClass d M ν * (tentKernel a pn b ν / ν) :=
    Finset.add_sum_erase _ (fun ν : ℕ ↦ lambdaClass d M ν * (tentKernel a pn b ν / ν)) hpS
  have hsub : (Finset.Icc 1 A).filter
      (fun ν : ℕ ↦ (a < ν ∧ (ν : ℝ) < b) ∧ ν ≠ pn ∧ IsPrimePow ν ∧ ¬ ν.Prime) ⊆
      ((Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b)).erase pn := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2.1, hx.1, hx.2.1⟩
  have hzero : ∀ x ∈ ((Finset.Icc 1 A).filter (fun ν : ℕ ↦ a < ν ∧ (ν : ℝ) < b)).erase pn,
      x ∉ (Finset.Icc 1 A).filter
        (fun ν : ℕ ↦ (a < ν ∧ (ν : ℝ) < b) ∧ ν ≠ pn ∧ IsPrimePow ν ∧ ¬ ν.Prime) →
      lambdaClass d M x * (tentKernel a pn b x / x) = 0 := by
    intro x hx hn
    simp only [Finset.mem_erase, Finset.mem_filter] at hx hn
    obtain ⟨hne, hI, hax, hxb⟩ := hx
    by_cases hpp : IsPrimePow x
    · by_cases hpr : x.Prime
      · exact absurd (hprime x hax hxb hpr) hne
      · exact absurd ⟨hI, ⟨hax, hxb⟩, hne, hpp, hpr⟩ hn
    · rw [lambdaClass_eq_zero_of_not_isPrimePow d M x hpp]
      simp
  have h2 := Finset.sum_subset hsub hzero
  rw [← h1, ← h2, tentKernel_at_peak]
  ring

/-- **AC4.** Valeur exacte de l'écart de corde aux trois rencontres consécutives : terme du coin au premier
`M_{n+1}`, somme sur les puissances propres de premiers, moins l'intégrale tente sur `φ(M)`. -/
theorem chord_gap_at_meetings_exact (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (n A : ℕ)
    (hA : meetingScale (n + 2) ≤ A) :
    ((meetingScale (n + 2) - meetingScale (n + 1)) * (meetingScale n * primeError d M (meetingScale n)) +
        (meetingScale (n + 1) - meetingScale n) *
          (meetingScale (n + 2) * primeError d M (meetingScale (n + 2)))) /
          (meetingScale (n + 2) - meetingScale n) -
        meetingScale (n + 1) * primeError d M (meetingScale (n + 1)) =
      lambdaClass d M (fnPrimeAtRank (n + 2)) / meetingScale (n + 1) *
          ((meetingScale (n + 1) - meetingScale n) * (meetingScale (n + 2) - meetingScale (n + 1)) /
            (meetingScale (n + 2) - meetingScale n)) +
        ∑ ν ∈ (Finset.Icc 1 A).filter
            (fun ν : ℕ ↦ (meetingScale n < ν ∧ (ν : ℝ) < meetingScale (n + 2)) ∧
              ν ≠ fnPrimeAtRank (n + 2) ∧ IsPrimePow ν ∧ ¬ ν.Prime),
          lambdaClass d M ν * (tentKernel (meetingScale n) (meetingScale (n + 1)) (meetingScale (n + 2)) ν / ν) -
        (((meetingScale (n + 2) - meetingScale (n + 1)) *
              (∫ t in meetingScale n..meetingScale (n + 1), (t - meetingScale n) / t) +
            (meetingScale (n + 1) - meetingScale n) *
              (∫ t in meetingScale (n + 1)..meetingScale (n + 2), (meetingScale (n + 2) - t) / t)) /
          (meetingScale (n + 2) - meetingScale n)) / (Nat.totient M : ℝ) := by
  have ha0 : 0 < meetingScale n := lt_of_lt_of_le one_pos (one_le_meetingScale n)
  have hp : meetingScale (n + 1) = ((fnPrimeAtRank (n + 2) : ℕ) : ℝ) := rfl
  have hap : meetingScale n < ((fnPrimeAtRank (n + 2) : ℕ) : ℝ) := meetingScale_lt_succ n
  have hpb : ((fnPrimeAtRank (n + 2) : ℕ) : ℝ) < meetingScale (n + 2) := meetingScale_lt_succ (n + 1)
  have T1 := chord_gap_mul_primeError_eq d M A ha0 hap hpb hA
  have hs := sum_split_at_meetings d M A (meetingScale n) (meetingScale (n + 2)) (fnPrimeAtRank (n + 2))
    ha0 hap hpb hA (fun ν hν1 hν2 hνp => prime_between_meetings n ν hνp hν1 hν2)
  rw [hp]
  linarith [T1, hs]

/-- **AC5.** Si `M_{n+1} ≢ 1 (mod M)`, le terme du coin est nul. -/
theorem chord_gap_at_meetings_of_null_weight (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (n A : ℕ)
    (hA : meetingScale (n + 2) ≤ A) (h1 : ((fnPrimeAtRank (n + 2) : ℕ) : ZMod M) ≠ 1) :
    ((meetingScale (n + 2) - meetingScale (n + 1)) * (meetingScale n * primeError d M (meetingScale n)) +
        (meetingScale (n + 1) - meetingScale n) *
          (meetingScale (n + 2) * primeError d M (meetingScale (n + 2)))) /
          (meetingScale (n + 2) - meetingScale n) -
        meetingScale (n + 1) * primeError d M (meetingScale (n + 1)) =
      ∑ ν ∈ (Finset.Icc 1 A).filter
            (fun ν : ℕ ↦ (meetingScale n < ν ∧ (ν : ℝ) < meetingScale (n + 2)) ∧
              ν ≠ fnPrimeAtRank (n + 2) ∧ IsPrimePow ν ∧ ¬ ν.Prime),
          lambdaClass d M ν * (tentKernel (meetingScale n) (meetingScale (n + 1)) (meetingScale (n + 2)) ν / ν) -
        (((meetingScale (n + 2) - meetingScale (n + 1)) *
              (∫ t in meetingScale n..meetingScale (n + 1), (t - meetingScale n) / t) +
            (meetingScale (n + 1) - meetingScale n) *
              (∫ t in meetingScale (n + 1)..meetingScale (n + 2), (meetingScale (n + 2) - t) / t)) /
          (meetingScale (n + 2) - meetingScale n)) / (Nat.totient M : ℝ) := by
  rw [chord_gap_at_meetings_exact d M n A hA, lambdaClass_eq_zero_of_not_class d M _ h1]
  simp

/-- **AC6.** Sans puissance propre de premier entre `M_n` et `M_{n+2}`, la somme est vide. -/
theorem chord_gap_at_meetings_of_no_proper_power (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (n A : ℕ)
    (hA : meetingScale (n + 2) ≤ A)
    (hpow : ∀ ν : ℕ, meetingScale n < ν → (ν : ℝ) < meetingScale (n + 2) → IsPrimePow ν → ν.Prime) :
    ((meetingScale (n + 2) - meetingScale (n + 1)) * (meetingScale n * primeError d M (meetingScale n)) +
        (meetingScale (n + 1) - meetingScale n) *
          (meetingScale (n + 2) * primeError d M (meetingScale (n + 2)))) /
          (meetingScale (n + 2) - meetingScale n) -
        meetingScale (n + 1) * primeError d M (meetingScale (n + 1)) =
      lambdaClass d M (fnPrimeAtRank (n + 2)) / meetingScale (n + 1) *
          ((meetingScale (n + 1) - meetingScale n) * (meetingScale (n + 2) - meetingScale (n + 1)) /
            (meetingScale (n + 2) - meetingScale n)) -
        (((meetingScale (n + 2) - meetingScale (n + 1)) *
              (∫ t in meetingScale n..meetingScale (n + 1), (t - meetingScale n) / t) +
            (meetingScale (n + 1) - meetingScale n) *
              (∫ t in meetingScale (n + 1)..meetingScale (n + 2), (meetingScale (n + 2) - t) / t)) /
          (meetingScale (n + 2) - meetingScale n)) / (Nat.totient M : ℝ) := by
  have h := chord_gap_at_meetings_exact d M n A hA
  rw [Finset.sum_eq_zero] at h
  · rw [h]
    ring
  · intro ν hν
    simp only [Finset.mem_filter, Finset.mem_Icc] at hν
    obtain ⟨_, ⟨hax, hxb⟩, _, hpp, hnp⟩ := hν
    exact absurd (hpow ν hax hxb hpp) hnp

/-- **AC7.** Le plafond semi-convexe `-δ·x log x` n'a pas de plancher linéaire. -/
theorem semiconvex_ceiling_without_floor {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ -δ * (x * Real.log x) + x * Real.log x) ∧
    (∀ x : ℝ, 1 ≤ x → -δ * (x * Real.log x) ≤ 0) ∧
    ∀ C : ℝ, ∃ x : ℝ, 1 ≤ x ∧ -δ * (x * Real.log x) < -C * x := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (Real.convexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)).smul
      (by linarith : (0 : ℝ) ≤ 1 - δ)
    have hf : (fun x : ℝ ↦ -δ * (x * Real.log x) + x * Real.log x) =
        fun x : ℝ ↦ (1 - δ) • (x * Real.log x) := by
      funext x
      simp only [smul_eq_mul]
      ring
    rw [hf]
    exact h
  · intro x hx
    have := Real.mul_log_nonneg hx
    nlinarith [mul_nonneg hδ0.le this]
  · intro C
    refine ⟨Real.exp (|C| / δ + 1), Real.one_le_exp (by positivity), ?_⟩
    have hx : 0 < Real.exp (|C| / δ + 1) := Real.exp_pos _
    rw [Real.log_exp]
    set x := Real.exp (|C| / δ + 1) with hxdef
    have h2 : δ * (|C| / δ) = |C| := by field_simp
    have hxC : x * (δ * (|C| / δ)) = x * |C| := by rw [h2]
    nlinarith [hxC, mul_pos hδ0 hx, mul_nonneg hx.le (sub_nonneg.2 (le_abs_self C))]

end RHClosure

assert_avoids RHClosure.lambdaClass_eq_zero_of_not_isPrimePow : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.prime_between_meetings : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.chord_gap_at_meetings_exact : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.chord_gap_at_meetings_of_null_weight : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.chord_gap_at_meetings_of_no_proper_power : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.semiconvex_ceiling_without_floor : New.grh riemannHypothesis RiemannHypothesis
#print axioms RHClosure.lambdaClass_eq_zero_of_not_isPrimePow
#print axioms RHClosure.prime_between_meetings
#print axioms RHClosure.chord_gap_at_meetings_exact
#print axioms RHClosure.chord_gap_at_meetings_of_null_weight
#print axioms RHClosure.chord_gap_at_meetings_of_no_proper_power
#print axioms RHClosure.semiconvex_ceiling_without_floor
