import Bridge.StepAK
import Bridge.StepBT1
import Bridge.StepBT2
import Bridge.StepBT3
import Bridge.StepBS3
import Bridge.StepBT4

/-!
# E519 BT5 : limite inconditionnelle de `primeError d 1 x`

Assemblage : (a) BT2, (b) BT3, (c) BT1 en `M = 1`, injectés dans `primeError_one_tendsto_of_inputs` (BS3).
-/

open Filter Topology

namespace RHClosure

theorem bt5_primeError_one_tendsto (d : ℕ) [Fact d.Prime] (hd2 : d ≠ 2) :
    ∃ ℓ : ℝ, Tendsto (fun x : ℝ => primeError d 1 x) atTop (𝓝 ℓ) := by
  obtain ⟨a, ha⟩ := bt2_mertens_converges
  obtain ⟨b, hb⟩ := bt3_twisted_mertens_converges d hd2
  have hc := bt1_lambdaSum_one_tendsto d 1 hd2 (Nat.coprime_one_left d)
  rw [Nat.totient_one, Nat.cast_one, div_one] at hc
  exact ⟨_, primeError_one_tendsto_of_inputs d ha hb hc⟩

theorem bt5_primeError_one_tendsto_junction (d : ℕ) [Fact d.Prime] (hd2 : d ≠ 2) :
    ∃ ℓ : ℝ, Tendsto (fun n : ℕ => primeError d 1 ((RHV3Lean.fnPrimeAtRank (n + 1) : ℕ) : ℝ))
      atTop (𝓝 ℓ) := by
  obtain ⟨ℓ, hℓ⟩ := bt5_primeError_one_tendsto d hd2
  have hmono : StrictMono RHV3Lean.fnPrimeAtRank := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h1 : Tendsto (fun n : ℕ => RHV3Lean.fnPrimeAtRank (n + 1)) atTop atTop :=
    hmono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => ((RHV3Lean.fnPrimeAtRank (n + 1) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h1
  exact ⟨ℓ, hℓ.comp h2⟩

theorem bt5_primeError_one_tendsto_at_class_junction (q : ℕ) [NeZero q] (d : Nat.Primes)
    (hd : InClass q d) :
    ∃ ℓ : ℝ, Tendsto (fun n : ℕ =>
      primeError (classParameters q d hd).d 1 ((RHV3Lean.fnPrimeAtRank (n + 1) : ℕ) : ℝ))
      atTop (𝓝 ℓ) :=
  bt5_primeError_one_tendsto_junction (classParameters q d hd).d (inClass_ne_two q d hd)

theorem bt5_primeError_one_at_offCarrier_junction (d : ℕ) [Fact d.Prime] (hd2 : d ≠ 2) :
    ∃ ℓ : ℝ, ∀ ε > 0, ∃ n₀ : ℕ, ∀ K : RHV6Fresh.OffCarrier, n₀ ≤ K.n →
      |primeError d 1 ((RHV3Lean.fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) - ℓ| < ε := by
  obtain ⟨ℓ, hℓ⟩ := bt5_primeError_one_tendsto_junction d hd2
  refine ⟨ℓ, fun ε hε => ?_⟩
  have := (Metric.tendsto_atTop.1 hℓ) ε hε
  obtain ⟨n₀, hn₀⟩ := this
  refine ⟨n₀, fun K hK => ?_⟩
  have := hn₀ K.n hK
  rwa [Real.dist_eq] at this


theorem bt5_inputs (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd2 : d ≠ 2) (hcop : M.Coprime d) :
    ∃ (a : ℝ) (bP bQ : DirichletCharacter ℂ M → ℂ), BT4Inputs d M a bP bQ := by
  have : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  have : NeZero (M * d) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne d)⟩
  obtain ⟨a, ha⟩ := bt2_mertens_converges
  have hP : ∀ ξ : DirichletCharacter ℂ M, ∃ b : ℂ,
      ξ ≠ 1 → Tendsto (fun N : ℕ => bt4P M ξ N) atTop (𝓝 b) := by
    intro ξ
    by_cases h : ξ = 1
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨b, hb⟩ := bt3_dirichlet_converges ξ h
      refine ⟨b, fun _ => hb.congr fun N => ?_⟩
      unfold bt4P
      rw [Icc_one_eq_Ioc]
  have hQ : ∀ ξ : DirichletCharacter ℂ M, ∃ b : ℂ,
      Tendsto (fun N : ℕ => bt4Q d M ξ N) atTop (𝓝 b) := by
    intro ξ
    obtain ⟨b, hb⟩ := bt3_dirichlet_converges (quadTwist ξ d) (own_quadTwist_ne_one ξ d hd2 hcop)
    refine ⟨b, hb.congr fun N => ?_⟩
    unfold bt4Q
    rw [Icc_one_eq_Ioc]
  choose bP hbP using hP
  choose bQ hbQ using hQ
  exact ⟨a, bP, bQ, ha, hbP, hbQ, bt1_lambdaSum_one_tendsto d M hd2 hcop⟩

theorem bt5_primeError_tendsto_zero (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd2 : d ≠ 2)
    (hcop : M.Coprime d) : Tendsto (fun x : ℝ => primeError d M x) atTop (𝓝 0) := by
  obtain ⟨a, bP, bQ, h⟩ := bt5_inputs d M hd2 hcop
  exact bt4_primeError_tendsto_zero d M hd2 hcop h

theorem bt5_junction_tendsto_zero (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd2 : d ≠ 2)
    (hcop : M.Coprime d) :
    Tendsto (fun n : ℕ => primeError d M ((RHV3Lean.fnPrimeAtRank (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨a, bP, bQ, h⟩ := bt5_inputs d M hd2 hcop
  exact bt4_junction_tendsto_zero d M hd2 hcop h

theorem bt5_offCarrier_primeError_small (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd2 : d ≠ 2)
    (hcop : M.Coprime d) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ K : RHV6Fresh.OffCarrier, n₀ ≤ K.n →
      |primeError d M ((RHV3Lean.fnPrimeAtRank (K.n + 1) : ℕ) : ℝ)| < ε := by
  obtain ⟨a, bP, bQ, h⟩ := bt5_inputs d M hd2 hcop
  exact bt4_offCarrier_primeError_small d M hd2 hcop h ε hε

theorem bt5_class_junction_tendsto_zero (q : ℕ) [NeZero q] (dd : Nat.Primes) (hd : InClass q dd) :
    Tendsto (fun n : ℕ => primeError (classParameters q dd hd).d (classParameters q dd hd).N₀
        ((RHV3Lean.fnPrimeAtRank (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) := by
  have : Fact (classParameters q dd hd).d.Prime := ⟨(classParameters q dd hd).d_prime⟩
  exact bt5_junction_tendsto_zero _ _ (bt4_parameters_d_ne_two _) (bt4_parameters_coprime _)

theorem bt5_class_offCarrier_small (q : ℕ) [NeZero q] (dd : Nat.Primes) (hd : InClass q dd)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ K : RHV6Fresh.OffCarrier, n₀ ≤ K.n →
      |primeError (classParameters q dd hd).d (classParameters q dd hd).N₀
        ((RHV3Lean.fnPrimeAtRank (K.n + 1) : ℕ) : ℝ)| < ε := by
  have : Fact (classParameters q dd hd).d.Prime := ⟨(classParameters q dd hd).d_prime⟩
  exact bt5_offCarrier_primeError_small _ _ (bt4_parameters_d_ne_two _) (bt4_parameters_coprime _) ε hε


theorem bt5_primeError_one_tendsto_zero (d : ℕ) [Fact d.Prime] (hd2 : d ≠ 2) :
    Tendsto (fun x : ℝ => primeError d 1 x) atTop (𝓝 0) :=
  bt5_primeError_tendsto_zero d 1 hd2 (Nat.coprime_one_left d)

end RHClosure

assert_avoids RHClosure.bt5_primeError_one_tendsto : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt5_primeError_one_tendsto_junction : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt5_primeError_one_tendsto_at_class_junction : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt5_primeError_one_at_offCarrier_junction : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis

#print axioms RHClosure.bt5_primeError_one_tendsto
#print axioms RHClosure.bt5_primeError_one_tendsto_junction
#print axioms RHClosure.bt5_primeError_one_tendsto_at_class_junction
#print axioms RHClosure.bt5_primeError_one_at_offCarrier_junction

audit_external RHClosure.bt5_primeError_one_tendsto
audit_external RHClosure.bt5_primeError_one_tendsto_junction
audit_external RHClosure.bt5_primeError_one_tendsto_at_class_junction
audit_external RHClosure.bt5_primeError_one_at_offCarrier_junction

assert_avoids RHClosure.bt5_inputs : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt5_primeError_tendsto_zero : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt5_junction_tendsto_zero : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt5_offCarrier_primeError_small : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt5_class_junction_tendsto_zero : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt5_class_offCarrier_small : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt5_primeError_one_tendsto_zero : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis

#print axioms RHClosure.bt5_inputs
#print axioms RHClosure.bt5_primeError_tendsto_zero
#print axioms RHClosure.bt5_junction_tendsto_zero
#print axioms RHClosure.bt5_offCarrier_primeError_small
#print axioms RHClosure.bt5_class_junction_tendsto_zero
#print axioms RHClosure.bt5_class_offCarrier_small
#print axioms RHClosure.bt5_primeError_one_tendsto_zero

audit_external RHClosure.bt5_inputs
audit_external RHClosure.bt5_primeError_tendsto_zero
audit_external RHClosure.bt5_junction_tendsto_zero
audit_external RHClosure.bt5_offCarrier_primeError_small
audit_external RHClosure.bt5_class_junction_tendsto_zero
audit_external RHClosure.bt5_class_offCarrier_small
audit_external RHClosure.bt5_primeError_one_tendsto_zero
