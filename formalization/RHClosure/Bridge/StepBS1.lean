import Bridge.StepAK
import Bridge.StepBM2
import Bridge.StepZ
open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

/-!
# E518 (BS1) : plafond local élémentaire `primeError ≤ C (1 + log x)` sans théorème externe

Seules les définitions du paquet externe GRH (Alpöge avec Claude, Apache 2.0) sont gardées. Route : Mertens
`∑_{k≤n} Λ(k)/k ≤ log n + c` depuis `∑ Λ(k)⌊n/k⌋ = log n!` et `ψ ≤ (log 4 + 4) x` (Mathlib).
-/

namespace RHClosure

theorem bs1_sum_vonMangoldt_floor (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k * ((n / k : ℕ) : ℝ) = Real.log (n.factorial : ℝ) := by
  have h1 : Real.log (n.factorial : ℝ) = ∑ m ∈ Finset.Ioc 0 n, Real.log m := by
    rw [Real.sum_log_eq_log_factorial] 
  have h2 : ∀ m ∈ Finset.Ioc 0 n, Real.log (m : ℝ) =
      ∑ k ∈ Finset.Ioc 0 n, if k ∣ m then ArithmeticFunction.vonMangoldt k else 0 := by
    intro m hm
    have hm0 : 0 < m := (Finset.mem_Ioc.1 hm).1
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
    constructor
    · rintro ⟨hk, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hk hm0, (Nat.le_of_dvd hm0 hk).trans (Finset.mem_Ioc.1 hm).2⟩, hk⟩
    · rintro ⟨_, hk⟩
      exact ⟨hk, hm0.ne'⟩
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  have : Finset.Icc 1 n = Finset.Ioc 0 n := by ext; simp [Nat.succ_le_iff]
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

theorem bs1_mertens_upper (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k / (k : ℝ) ≤
      Real.log n + (Real.log 4 + 4) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, Nat.cast_zero, Real.log_zero]
    have : (0:ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpsi : ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k ≤ (Real.log 4 + 4) * n := by
    have := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) hnR.le
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at this
    have e : ∑ k ∈ Finset.Icc 0 n, ArithmeticFunction.vonMangoldt k =
        ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k := by
      rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
      have : Finset.Ioc 0 n = Finset.Icc 1 n := by ext; simp [Nat.succ_le_iff]
      rw [this]; simp
    linarith
  have hfact : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    have h := Nat.factorial_le_pow n
    have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    calc Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := by
          apply Real.log_le_log hpos; exact_mod_cast h
      _ = n * Real.log n := Real.log_pow _ _
  have hterm : ∀ k ∈ Finset.Icc 1 n, (n : ℝ) * (ArithmeticFunction.vonMangoldt k / k) ≤
      ArithmeticFunction.vonMangoldt k * ((n / k : ℕ) : ℝ) + ArithmeticFunction.vonMangoldt k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
    have hlt : (n : ℝ) ≤ k * ((n / k : ℕ) : ℝ) + k := by
      have h1 : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
      have h2 : n % k < k := Nat.mod_lt _ hk1
      have : n ≤ k * (n / k) + k := by omega
      exact_mod_cast this
    have hv := ArithmeticFunction.vonMangoldt_nonneg (n := k)
    have : (n : ℝ) / k ≤ ((n / k : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hkR]; nlinarith
    calc (n : ℝ) * (ArithmeticFunction.vonMangoldt k / k)
        = ArithmeticFunction.vonMangoldt k * ((n : ℝ) / k) := by ring
      _ ≤ ArithmeticFunction.vonMangoldt k * (((n / k : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left this hv
      _ = _ := by ring
  have key : (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k / (k : ℝ) ≤
      (n : ℝ) * (Real.log n + (Real.log 4 + 4)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k * ((n / k : ℕ) : ℝ) + ArithmeticFunction.vonMangoldt k) :=
          Finset.sum_le_sum hterm
      _ = Real.log (n.factorial : ℝ) + ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k := by
          rw [Finset.sum_add_distrib, bs1_sum_vonMangoldt_floor]
      _ ≤ _ := by nlinarith
  exact le_of_mul_le_mul_left key hnR


theorem bs1_lambdaClass_le (d : ℕ) [Fact d.Prime] (M ν : ℕ) :
    0 ≤ lambdaClass d M ν ∧ lambdaClass d M ν ≤ 2 * ArithmeticFunction.vonMangoldt ν := by
  have r0 : 0 ≤ ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod M) ν :=
    ArithmeticFunction.vonMangoldt.residueClass_nonneg (1 : ZMod M) ν
  have rle : ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod M) ν ≤ ArithmeticFunction.vonMangoldt ν :=
    ArithmeticFunction.vonMangoldt.residueClass_le (1 : ZMod M) ν
  have hq := own_chiK_trichotomy d (ν : ZMod d)
  have hL : lambdaClass d M ν =
      ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod M) ν * (1 - ((chiK d (ν : ZMod d) : ℤ) : ℝ)) :=
    rfl
  have hk : 0 ≤ 1 - ((chiK d (ν : ZMod d) : ℤ) : ℝ) ∧ 1 - ((chiK d (ν : ZMod d) : ℤ) : ℝ) ≤ 2 := by
    rcases hq with h | h | h <;> rw [h] <;> norm_num
  rw [hL]
  refine ⟨mul_nonneg r0 hk.1, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hk.2 r0, rle]

theorem bs1_primeError_le_log (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → primeError d M x ≤ C * (1 + Real.log x) := by
  have hc4 : (0:ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨2 * (Real.log 4 + 4) + |(logDerivMean d M 1).re| + 2, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have hS0 : lambdaSum d M 0 x ≤ 2 * (Real.log x + (Real.log 4 + 4)) := by
    unfold lambdaSum
    simp only [pow_zero, mul_one, div_one]
    have h1 : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, lambdaClass d M k / (k : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, 2 * (ArithmeticFunction.vonMangoldt k / (k : ℝ)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have := (bs1_lambdaClass_le d M k).2
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right this hk
    rw [← Finset.mul_sum] at h1
    have h2 := bs1_mertens_upper ⌊x⌋₊
    have h3 : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := by
      rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h | h
      · rw [h]; simp [hL]
      · exact Real.log_le_log (by exact_mod_cast h) (Nat.floor_le hx0.le)
    linarith
  have hS1 : 0 ≤ lambdaSum d M 1 x := by
    unfold lambdaSum
    refine div_nonneg (Finset.sum_nonneg fun k _ => ?_) (by positivity)
    exact mul_nonneg (div_nonneg (bs1_lambdaClass_le d M k).1 (Nat.cast_nonneg k)) (by positivity)
  have hphi : 0 ≤ Real.log x / (Nat.totient M : ℝ) := div_nonneg hL (Nat.cast_nonneg _)
  have habs := neg_abs_le (logDerivMean d M 1).re
  unfold primeError
  nlinarith [abs_nonneg (logDerivMean d M 1).re]

theorem bs1_primeError_le_rpow (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → primeError d M x ≤ C * x ^ θ := by
  obtain ⟨C, hC, h⟩ := bs1_primeError_le_log d M
  refine ⟨C * (1 + 1 / θ), by positivity, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have h1 : 1 ≤ x ^ θ := Real.one_le_rpow hx hθ.le
  have h2 : Real.log x ≤ x ^ θ / θ := Real.log_le_rpow_div hx0 hθ
  have h3 : 1 + Real.log x ≤ (1 + 1 / θ) * x ^ θ := by
    have : x ^ θ / θ = 1 / θ * x ^ θ := by ring
    nlinarith [one_div_pos.2 hθ]
  calc primeError d M x ≤ C * (1 + Real.log x) := h x hx
    _ ≤ C * ((1 + 1 / θ) * x ^ θ) := mul_le_mul_of_nonneg_left h3 hC.le
    _ = C * (1 + 1 / θ) * x ^ θ := by ring

theorem bs1_local_ceiling_at_every_meeting (q : ℕ) [NeZero q] (d : Nat.Primes) (hd : InClass q d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      primeError (classParameters q d hd).d (classParameters q d hd).N₀ (meetingScale n)
        ≤ C * (1 + Real.log (meetingScale n)) := by
  obtain ⟨C, hC, h⟩ := bs1_primeError_le_log (classParameters q d hd).d (classParameters q d hd).N₀
  exact ⟨C, hC, fun n => h _ (one_le_meetingScale n)⟩

theorem bs1_local_ceiling_at_offCarrier_junction (q : ℕ) [NeZero q] (d : Nat.Primes) (hd : InClass q d) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : RHV6Fresh.OffCarrier,
      primeError (classParameters q d hd).d (classParameters q d hd).N₀
          ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ)
        ≤ C * (1 + Real.log ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ)) := by
  obtain ⟨C, hC, h⟩ := bs1_local_ceiling_at_every_meeting q d hd
  exact ⟨C, hC, fun K => h K.n⟩

theorem bs1_local_ceiling_rpow_at_every_meeting (q : ℕ) [NeZero q] {θ : ℝ} (hθ : 0 < θ)
    (d : Nat.Primes) (hd : InClass q d) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      primeError (classParameters q d hd).d (classParameters q d hd).N₀ (meetingScale n)
        ≤ C * meetingScale n ^ θ := by
  obtain ⟨C, hC, h⟩ := bs1_primeError_le_rpow (classParameters q d hd).d (classParameters q d hd).N₀ hθ
  exact ⟨C, hC, fun n => h _ (one_le_meetingScale n)⟩

theorem bs1_local_ceiling_rpow_at_offCarrier_junction (q : ℕ) [NeZero q] {θ : ℝ} (hθ : 0 < θ)
    (d : Nat.Primes) (hd : InClass q d) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : RHV6Fresh.OffCarrier,
      primeError (classParameters q d hd).d (classParameters q d hd).N₀
          ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ)
        ≤ C * ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ^ θ := by
  obtain ⟨C, hC, h⟩ := bs1_local_ceiling_rpow_at_every_meeting q hθ d hd
  exact ⟨C, hC, fun K => h K.n⟩

end RHClosure

assert_avoids RHClosure.bs1_primeError_le_log : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
audit_external RHClosure.bs1_primeError_le_log
#print axioms RHClosure.bs1_primeError_le_log
assert_avoids RHClosure.bs1_primeError_le_rpow : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
audit_external RHClosure.bs1_primeError_le_rpow
#print axioms RHClosure.bs1_primeError_le_rpow
assert_avoids RHClosure.bs1_local_ceiling_at_every_meeting : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
audit_external RHClosure.bs1_local_ceiling_at_every_meeting
#print axioms RHClosure.bs1_local_ceiling_at_every_meeting
assert_avoids RHClosure.bs1_local_ceiling_at_offCarrier_junction : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
audit_external RHClosure.bs1_local_ceiling_at_offCarrier_junction
#print axioms RHClosure.bs1_local_ceiling_at_offCarrier_junction
assert_avoids RHClosure.bs1_local_ceiling_rpow_at_every_meeting : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
audit_external RHClosure.bs1_local_ceiling_rpow_at_every_meeting
#print axioms RHClosure.bs1_local_ceiling_rpow_at_every_meeting
assert_avoids RHClosure.bs1_local_ceiling_rpow_at_offCarrier_junction : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
audit_external RHClosure.bs1_local_ceiling_rpow_at_offCarrier_junction
#print axioms RHClosure.bs1_local_ceiling_rpow_at_offCarrier_junction
