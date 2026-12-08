import Bridge.StepAK
import New.Endgame.PrimeError
import RHV6Fresh.PNTPort.Wiener
import RHV6Fresh.Terminal.OffCarrier
import Bridge.StepBS3

/-!
# E519 BT1 : limite `lambdaSum d M 1 x → 1/φ(M)` (PNT en progressions arithmétiques, notre port)

Découpage par classes modulo `M·d` (CRT) ; aucun terme d'erreur car `χ_K(k) = 0` si `d ∣ k`.
Seul l'énoncé ψ(x; q, a) ~ x/φ(q) de notre port (`WeakPNT_AP`) est utilisé.
-/

attribute [-instance] complexPlace instSecondCountableTopologyComplex_lib instContinuousAddComplex_lib
  instValuativeArcComplex IsAICLocal.toIsDomain instIsAICLocal instIsAICOfIsAlgClosed
attribute [-simp] NeZero.ne

open ArithmeticFunction Finset Filter Real Topology
local notation "Lam" => ArithmeticFunction.vonMangoldt

namespace RHClosure

/-- Somme de ψ sur la classe `a` modulo `q`, jusqu'à `N`. -/
noncomputable def Fcl (q a N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, if n % q = a then Lam n else 0

theorem Fcl_tendsto {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) (ha' : a < q) :
    Tendsto (fun N : ℕ => Fcl q a N / N) atTop (𝓝 (1 / (q.totient : ℝ))) := by
  have hW := WeakPNT_AP hq ha ha'
  have h1 : Tendsto (fun N : ℕ => (∑ n ∈ range (N + 1), if n % q = a then Lam n else 0) / ((N : ℝ) + 1))
      atTop (𝓝 (1 / (q.totient : ℝ))) := by
    have := hW.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun N => ?_
    simp only [Function.comp_apply, cumsum]
    push_cast; rfl
  have h2 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / N) atTop (𝓝 1) := by
    have : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  have hset : range (N + 1) = insert 0 (Ioc 0 N) := by
    ext n; simp only [mem_range, mem_insert, mem_Ioc]; omega
  have hsum : (∑ n ∈ range (N + 1), if n % q = a then Lam n else 0) = Fcl q a N := by
    rw [hset, sum_insert (by simp)]
    simp [Fcl]
  rw [hsum]
  field_simp

section Main
variable (d : ℕ) [Fact d.Prime]

theorem chr_mod (k : ℕ) : chr d (k % d) = chr d k := by
  unfold chr
  rw [ZMod.natCast_mod]

theorem chr_zero : chr d 0 = 0 := by
  unfold chr
  have : (chiK d) ((0:ℕ) : ZMod d) = 0 := by rw [Nat.cast_zero]; exact MulChar.map_zero _
  rw [this]; simp

theorem chr_of_dvd {k : ℕ} (h : k % d = 0) : chr d k = 0 := by
  rw [← chr_mod, h, chr_zero]

theorem lambdaClass_eq (M : ℕ) (k : ℕ) :
    lambdaClass d M k = (if k % M = 1 % M then Lam k else 0) * (1 - chr d k) := by
  unfold lambdaClass chr
  rw [ArithmeticFunction.vonMangoldt.residueClass]
  have hiff : ((k : ZMod M) = 1) ↔ k % M = 1 % M := by
    rw [← ZMod.natCast_eq_natCast_iff' k 1 M]; simp
  by_cases h : k % M = 1 % M
  · rw [Set.indicator_of_mem (by simpa using hiff.2 h), if_pos h]
  · rw [Set.indicator_of_notMem (by simpa using (not_congr hiff).2 h), if_neg h]

theorem lambdaSum_one_eq (M : ℕ) [NeZero M] (x : ℝ) :
    lambdaSum d M 1 x = (∑ k ∈ Ioc 0 ⌊x⌋₊, lambdaClass d M k) / x := by
  unfold lambdaSum
  simp only [pow_one]
  rw [Icc_one_eq_Ioc]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : (k : ℝ) ≠ 0 := by
    have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast this.ne'
  field_simp

/-- CRT : classe modulo `M d` valant `1` modulo `M` et `b` modulo `d`. -/
noncomputable def crt (M : ℕ) (hc : M.Coprime d) (b : ℕ) : ℕ := (Nat.chineseRemainder hc 1 b : ℕ)

theorem crt_mod_M (M : ℕ) (hc : M.Coprime d) (b : ℕ) : crt d M hc b ≡ 1 [MOD M] :=
  (Nat.chineseRemainder hc 1 b).2.1

theorem crt_mod_d (M : ℕ) (hc : M.Coprime d) (b : ℕ) : crt d M hc b ≡ b [MOD d] :=
  (Nat.chineseRemainder hc 1 b).2.2

theorem crt_lt (M : ℕ) [NeZero M] (hc : M.Coprime d) (b : ℕ) : crt d M hc b < M * d :=
  Nat.chineseRemainder_lt_mul hc 1 b (NeZero.ne M) (Fact.out : d.Prime).ne_zero

theorem crt_coprime (M : ℕ) (hc : M.Coprime d) {b : ℕ} (hb0 : 0 < b) (hbd : b < d) :
    (crt d M hc b).Coprime (M * d) := by
  apply Nat.Coprime.mul_right
  · have := (crt_mod_M d M hc b).gcd_eq
    rw [Nat.gcd_one_left] at this
    exact this
  · have h1 := (crt_mod_d d M hc b).gcd_eq
    have h2 : Nat.Coprime d b := (Nat.Prime.coprime_iff_not_dvd (Fact.out : d.Prime)).2
      (Nat.not_dvd_of_pos_of_lt hb0 hbd)
    have h3 : Nat.gcd (crt d M hc b) d = 1 := by rw [h1, Nat.gcd_comm]; exact h2
    exact h3

theorem mod_crt_iff (M : ℕ) [NeZero M] (hc : M.Coprime d) (b k : ℕ) :
    k % (M * d) = crt d M hc b % (M * d) ↔ (k % M = 1 % M ∧ k % d = b % d) := by
  have e1 : k % (M * d) = crt d M hc b % (M * d) ↔ k ≡ crt d M hc b [MOD M * d] := Iff.rfl
  rw [e1, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(h1.trans (crt_mod_M d M hc b)), (h2.trans (crt_mod_d d M hc b))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans (crt_mod_M d M hc b).symm, h2.trans (crt_mod_d d M hc b).symm⟩

theorem pointwise (M : ℕ) [NeZero M] (hc : M.Coprime d) (k : ℕ) :
    (if k % M = 1 % M then Lam k else 0) * chr d k =
      ∑ b ∈ Ico 1 d, chr d b * (if k % (M * d) = crt d M hc b then Lam k else 0) := by
  have hdpos : 0 < d := (Fact.out : d.Prime).pos
  have key : ∀ b ∈ Ico 1 d, (k % (M * d) = crt d M hc b) ↔ (k % M = 1 % M ∧ k % d = b) := by
    intro b hb
    have hb' := mem_Ico.mp hb
    have hcb : crt d M hc b % (M * d) = crt d M hc b := Nat.mod_eq_of_lt (crt_lt d M hc b)
    have := mod_crt_iff d M hc b k
    rw [hcb, Nat.mod_eq_of_lt hb'.2] at this
    exact this
  by_cases h : k % M = 1 % M
  · rw [if_pos h]
    have : ∀ b ∈ Ico 1 d, chr d b * (if k % (M * d) = crt d M hc b then Lam k else 0)
        = if k % d = b then chr d b * Lam k else 0 := by
      intro b hb
      by_cases hk : k % d = b
      · rw [if_pos ((key b hb).2 ⟨h, hk⟩), if_pos hk]
      · rw [if_neg (fun hh => hk ((key b hb).1 hh).2), if_neg hk, mul_zero]
    rw [sum_congr rfl this, sum_ite_eq (Ico 1 d) (k % d) (fun b => chr d b * Lam k)]
    by_cases hm : k % d ∈ Ico 1 d
    · rw [if_pos hm, chr_mod]; ring
    · rw [if_neg hm]
      have : k % d = 0 := by
        have := Nat.mod_lt k hdpos
        simp only [mem_Ico, not_and, not_lt] at hm
        omega
      rw [chr_of_dvd d this]; ring
  · rw [if_neg h, zero_mul]
    symm
    refine sum_eq_zero fun b hb => ?_
    rw [if_neg (fun hh => h ((key b hb).1 hh).1), mul_zero]

theorem sum_chr_Ico (hd2 : d ≠ 2) : ∑ b ∈ Ico 1 d, chr d b = 0 := by
  have h := chr_period_sum d hd2 0
  simp only [zero_add] at h
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Fact.out : d.Prime).pos, chr_zero, zero_add] at h
  exact h

theorem lambdaClass_sum_eq (M : ℕ) [NeZero M] (hc : M.Coprime d) (N : ℕ) :
    ∑ k ∈ Ioc 0 N, lambdaClass d M k =
      Fcl M (1 % M) N - ∑ b ∈ Ico 1 d, chr d b * Fcl (M * d) (crt d M hc b) N := by
  have h1 : ∀ k, lambdaClass d M k = (if k % M = 1 % M then Lam k else 0)
      - (if k % M = 1 % M then Lam k else 0) * chr d k := by
    intro k; rw [lambdaClass_eq]; ring
  simp_rw [h1]
  rw [sum_sub_distrib]
  congr 1
  simp_rw [pointwise d M hc]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  unfold Fcl
  rw [mul_sum]

/-- **Cible (c).** -/
theorem bt1_lambdaSum_one_tendsto (M : ℕ) [NeZero M] (hd2 : d ≠ 2) (hcop : M.Coprime d) :
    Tendsto (fun x : ℝ => lambdaSum d M 1 x) atTop (𝓝 ((1 : ℝ) / (Nat.totient M))) := by
  have hMpos : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have hdpos : 0 < d := (Fact.out : d.Prime).pos
  have hA : Tendsto (fun N : ℕ => Fcl M (1 % M) N / N) atTop (𝓝 (1 / (M.totient : ℝ))) := by
    refine Fcl_tendsto hMpos ?_ (Nat.mod_lt _ (by omega))
    have := (Nat.mod_modEq 1 M).gcd_eq
    rw [Nat.gcd_one_left] at this
    exact this
  have hB : ∀ b ∈ Ico 1 d, Tendsto (fun N : ℕ => chr d b * (Fcl (M * d) (crt d M hcop b) N / N))
      atTop (𝓝 (chr d b * (1 / ((M * d).totient : ℝ)))) := by
    intro b hb
    have hb' := mem_Ico.mp hb
    refine Tendsto.const_mul _ ?_
    refine Fcl_tendsto (by nlinarith) (crt_coprime d M hcop (by omega) hb'.2) (crt_lt d M hcop b)
  have hB' := tendsto_finset_sum (Ico 1 d) hB
  have hzero : ∑ b ∈ Ico 1 d, chr d b * (1 / (((M * d).totient : ℕ) : ℝ)) = 0 := by
    rw [← sum_mul, sum_chr_Ico d hd2, zero_mul]
  rw [hzero] at hB'
  have hN : Tendsto (fun N : ℕ => (∑ k ∈ Ioc 0 N, lambdaClass d M k) / N) atTop
      (𝓝 (1 / (M.totient : ℝ))) := by
    have := hA.sub hB'
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    rw [lambdaClass_sum_eq d M hcop, sub_div, sum_div]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    ring
  have hfl : Tendsto (fun x : ℝ => (∑ k ∈ Ioc 0 ⌊x⌋₊, lambdaClass d M k) / (⌊x⌋₊ : ℝ)) atTop
      (𝓝 (1 / (M.totient : ℝ))) := hN.comp tendsto_nat_floor_atTop
  have := hfl.mul (tendsto_nat_floor_div_atTop (R := ℝ))
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [lambdaSum_one_eq]
  have hf : (⌊x⌋₊ : ℝ) ≠ 0 := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    exact_mod_cast (by omega : ⌊x⌋₊ ≠ 0)
  field_simp

end Main

/-- Version au premier de raccord : `x = p_{n+1}` (n-ième premier d'indice `n+1`), `n → ∞`. -/
theorem bt1_lambdaSum_one_tendsto_junction (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M]
    (hd2 : d ≠ 2) (hcop : M.Coprime d) :
    Tendsto (fun n : ℕ => lambdaSum d M 1 ((RHV3Lean.fnPrimeAtRank (n + 1) : ℕ) : ℝ)) atTop
      (𝓝 ((1 : ℝ) / (Nat.totient M))) := by
  have hmono : StrictMono RHV3Lean.fnPrimeAtRank := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h1 : Tendsto (fun n : ℕ => RHV3Lean.fnPrimeAtRank (n + 1)) atTop atTop :=
    hmono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => ((RHV3Lean.fnPrimeAtRank (n + 1) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h1
  exact (bt1_lambdaSum_one_tendsto d M hd2 hcop).comp h2

end RHClosure

assert_avoids RHClosure.bt1_lambdaSum_one_tendsto : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt1_lambdaSum_one_tendsto_junction : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis

#print axioms RHClosure.bt1_lambdaSum_one_tendsto
#print axioms RHClosure.bt1_lambdaSum_one_tendsto_junction

audit_external RHClosure.bt1_lambdaSum_one_tendsto
audit_external RHClosure.bt1_lambdaSum_one_tendsto_junction
