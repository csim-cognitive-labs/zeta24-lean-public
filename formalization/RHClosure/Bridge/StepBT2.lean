import Bridge.StepBS3

/-!
# E519 BT2 : convergence de `∑_{k ≤ x} Λ(k)/k − log x` (hypothèse `ha` de `primeError_one_tendsto_of_inputs`)

Route (ni Möbius, ni Axer, ni Newman) : l'identité de Chebyshev `∑_{n ≤ N} Λ(n)⌊N/n⌋ = log N!` donne
`N · ∑_{n ≤ N} Λ(n)/n = log N! + ∑_{n ≤ N} Λ(n) {N/n}`. Le premier terme est `N log N − N + O(log N)`
(Stirling de Mathlib). Le second, `(1/x) ∑ Λ(n){x/n}`, converge quand `ψ(x) ~ x` : on découpe en blocs
`x/(k+1) < n ≤ x/k` (k < K), où `{x/n} = x/n − k` est monotone, on applique la sommation d'Abel de Mathlib
sur chaque bloc, et `ψ(t) = t(1 + o(1))` (notre port PNT, `psi_div_tendsto`) donne la contribution
`x (log(1+1/k) − 1/(k+1))` à `δ x` près ; la queue `n ≤ x/K` est `≤ ψ(x/K)`. On conclut par un argument de
Cauchy explicite (somme `∑_k t_k` à reste télescopique `1/K`). La limite n'est pas identifiée (c'est `−γ`).
Seules entrées : Mathlib, notre port (`psi_div_tendsto`), `sum_log_eq_sum_vonMangoldt_floor` (BS3).
-/

attribute [-instance] complexPlace instSecondCountableTopologyComplex_lib instContinuousAddComplex_lib
  instValuativeArcComplex IsAICLocal.toIsDomain instIsAICLocal instIsAICOfIsAlgClosed
attribute [-simp] NeZero.ne

open ArithmeticFunction Finset Filter Real MeasureTheory
local notation "Lam" => ArithmeticFunction.vonMangoldt

namespace RHClosure

/-- coefficient of the block integral `t_k = log (1 + 1/k) - 1/(k+1)`. -/
noncomputable def bt2t (k : ℕ) : ℝ := Real.log (1 + 1 / (k : ℝ)) - 1 / ((k : ℝ) + 1)

theorem bt2t_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ bt2t k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 + 1 / (k : ℝ)) (by positivity)
  unfold bt2t
  have e : 1 - (1 + 1 / (k : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) := by
    field_simp
    ring
  linarith

theorem bt2t_le {k : ℕ} (hk : 1 ≤ k) : bt2t k ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.log_le_sub_one_of_pos (x := 1 + 1 / (k : ℝ)) (by positivity)
  unfold bt2t
  linarith

theorem bt2_block {x δ T : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) (hδ : 0 ≤ δ)
    (hT : ∀ t : ℝ, T ≤ t → |Chebyshev.psi t - t| ≤ δ * t) (ha : T ≤ x / ((k : ℝ) + 1)) :
    |∑ n ∈ Ioc ⌊x / ((k : ℝ) + 1)⌋₊ ⌊x / (k : ℝ)⌋₊, Lam n * Int.fract (x / (n : ℝ)) - x * bt2t k|
      ≤ 2 * δ * x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set a : ℝ := x / ((k : ℝ) + 1) with hadef
  set b : ℝ := x / (k : ℝ) with hbdef
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by
    rw [hadef, hbdef]
    exact div_le_div_of_nonneg_left hx.le hk' (by linarith)
  set f : ℝ → ℝ := fun t => x / t - k with hf
  have hderiv : ∀ t, 0 < t → HasDerivAt f (-(x / t ^ 2)) t := by
    intro t ht
    have h1 := (hasDerivAt_inv ht.ne').const_mul x
    have h2 := h1.sub_const (k : ℝ)
    convert h2 using 1
    · ext s; simp only [hf, div_eq_mul_inv]
    · field_simp
  have hdf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t := fun t ht =>
    (hderiv t (lt_of_lt_of_le ha0 ht.1)).differentiableAt
  have hdv : ∀ t ∈ Set.Icc a b, deriv f t = -(x / t ^ 2) := fun t ht =>
    (hderiv t (lt_of_lt_of_le ha0 ht.1)).deriv
  have hcont : ContinuousOn (fun t : ℝ => -(x / t ^ 2)) (Set.Icc a b) := by
    apply ContinuousOn.neg
    apply ContinuousOn.div continuousOn_const (continuousOn_pow 2)
    intro t ht
    exact pow_ne_zero 2 (lt_of_lt_of_le ha0 ht.1).ne'
  have hint : IntegrableOn (deriv f) (Set.Icc a b) := by
    have := hcont.integrableOn_Icc (μ := volume)
    exact this.congr_fun (fun t ht => (hdv t ht).symm) measurableSet_Icc
  have hAbel := sum_mul_eq_sub_sub_integral_mul (fun n : ℕ => Lam n) ha0.le hab hdf hint
  have hpsi : ∀ t : ℝ, ∑ j ∈ Icc 0 ⌊t⌋₊, Lam j = Chebyshev.psi t := fun t =>
    (Chebyshev.psi_eq_sum_Icc t).symm
  simp only [hpsi] at hAbel
  have hfb : f b = 0 := by
    simp only [hf, hbdef]; field_simp; ring
  have hfa : f a = 1 := by
    simp only [hf, hadef]; field_simp; ring
  have hsum : ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Lam n * Int.fract (x / (n : ℝ))
      = ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n * Lam n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    have hn1 : a < n := (Nat.floor_lt ha0.le).mp hn.1
    have hn2 : (n : ℝ) ≤ b := (Nat.le_floor_iff (by positivity)).mp hn.2
    have hnpos : (0 : ℝ) < n := lt_trans ha0 hn1
    have hfl : ⌊x / (n : ℝ)⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor
      · push_cast
        rw [le_div_iff₀ hnpos]
        rw [hbdef, le_div_iff₀ hk'] at hn2
        linarith
      · push_cast
        rw [div_lt_iff₀ hnpos]
        rw [hadef, div_lt_iff₀ (by positivity)] at hn1
        linarith
    rw [Int.fract, hfl]
    simp only [hf]
    push_cast
    ring
  have hJ : ∫ t in Set.Ioc a b, deriv f t * Chebyshev.psi t
      = - ∫ t in a..b, x / t ^ 2 * Chebyshev.psi t := by
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hdv t ⟨ht.1.le, ht.2⟩]
    ring
  rw [hJ, hfb, hfa] at hAbel
  rw [hsum, hAbel]
  have hg_int : IntegrableOn (fun t : ℝ => x / t ^ 2) (Set.Icc a b) := by
    have : ContinuousOn (fun t : ℝ => x / t ^ 2) (Set.Icc a b) := by
      apply ContinuousOn.div continuousOn_const (continuousOn_pow 2)
      intro t ht
      exact pow_ne_zero 2 (lt_of_lt_of_le ha0 ht.1).ne'
    exact this.integrableOn_Icc (μ := volume)
  have hJint : IntervalIntegrable (fun t : ℝ => x / t ^ 2 * Chebyshev.psi t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have := integrableOn_mul_sum_Icc (m := 0) (fun n : ℕ => Lam n) ha0.le hg_int
    simpa only [hpsi] using this
  have hInv : IntervalIntegrable (fun t : ℝ => x * t⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply continuousOn_inv₀.mono
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact (lt_of_lt_of_le ha0 ht.1).ne'
  have hlogv : ∫ t in a..b, x * t⁻¹ = x * Real.log (1 + 1 / (k : ℝ)) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 (lt_of_lt_of_le ha0 hab)]
    congr 2
    rw [hadef, hbdef]
    field_simp
  have hup : ∫ t in a..b, x / t ^ 2 * Chebyshev.psi t ≤ ∫ t in a..b, (1 + δ) * (x * t⁻¹) := by
    apply intervalIntegral.integral_mono_on hab hJint (hInv.const_mul (1 + δ))
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have h := (abs_le.mp (hT t (le_trans ha ht.1))).2
    have : Chebyshev.psi t ≤ (1 + δ) * t := by linarith
    calc x / t ^ 2 * Chebyshev.psi t ≤ x / t ^ 2 * ((1 + δ) * t) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (1 + δ) * (x * t⁻¹) := by field_simp
  have hlo : ∫ t in a..b, (1 - δ) * (x * t⁻¹) ≤ ∫ t in a..b, x / t ^ 2 * Chebyshev.psi t := by
    apply intervalIntegral.integral_mono_on hab (hInv.const_mul (1 - δ)) hJint
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
    have h := (abs_le.mp (hT t (le_trans ha ht.1))).1
    have : (1 - δ) * t ≤ Chebyshev.psi t := by linarith
    calc (1 - δ) * (x * t⁻¹) = x / t ^ 2 * ((1 - δ) * t) := by field_simp
      _ ≤ x / t ^ 2 * Chebyshev.psi t := mul_le_mul_of_nonneg_left this (by positivity)
  rw [intervalIntegral.integral_const_mul, hlogv] at hup hlo
  have hpa := abs_le.mp (hT a ha)
  have hxa : x * bt2t k = x * Real.log (1 + 1 / (k : ℝ)) - a := by
    unfold bt2t
    rw [hadef]
    field_simp
  have hlogle : Real.log (1 + 1 / (k : ℝ)) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (k : ℝ)) (by positivity)
    have h1 : 1 / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk']; exact_mod_cast hk
    linarith
  have hlogpos : 0 ≤ Real.log (1 + 1 / (k : ℝ)) :=
    Real.log_nonneg (by have : 0 ≤ 1 / (k : ℝ) := by positivity
                        linarith)
  have hax : a ≤ x := by
    rw [hadef]
    exact div_le_self hx.le (by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                                linarith)
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hδ hlogpos, mul_nonneg hδ hx.le, mul_nonneg hx.le hlogpos,
    mul_nonneg hδ ha0.le, mul_le_mul_of_nonneg_left hlogle hx.le, mul_le_mul_of_nonneg_left hlogle hδ,
    mul_le_mul_of_nonneg_left hax hδ, mul_nonneg (mul_nonneg hδ hx.le) hlogpos]


theorem bt2_partition {x : ℝ} (hx : 0 ≤ x) (g : ℕ → ℝ) : ∀ K : ℕ, 1 ≤ K →
    ∑ k ∈ Ico 1 K, ∑ n ∈ Ioc ⌊x / ((k : ℝ) + 1)⌋₊ ⌊x / (k : ℝ)⌋₊, g n
      = ∑ n ∈ Ioc ⌊x / (K : ℝ)⌋₊ ⌊x⌋₊, g n := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => simp [Finset.Ioc_self]
  | succ K hK ih =>
    rw [Finset.sum_Ico_succ_top hK, ih]
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have h1 : ⌊x / ((K : ℝ) + 1)⌋₊ ≤ ⌊x / (K : ℝ)⌋₊ :=
      Nat.floor_le_floor (div_le_div_of_nonneg_left hx hK' (by linarith))
    have h2 : ⌊x / (K : ℝ)⌋₊ ≤ ⌊x⌋₊ :=
      Nat.floor_le_floor (div_le_self hx (by exact_mod_cast hK))
    rw [add_comm, Finset.sum_Ioc_consecutive _ h1 h2]
    push_cast
    rfl


/-- the fractional part sum, normalised. -/
noncomputable def bt2E (x : ℝ) : ℝ :=
  (1 / x) * ∑ n ∈ Icc 1 ⌊x⌋₊, Lam n * Int.fract (x / (n : ℝ))

/-- partial sums of the block coefficients. -/
noncomputable def bt2c (K : ℕ) : ℝ := ∑ k ∈ Ico 1 K, bt2t k

theorem bt2_E_close {x δ T : ℝ} (hx : 0 < x) {K : ℕ} (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hT : ∀ t : ℝ, T ≤ t → |Chebyshev.psi t - t| ≤ δ * t) (hxK : T ≤ x / (K : ℝ)) :
    |bt2E x - bt2c K| ≤ (1 + δ) / K + 2 * δ * K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set g : ℕ → ℝ := fun n => Lam n * Int.fract (x / (n : ℝ)) with hg
  have hsplit : ∑ n ∈ Icc 1 ⌊x⌋₊, g n
      = ∑ n ∈ Ioc 0 ⌊x / (K : ℝ)⌋₊, g n + ∑ n ∈ Ioc ⌊x / (K : ℝ)⌋₊ ⌊x⌋₊, g n := by
    rw [Icc_one_eq_Ioc, Finset.sum_Ioc_consecutive _ (Nat.zero_le _)
      (Nat.floor_le_floor (div_le_self hx.le (by exact_mod_cast hK)))]
  have hblocks := bt2_partition hx.le g K hK
  have hg0 : ∀ n, 0 ≤ g n := fun n => mul_nonneg vonMangoldt_nonneg (Int.fract_nonneg _)
  have hgle : ∀ n, g n ≤ Lam n := fun n =>
    mul_le_of_le_one_right vonMangoldt_nonneg (Int.fract_lt_one _).le
  have htail0 : 0 ≤ ∑ n ∈ Ioc 0 ⌊x / (K : ℝ)⌋₊, g n := sum_nonneg fun n _ => hg0 n
  have htail1 : ∑ n ∈ Ioc 0 ⌊x / (K : ℝ)⌋₊, g n ≤ Chebyshev.psi (x / (K : ℝ)) := by
    unfold Chebyshev.psi
    exact sum_le_sum fun n _ => hgle n
  have hpsiK := (abs_le.mp (hT _ hxK)).2
  have hblk : ∀ k ∈ Ico 1 K,
      |∑ n ∈ Ioc ⌊x / ((k : ℝ) + 1)⌋₊ ⌊x / (k : ℝ)⌋₊, g n - x * bt2t k| ≤ 2 * δ * x := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    apply bt2_block hx hk.1 hδ hT
    refine le_trans hxK ?_
    apply div_le_div_of_nonneg_left hx.le (by positivity)
    have : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk.2
    exact this
  have hsumblk : |∑ k ∈ Ico 1 K, ∑ n ∈ Ioc ⌊x / ((k : ℝ) + 1)⌋₊ ⌊x / (k : ℝ)⌋₊, g n
      - x * bt2c K| ≤ 2 * δ * x * K := by
    have e : ∑ k ∈ Ico 1 K, ∑ n ∈ Ioc ⌊x / ((k : ℝ) + 1)⌋₊ ⌊x / (k : ℝ)⌋₊, g n - x * bt2c K
        = ∑ k ∈ Ico 1 K, (∑ n ∈ Ioc ⌊x / ((k : ℝ) + 1)⌋₊ ⌊x / (k : ℝ)⌋₊, g n - x * bt2t k) := by
      rw [Finset.sum_sub_distrib, bt2c, Finset.mul_sum]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ hblk).trans ?_
    rw [Nat.card_Ico, nsmul_eq_mul]
    have : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
    have h2 : 0 ≤ 2 * δ * x := by positivity
    nlinarith
  have hE : bt2E x - bt2c K
      = (1 / x) * (∑ n ∈ Icc 1 ⌊x⌋₊, g n - x * bt2c K) := by
    unfold bt2E
    field_simp
    rfl
  rw [hE, abs_mul, abs_of_pos (by positivity : 0 < 1 / x)]
  rw [hblocks] at hsumblk
  rw [hsplit]
  have hfin : |∑ n ∈ Ioc 0 ⌊x / (K : ℝ)⌋₊, g n + ∑ n ∈ Ioc ⌊x / (K : ℝ)⌋₊ ⌊x⌋₊, g n - x * bt2c K|
      ≤ (1 + δ) * x / K + 2 * δ * x * K := by
    have h1 : ∑ n ∈ Ioc 0 ⌊x / (K : ℝ)⌋₊, g n ≤ (1 + δ) * x / K := by
      have : Chebyshev.psi (x / (K : ℝ)) ≤ x / K + δ * (x / K) := by linarith
      calc _ ≤ Chebyshev.psi (x / (K : ℝ)) := htail1
        _ ≤ _ := this
        _ = (1 + δ) * x / K := by ring
    calc _ = |∑ n ∈ Ioc 0 ⌊x / (K : ℝ)⌋₊, g n
          + (∑ n ∈ Ioc ⌊x / (K : ℝ)⌋₊ ⌊x⌋₊, g n - x * bt2c K)| := by ring_nf
      _ ≤ |∑ n ∈ Ioc 0 ⌊x / (K : ℝ)⌋₊, g n| + |∑ n ∈ Ioc ⌊x / (K : ℝ)⌋₊ ⌊x⌋₊, g n - x * bt2c K| :=
          abs_add_le _ _
      _ ≤ _ := by
          rw [abs_of_nonneg htail0]
          linarith
  calc 1 / x * _ ≤ 1 / x * ((1 + δ) * x / K + 2 * δ * x * K) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = (1 + δ) / K + 2 * δ * K := by field_simp


theorem bt2c_succ {K : ℕ} (hK : 1 ≤ K) : bt2c (K + 1) = bt2c K + bt2t K := by
  unfold bt2c
  exact Finset.sum_Ico_succ_top hK _

theorem bt2c_mono : Monotone bt2c := by
  apply monotone_nat_of_le_succ
  intro K
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [bt2c]
  · rw [bt2c_succ hK]
    linarith [bt2t_nonneg hK]

theorem bt2c_tail {K : ℕ} (hK : 1 ≤ K) : ∀ K' : ℕ, K ≤ K' →
    bt2c K' ≤ bt2c K + 1 / (K : ℝ) - 1 / (K' : ℝ) := by
  intro K' hK'
  induction K', hK' using Nat.le_induction with
  | base => simp
  | succ K' hK' ih =>
    have h1 : 1 ≤ K' := le_trans hK hK'
    rw [bt2c_succ h1]
    have := bt2t_le h1
    push_cast
    linarith

theorem bt2c_bdd : BddAbove (Set.range bt2c) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨K', rfl⟩
  rcases Nat.eq_zero_or_pos K' with rfl | hK'
  · simp [bt2c]
  · have h := bt2c_tail (K := 1) le_rfl K' hK'
    have h0 : bt2c 1 = 0 := by simp [bt2c]
    have : (0 : ℝ) ≤ 1 / (K' : ℝ) := by positivity
    simp only [Nat.cast_one, div_one] at h
    linarith

theorem bt2_limit_exists : ∃ L : ℝ, Tendsto bt2E atTop (nhds L) := by
  refine ⟨⨆ K, bt2c K, ?_⟩
  set L : ℝ := ⨆ K, bt2c K with hL
  have hle : ∀ K, bt2c K ≤ L := fun K => le_ciSup bt2c_bdd K
  have hge : ∀ K : ℕ, 1 ≤ K → L ≤ bt2c K + 1 / (K : ℝ) := by
    intro K hK
    apply ciSup_le
    intro K'
    rcases le_total K' K with h | h
    · have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
      linarith [bt2c_mono h]
    · have := bt2c_tail hK K' h
      have : (0 : ℝ) ≤ 1 / (K' : ℝ) := by positivity
      linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hKε⟩ := exists_nat_gt (5 / ε)
  have hK1 : 1 ≤ K := by
    by_contra h
    have : K = 0 := by omega
    subst this
    have : 0 < 5 / ε := by positivity
    simp at hKε
    linarith
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hKε' : 5 / (K : ℝ) < ε := by
    rw [div_lt_iff₀ hKpos]
    rw [div_lt_iff₀ hε] at hKε
    linarith
  set δ : ℝ := 1 / ((K : ℝ) ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    nlinarith
  have hpsi := psi_div_tendsto
  rw [Metric.tendsto_atTop] at hpsi
  obtain ⟨T0, hT0⟩ := hpsi δ hδ0
  set T : ℝ := max T0 1 with hTdef
  have hT : ∀ t : ℝ, T ≤ t → |Chebyshev.psi t - t| ≤ δ * t := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
    have ht0 : 0 < t := by linarith
    have h := hT0 t (le_trans (le_max_left _ _) ht)
    rw [Real.dist_eq] at h
    have : Chebyshev.psi t - t = (Chebyshev.psi t / t - 1) * t := by field_simp
    rw [this, abs_mul, abs_of_pos ht0]
    exact mul_le_mul_of_nonneg_right h.le ht0.le
  refine ⟨K * T, fun x hx => ?_⟩
  have hT1 : 1 ≤ T := le_max_right _ _
  have hxpos : 0 < x := by
    have : (0 : ℝ) < K * T := by positivity
    linarith
  have hxK : T ≤ x / (K : ℝ) := by
    rw [le_div_iff₀ hKpos]
    linarith
  have h1 := bt2_E_close hxpos hK1 hδ0.le hT hxK
  have h2 := hle K
  have h3 := hge K hK1
  rw [Real.dist_eq]
  have e : 2 * δ * K = 2 / K := by
    rw [hδ]; field_simp
  have e2 : (1 + δ) / K ≤ 2 / K := by
    apply div_le_div_of_nonneg_right (by linarith) hKpos.le
  have h4 := abs_le.mp h1
  have : 3 / (K : ℝ) + 2 / K = 5 / K := by ring
  have h5 : 1 / (K : ℝ) + 2 / K + 2 / K = 5 / K := by ring
  have h6 : (1 : ℝ) / K ≥ 0 := by positivity
  rw [abs_lt]
  have e3 : (2 : ℝ) / K = 2 * (1 / K) := by ring
  have e4 : (5 : ℝ) / K = 5 * (1 / K) := by ring
  constructor <;> nlinarith [h4.1, h4.2, e, e2, h2, h3, hKε', e3, e4]


theorem bt2_mertens_identity {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 N, Lam k / (k : ℝ) = Real.log (N.factorial : ℝ) / N + bt2E (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ n ∈ Icc 1 N, Lam n * ((N : ℝ) / n)
      = Real.log (N.factorial : ℝ) + ∑ n ∈ Icc 1 N, Lam n * Int.fract ((N : ℝ) / n) := by
    rw [← Real.sum_log_eq_log_factorial, sum_log_eq_sum_vonMangoldt_floor, Icc_one_eq_Ioc,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hfl : (((N / n : ℕ) : ℕ) : ℝ) = (⌊(N : ℝ) / n⌋ : ℝ) := by
      rw [← Nat.floor_div_eq_div (K := ℝ) N n]
      have := Int.natCast_floor_eq_floor (a := (N : ℝ) / n) (by positivity)
      rw [← this]
      simp
    rw [← mul_add, hfl, Int.floor_add_fract]
  have h2 : ∑ k ∈ Icc 1 N, Lam k / (k : ℝ) = (1 / (N : ℝ)) * ∑ n ∈ Icc 1 N, Lam n * ((N : ℝ) / n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have : (0 : ℝ) < n := by
      have := (Finset.mem_Icc.mp hn).1
      exact_mod_cast this
    field_simp
  rw [h2, h1]
  unfold bt2E
  rw [Nat.floor_natCast]
  field_simp

theorem bt2_stirling_upper (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n.factorial : ℕ) : ℝ) ≤ n * Real.log n - n + (1 + Real.log n / 2) := by
  obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
  have S : Real.log (Stirling.stirlingSeq (c + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le c)
  have o : Real.log (Stirling.stirlingSeq 1) = 1 - Real.log 2 / 2 := by
    rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_pos 1).ne'
      (Real.sqrt_pos.2 (by norm_num)).ne', Real.log_exp, Real.log_sqrt (by norm_num)]
  have f := Stirling.log_stirlingSeq_formula (c + 1)
  have hx : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos c)
  have e1 : Real.log (2 * ((c + 1 : ℕ) : ℝ)) = Real.log 2 + Real.log ((c + 1 : ℕ) : ℝ) :=
    Real.log_mul (by norm_num) hx.ne'
  have e2 : Real.log (((c + 1 : ℕ) : ℝ) / Real.exp 1) = Real.log ((c + 1 : ℕ) : ℝ) - 1 := by
    rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [e1, e2] at f
  linarith

theorem bt2_logfact_tendsto :
    Tendsto (fun N : ℕ => Real.log (N.factorial : ℝ) / N - Real.log N) atTop (nhds (-1)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ) / N) atTop (nhds 0) := by
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact this.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (nhds 0) := by
    exact tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hup : Tendsto (fun N : ℕ => -1 + (1 / (N : ℝ) + (1 / 2) * (Real.log N / N))) atTop
      (nhds (-1)) := by
    have := ((hinv.add (hlog.const_mul (1 / 2 : ℝ))).const_add (-1 : ℝ))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h := Stirling.le_log_factorial_stirling (n := N) (by omega)
    have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have hc : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    rw [show Real.log (N.factorial : ℝ) / N - Real.log N
      = (Real.log (N.factorial : ℝ) - N * Real.log N) / N by field_simp]
    rw [le_div_iff₀ hN']
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h := bt2_stirling_upper N hN
    rw [show Real.log (N.factorial : ℝ) / N - Real.log N
      = (Real.log (N.factorial : ℝ) - N * Real.log N) / N by field_simp]
    rw [div_le_iff₀ hN']
    have : (-1 + (1 / (N : ℝ) + 1 / 2 * (Real.log N / N))) * N = -N + 1 + Real.log N / 2 := by
      field_simp
      ring
    rw [this]
    linarith

/-- **BT2 (cible a).** Convergence de `∑_{k ≤ x} Λ(k)/k − log x`. -/
theorem bt2_mertens_converges :
    ∃ a : ℝ, Tendsto (fun x : ℝ => ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
      ArithmeticFunction.vonMangoldt k / k - Real.log x) atTop (nhds a) := by
  obtain ⟨L, hL⟩ := bt2_limit_exists
  have hLn : Tendsto (fun N : ℕ => bt2E (N : ℝ)) atTop (nhds L) :=
    hL.comp tendsto_natCast_atTop_atTop
  have hnat : Tendsto (fun N : ℕ => ∑ k ∈ Icc 1 N, Lam k / (k : ℝ) - Real.log N) atTop
      (nhds (-1 + L)) := by
    refine (bt2_logfact_tendsto.add hLn).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [bt2_mertens_identity hN]
    ring
  refine ⟨-1 + L, ?_⟩
  have h1 : Tendsto (fun x : ℝ => ∑ k ∈ Icc 1 ⌊x⌋₊, Lam k / (k : ℝ) - Real.log (⌊x⌋₊ : ℝ)) atTop
      (nhds (-1 + L)) := hnat.comp tendsto_nat_floor_atTop
  have h2 : Tendsto (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ) - Real.log x) atTop (nhds 0) := by
    have hq : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (nhds 1) := tendsto_nat_floor_div_atTop
    have := (Real.continuousAt_log (one_ne_zero)).tendsto.comp hq
    rw [Real.log_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have hf : (0 : ℝ) < ⌊x⌋₊ := by
      exact_mod_cast (Nat.floor_pos.mpr hx)
    simp only [Function.comp]
    rw [Real.log_div hf.ne' hx0.ne']
  have := h1.add h2
  simp only [add_zero] at this
  refine this.congr' ?_
  filter_upwards with x
  ring

end RHClosure

assert_avoids RHClosure.bt2_mertens_converges : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt2_limit_exists : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt2_block : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis

#print axioms RHClosure.bt2_mertens_converges
#print axioms RHClosure.bt2_limit_exists
#print axioms RHClosure.bt2_block

audit_external RHClosure.bt2_mertens_converges
audit_external RHClosure.bt2_limit_exists
audit_external RHClosure.bt2_block
