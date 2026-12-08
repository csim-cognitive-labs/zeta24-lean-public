import Bridge.StepBM2
import Bridge.StepBE
import Bridge.StepZ
import Bridge.StepAK
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum

open Complex Finset Filter Topology ArithmeticFunction

attribute [-instance] complexPlace instSecondCountableTopologyComplex_lib instContinuousAddComplex_lib
  instValuativeArcComplex
attribute [-instance] IsAICLocal.toIsDomain instIsAICLocal instIsAICOfIsAlgClosed

/-!
# E518 (BS2) : plafond borné de `primeError`, échelon L1 (exposant 0), sans théorème externe

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E518_UNE_LIMITE_LOCALE_A_NOUS_ECHELLE_L0_L1_L2_20261205.md`.
Les définitions `primeError`, `lambdaSum`, `lambdaClass`, `logDerivMean`, `chiK`, `quadTwist` du paquet externe GRH
(Levent Alpöge avec Claude, Apache 2.0) sont gardées ; aucun de leurs théorèmes n'est appelé.

Route (Mertens en progression arithmétique, version de Shapiro).
(1) `λ(ν) = Λ(ν)·1[ν ≡ 1 (M)]·(1 − χ_K(ν))` se développe sur les caractères `ξ` modulo `M` :
`λ = φ(M)⁻¹ Σ_ξ (ξ − quadTwist ξ d) Λ` (`residueClass_apply` de Mathlib, `own_quadTwist_apply`).
(2) Pour `ψ ≠ 1` : `Σ_{n ≤ X} ψ(n)Λ(n)/n` est borné. On écrit `Λ * 1 = log` : `Σ ψ(n) log n/n = Σ_d (ψ(d)Λ(d)/d) · Σ_{m ≤ X/d} ψ(m)/m`.
Les sommes partielles de `ψ` sont bornées (Pólya--Vinogradov, notre `own_polya_vinogradov`), donc `Σ_{m ≤ y} ψ(m)/m = L + O(1/y)`
(Abel discret) ; `L = L(1, ψ) ≠ 0` (`LFunction_apply_one_ne_zero`, `differentiable_LFunction`, passage `s → 1+`) ; le membre de
gauche est borné (Abel, `log n/n` décroissant) ; l'erreur est `O(ψ(X)/X) = O(1)` (Tchebychev de Mathlib).
(3) Pour `ψ = 1` : Mertens `Σ_{n ≤ X} Λ(n)/n = log X + O(1)` par `Λ * 1 = log`, `sum_log_le`, `le_sum_log`, `psi_le_const_mul_self`,
moins les puissances de premiers divisant `M` (somme bornée par `Σ_{p | M} log p`).
(4) `quadTwist ξ d ≠ 1` pour `d ≠ 2` premier avec `M` (`own_quadTwist_ne_one`). Donc `Σ_{ν ≤ X} λ(ν)/ν = log X/φ(M) + O(1)` ;
`lambdaSum 1 ≥ 0` (`own_lambdaClass_nonneg_and_abs_le`) ; `primeError ≤ C`.
-/

namespace RHClosure

/-- Abel discret : blocs bornés, poids décroissant positif. -/
theorem bs2_abel_block (c : ℕ → ℂ) (f : ℕ → ℝ) (a : ℕ) (B : ℝ)
    (hB : ∀ m n, ‖∑ k ∈ Ico m n, c k‖ ≤ B)
    (hf : ∀ k, a ≤ k → f (k + 1) ≤ f k) (hf0 : ∀ k, a ≤ k → 0 ≤ f k) (b : ℕ) :
    ‖∑ k ∈ Ico a b, c k * (f k : ℂ)‖ ≤ B * f a := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 0)
  by_cases hab : a ≤ b
  · have key : ∀ b, a ≤ b → ‖∑ k ∈ Ico a b, c k * (f k : ℂ) - (∑ k ∈ Ico a b, c k) * (f b : ℂ)‖
        ≤ B * (f a - f b) := by
      intro b hb
      induction b, hb using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        have e : ∑ k ∈ Ico a (b + 1), c k * (f k : ℂ) - (∑ k ∈ Ico a (b + 1), c k) * (f (b + 1) : ℂ)
            = (∑ k ∈ Ico a b, c k * (f k : ℂ) - (∑ k ∈ Ico a b, c k) * (f b : ℂ))
              + (∑ k ∈ Ico a (b + 1), c k) * ((f b : ℂ) - (f (b + 1) : ℂ)) := by
          rw [Finset.sum_Ico_succ_top hb, Finset.sum_Ico_succ_top hb]
          ring
        rw [e]
        have h1 : ‖(∑ k ∈ Ico a (b + 1), c k) * ((f b : ℂ) - (f (b + 1) : ℂ))‖ ≤ B * (f b - f (b + 1)) := by
          rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (hf b hb))]
          exact mul_le_mul_of_nonneg_right (hB _ _) (sub_nonneg.mpr (hf b hb))
        calc _ ≤ ‖∑ k ∈ Ico a b, c k * (f k : ℂ) - (∑ k ∈ Ico a b, c k) * (f b : ℂ)‖ + _ :=
              norm_add_le _ _
          _ ≤ B * (f a - f b) + B * (f b - f (b + 1)) := add_le_add ih h1
          _ = B * (f a - f (b + 1)) := by ring
    have h2 := key b hab
    have h3 : ‖(∑ k ∈ Ico a b, c k) * (f b : ℂ)‖ ≤ B * f b := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have : 0 ≤ f b := hf0 b hab
      rw [abs_of_nonneg this]
      exact mul_le_mul_of_nonneg_right (hB _ _) this
    calc ‖∑ k ∈ Ico a b, c k * (f k : ℂ)‖
        = ‖(∑ k ∈ Ico a b, c k * (f k : ℂ) - (∑ k ∈ Ico a b, c k) * (f b : ℂ))
            + (∑ k ∈ Ico a b, c k) * (f b : ℂ)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ B * (f a - f b) + B * f b := add_le_add h2 h3
      _ = B * f a := by ring
  · rw [Finset.Ico_eq_empty (by omega)]
    simp only [sum_empty, norm_zero]
    exact mul_nonneg hB0 (hf0 a le_rfl)

/-- Queue de la série pondérée par `(k^s)⁻¹`, `s ≥ 1`. -/
theorem bs2_tail_rpow (c : ℕ → ℂ) (B : ℝ) (hB : ∀ m n, ‖∑ k ∈ Ico m n, c k‖ ≤ B)
    {s : ℝ} (hs : 1 ≤ s) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ‖∑ k ∈ Ico a b, c k * (((k : ℝ) ^ s)⁻¹ : ℝ)‖ ≤ B * ((a : ℝ) ^ s)⁻¹ := by
  refine bs2_abel_block c (fun k => ((k : ℝ) ^ s)⁻¹) a B hB ?_ ?_ b
  · intro k hk
    have hk1 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le ha hk)
    have : (k : ℝ) ^ s ≤ ((k + 1 : ℕ) : ℝ) ^ s :=
      Real.rpow_le_rpow hk1.le (by push_cast; linarith) (by linarith)
    exact inv_anti₀ (Real.rpow_pos_of_pos hk1 s) this
  · intro k hk
    have hk1 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le ha hk)
    exact (inv_pos.mpr (Real.rpow_pos_of_pos hk1 s)).le

theorem bs2_cpow_real (k : ℕ) (s : ℝ) :
    (k : ℂ) ^ (s : ℂ) = (((k : ℝ) ^ s : ℝ) : ℂ) := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg k)]

theorem bs2_Lval {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (B : ℝ)
    (hB : ∀ m n : ℕ, ‖∑ k ∈ Ico m n, χ (k : ZMod N)‖ ≤ B) :
    ∃ L : ℂ, L ≠ 0 ∧ ∀ m : ℕ,
      ‖L - ∑ k ∈ Ico 1 (m + 1), χ (k : ZMod N) / (k : ℂ)‖ ≤ B / (m + 1) := by
  set c : ℕ → ℂ := fun k => χ (k : ZMod N) with hc
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 0)
  -- partial sums
  set S : ℕ → ℂ := fun m => ∑ k ∈ Ico 1 (m + 1), c k / (k : ℂ) with hS
  have hdiff : ∀ m n, m ≤ n → ‖S n - S m‖ ≤ B / (m + 1) := by
    intro m n hmn
    have e : S n - S m = ∑ k ∈ Ico (m + 1) (n + 1), c k * (((k : ℝ) ^ (1 : ℝ))⁻¹ : ℝ) := by
      simp only [hS]
      rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ m + 1 by omega) (show m + 1 ≤ n + 1 by omega)]
      rw [add_sub_cancel_left]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.rpow_one]; push_cast; rw [div_eq_mul_inv]
    rw [e]
    have := bs2_tail_rpow c B hB (le_refl (1 : ℝ)) (a := m + 1) (by omega) (n + 1)
    simpa [Real.rpow_one, div_eq_mul_inv] using this
  have hcau : CauchySeq S := by
    refine cauchySeq_of_le_tendsto_0 (fun N => B / (N + 1)) ?_ ?_
    · intro n m N hn hm
      rw [dist_eq_norm]
      rcases le_total n m with h | h
      · rw [norm_sub_rev]
        calc _ ≤ B / (n + 1) := hdiff n m h
          _ ≤ B / (N + 1) := by
            apply div_le_div_of_nonneg_left hB0 (by positivity)
            have : (N : ℝ) ≤ n := by exact_mod_cast hn
            linarith
      · calc _ ≤ B / (m + 1) := hdiff m n h
          _ ≤ B / (N + 1) := by
            apply div_le_div_of_nonneg_left hB0 (by positivity)
            have : (N : ℝ) ≤ m := by exact_mod_cast hm
            linarith
    · have := (tendsto_const_div_atTop_nhds_zero_nat B).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, add_comm] using this
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  have hLb : ∀ m : ℕ, ‖L - S m‖ ≤ B / (m + 1) := by
    intro m
    have h1 : Tendsto (fun n => ‖S n - S m‖) atTop (𝓝 ‖L - S m‖) :=
      (hL.sub_const (S m)).norm
    exact le_of_tendsto h1 (Filter.eventually_atTop.mpr ⟨m, fun n hn => hdiff m n hn⟩)
  refine ⟨L, ?_, hLb⟩
  -- L = LFunction χ 1
  have hdf : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hne := DirichletCharacter.LFunction_apply_one_ne_zero hχ
  suffices hEq : DirichletCharacter.LFunction χ 1 = L by rw [← hEq]; exact hne
  have key : ∀ m : ℕ, ‖DirichletCharacter.LFunction χ 1 - L‖ ≤ 2 * (B / (m + 1)) := by
    intro m
    set g : ℝ → ℝ := fun s => ‖DirichletCharacter.LFunction χ (s : ℂ) - L‖ with hg
    set Sm : ℝ → ℂ := fun s => ∑ k ∈ Ico 1 (m + 1), c k * (((k : ℝ) ^ s)⁻¹ : ℝ) with hSm
    set h : ℝ → ℝ := fun s => ‖Sm s - Sm 1‖ + 2 * (B / (m + 1)) with hh
    have hgc : Continuous g := by
      refine (Continuous.norm ?_)
      exact (hdf.continuous.comp Complex.continuous_ofReal).sub continuous_const
    have hhc : Continuous h := by
      refine (Continuous.add ?_ continuous_const)
      refine Continuous.norm (Continuous.sub ?_ continuous_const)
      refine continuous_finsetSum _ fun k hk => ?_
      refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
      have hk1 : (0 : ℝ) < k := by
        have := (Finset.mem_Ico.mp hk).1
        exact_mod_cast this
      exact (Continuous.inv₀ (Real.continuous_const_rpow hk1.ne') fun s => (Real.rpow_pos_of_pos hk1 s).ne')
    have hle : ∀ᶠ s in 𝓝[>] (1 : ℝ), g s ≤ h s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs1 : (1 : ℝ) < s := hs
      have hre : 1 < (s : ℂ).re := by simpa using hs1
      have hsum : HasSum (LSeries.term (fun n => χ (n : ZMod N)) (s : ℂ))
          (LSeries (fun n => χ (n : ZMod N)) (s : ℂ)) :=
        (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hre).hasSum
      have hLs : DirichletCharacter.LFunction χ (s : ℂ) = LSeries (fun n => χ (n : ZMod N)) (s : ℂ) :=
        DirichletCharacter.LFunction_eq_LSeries χ hre
      -- tail bound
      have hterm : ∀ k : ℕ, LSeries.term (fun n => χ (n : ZMod N)) (s : ℂ) k
          = if k = 0 then 0 else c k * (((k : ℝ) ^ s)⁻¹ : ℝ) := by
        intro k
        by_cases hk : k = 0
        · simp [hk]
        · rw [LSeries.term_of_ne_zero hk, if_neg hk, bs2_cpow_real, div_eq_mul_inv]
          push_cast; rfl
      have hpart : ∀ n : ℕ, m + 1 ≤ n →
          ‖∑ k ∈ range n, LSeries.term (fun n => χ (n : ZMod N)) (s : ℂ) k - Sm s‖
            ≤ B * (((m + 1 : ℕ) : ℝ) ^ s)⁻¹ := by
        intro n hn
        have e1 : ∑ k ∈ range n, LSeries.term (fun n => χ (n : ZMod N)) (s : ℂ) k
            = ∑ k ∈ Ico 1 n, c k * (((k : ℝ) ^ s)⁻¹ : ℝ) := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
          rw [LSeries.term_zero, zero_add]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [hterm, if_neg (by have := (Finset.mem_Ico.mp hk).1; omega)]
        rw [e1, hSm]
        simp only
        rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ m + 1 by omega) hn, add_sub_cancel_left]
        exact bs2_tail_rpow c B hB hs1.le (a := m + 1) (by omega) n
      have hlim : Tendsto (fun n => ‖∑ k ∈ range n, LSeries.term (fun n => χ (n : ZMod N)) (s : ℂ) k - Sm s‖)
          atTop (𝓝 ‖LSeries (fun n => χ (n : ZMod N)) (s : ℂ) - Sm s‖) :=
        ((hsum.tendsto_sum_nat).sub_const (Sm s)).norm
      have htail : ‖LSeries (fun n => χ (n : ZMod N)) (s : ℂ) - Sm s‖ ≤ B * (((m + 1 : ℕ) : ℝ) ^ s)⁻¹ :=
        le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨m + 1, hpart⟩)
      have hpow : (((m + 1 : ℕ) : ℝ) ^ s)⁻¹ ≤ 1 / (m + 1) := by
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ s := by
          simpa using Real.rpow_le_rpow_of_exponent_le (x := ((m + 1 : ℕ) : ℝ))
            (by exact_mod_cast Nat.succ_pos m) hs1.le
        have := inv_anti₀ (by positivity) h1
        simpa using this
      have hSm1 : Sm 1 = S m := by
        simp only [hSm, hS, Real.rpow_one]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; rw [div_eq_mul_inv]
      simp only [hg, hh]
      rw [hLs]
      calc ‖LSeries (fun n => χ (n : ZMod N)) (s : ℂ) - L‖
          = ‖(LSeries (fun n => χ (n : ZMod N)) (s : ℂ) - Sm s) + (Sm s - Sm 1) + (S m - L)‖ := by
            rw [hSm1]; congr 1; ring
        _ ≤ ‖(LSeries (fun n => χ (n : ZMod N)) (s : ℂ) - Sm s) + (Sm s - Sm 1)‖ + ‖S m - L‖ :=
            norm_add_le _ _
        _ ≤ (‖LSeries (fun n => χ (n : ZMod N)) (s : ℂ) - Sm s‖ + ‖Sm s - Sm 1‖) + ‖S m - L‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ B * (1 / (m + 1)) + ‖Sm s - Sm 1‖ + B / (m + 1) := by
            rw [norm_sub_rev (S m) L]
            have := mul_le_mul_of_nonneg_left hpow hB0
            linarith [hLb m, htail]
        _ = ‖Sm s - Sm 1‖ + 2 * (B / (m + 1)) := by ring
    have hT1 : Tendsto g (𝓝[>] (1 : ℝ)) (𝓝 (g 1)) :=
      (hgc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hT2 : Tendsto h (𝓝[>] (1 : ℝ)) (𝓝 (h 1)) :=
      (hhc.tendsto 1).mono_left nhdsWithin_le_nhds
    have := le_of_tendsto_of_tendsto hT1 hT2 hle
    have hh1 : h 1 = 2 * (B / (m + 1)) := by simp [hh]
    simpa [hg, hh1] using this
  have hlim0 : Tendsto (fun m : ℕ => 2 * (B / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat B).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, add_comm] using this.const_mul 2
  have hz : ‖DirichletCharacter.LFunction χ 1 - L‖ ≤ 0 := ge_of_tendsto' hlim0 key
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

/-- Les blocs de `χ` sont bornés (Pólya--Vinogradov, notre preuve BA2). -/
theorem bs2_block {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ B : ℝ, ∀ m n : ℕ, ‖∑ k ∈ Ico m n, χ (k : ZMod N)‖ ≤ B := by
  set D := 2 * √(N : ℝ) * (1 + Real.log N) with hD
  have hP : ∀ n : ℕ, ‖∑ k ∈ range n, χ (k : ZMod N)‖ ≤ D + 1 := by
    intro n
    have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (own_polya_vinogradov hχ 0)
    cases n with
    | zero => simp; linarith
    | succ X =>
      have e : ∀ X : ℕ, ∑ k ∈ range (X + 1), χ (k : ZMod N)
          = χ ((0 : ℕ) : ZMod N) + ∑ k ∈ Ioc 0 X, χ (k : ZMod N) := by
        intro X
        induction X with
        | zero => rw [Finset.Ioc_self]; simp
        | succ X ih => rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top (by omega)]; ring
      rw [e]
      calc _ ≤ ‖χ ((0 : ℕ) : ZMod N)‖ + ‖∑ k ∈ Ioc 0 X, χ (k : ZMod N)‖ := norm_add_le _ _
        _ ≤ 1 + D := add_le_add (DirichletCharacter.norm_le_one _ _) (own_polya_vinogradov hχ X)
        _ = D + 1 := by ring
  refine ⟨2 * (D + 1), fun m n => ?_⟩
  by_cases h : m ≤ n
  · rw [Finset.sum_Ico_eq_sub _ h]
    calc _ ≤ ‖∑ k ∈ range n, χ (k : ZMod N)‖ + ‖∑ k ∈ range m, χ (k : ZMod N)‖ := norm_sub_le _ _
      _ ≤ (D + 1) + (D + 1) := add_le_add (hP n) (hP m)
      _ = 2 * (D + 1) := by ring
  · rw [Finset.Ico_eq_empty (by omega)]
    simp only [sum_empty, norm_zero]
    have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (own_polya_vinogradov hχ 0)
    linarith

open ArithmeticFunction in
/-- Identité de Shapiro : `Σ χ(n) log n / n = Σ_d (χ(d)Λ(d)/d) · Σ_{m ≤ X/d} χ(m)/m`. -/
theorem bs2_identity {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (X : ℕ) :
    ∑ n ∈ Ioc 0 X, χ (n : ZMod N) * (Real.log n : ℂ) / (n : ℂ)
      = ∑ d ∈ Ioc 0 X, (χ (d : ZMod N) * (vonMangoldt d : ℂ) / (d : ℂ)) *
          ∑ m ∈ Ioc 0 (X / d), χ (m : ZMod N) / (m : ℂ) := by
  let f : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else χ (n : ZMod N) * (vonMangoldt n : ℂ) / (n : ℂ), by simp⟩
  let g : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else χ (n : ZMod N) / (n : ℂ), by simp⟩
  have hfg : ∀ n, (f * g) n = χ (n : ZMod N) * (Real.log n : ℂ) / (n : ℂ) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)]
    have : ∀ d ∈ n.divisors, f d * g (n / d)
        = χ (n : ZMod N) / (n : ℂ) * (vonMangoldt d : ℂ) := by
      intro d hd
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := by rintro rfl; simp at hd
      obtain ⟨e, he⟩ := hdn
      have he0 : e ≠ 0 := by rintro rfl; simp at he; exact hn he
      have hq : n / d = e := by rw [he]; exact Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0)
      have f1 : f d = χ (d : ZMod N) * (vonMangoldt d : ℂ) / (d : ℂ) := if_neg hd0
      have g1 : g (n / d) = χ (e : ZMod N) / (e : ℂ) := by
        show (if n / d = 0 then 0 else _) = _
        rw [hq, if_neg he0]
      rw [f1, g1, he]
      push_cast
      have : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
      have : (e : ℂ) ≠ 0 := by exact_mod_cast he0
      rw [map_mul]
      field_simp
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    have hs : ∑ d ∈ n.divisors, (vonMangoldt d : ℂ) = (Real.log n : ℂ) := by
      rw [← Complex.ofReal_sum, vonMangoldt_sum]
    rw [hs]; ring
  have h1 := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f g X
  have h2 : ∀ n ∈ Ioc 0 X, (f * g) n = χ (n : ZMod N) * (Real.log n : ℂ) / (n : ℂ) := fun n _ => hfg n
  rw [Finset.sum_congr rfl h2] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := by have := (Finset.mem_Ioc.mp hd).1; omega
  have f1 : f d = χ (d : ZMod N) * (vonMangoldt d : ℂ) / (d : ℂ) := if_neg hd0
  rw [f1]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : m ≠ 0 := by have := (Finset.mem_Ioc.mp hm).1; omega
  exact (if_neg hm0)

theorem bs2_logsum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (B : ℝ)
    (hB : ∀ m n : ℕ, ‖∑ k ∈ Ico m n, χ (k : ZMod N)‖ ≤ B) (X : ℕ) :
    ‖∑ n ∈ Ioc 0 X, χ (n : ZMod N) * (Real.log n : ℂ) / (n : ℂ)‖ ≤ 2 + B := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 0)
  have hf1 : ∀ k : ℕ, Real.log k / k ≤ 1 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [div_le_one hk']
      exact (Real.log_le_sub_one_of_pos hk').trans (by linarith)
  have hconv : ∀ n ∈ Ioc 0 X, χ (n : ZMod N) * (Real.log n : ℂ) / (n : ℂ)
      = χ (n : ZMod N) * ((Real.log n / n : ℝ) : ℂ) := by
    intro n _
    push_cast; ring
  rw [Finset.sum_congr rfl hconv]
  have hIoc : Ioc 0 X = Ico 1 (X + 1) := by ext k; simp; omega
  rw [hIoc]
  have hterm : ∀ k : ℕ, ‖χ (k : ZMod N) * ((Real.log k / k : ℝ) : ℂ)‖ ≤ 1 := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h0 : 0 ≤ Real.log k / k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact div_nonneg (Real.log_natCast_nonneg k) (Nat.cast_nonneg k)
    rw [abs_of_nonneg h0]
    calc _ ≤ 1 * 1 := mul_le_mul (DirichletCharacter.norm_le_one _ _) (hf1 k) h0 zero_le_one
      _ = 1 := one_mul 1
  by_cases hX : 2 ≤ X
  · rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ 3 by omega) (show 3 ≤ X + 1 by omega)]
    have h1 : ‖∑ k ∈ Ico (1:ℕ) 3, χ (k : ZMod N) * ((Real.log k / k : ℝ) : ℂ)‖ ≤ 2 := by
      calc _ ≤ ∑ k ∈ Ico (1:ℕ) 3, ‖χ (k : ZMod N) * ((Real.log k / k : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Ico (1:ℕ) 3, (1 : ℝ) := Finset.sum_le_sum fun k _ => hterm k
        _ = 2 := by simp
    have h2 := bs2_abel_block (fun k => χ (k : ZMod N)) (fun k => Real.log k / k) 3 B hB
      (fun k hk => by
        apply Real.log_div_self_antitoneOn
        · show Real.exp 1 ≤ ((k : ℕ) : ℝ)
          have : (3 : ℝ) ≤ k := by exact_mod_cast hk
          have := Real.exp_one_lt_d9
          linarith
        · show Real.exp 1 ≤ ((k + 1 : ℕ) : ℝ)
          have : (3 : ℝ) ≤ k := by exact_mod_cast hk
          have := Real.exp_one_lt_d9
          push_cast; linarith
        · push_cast; linarith)
      (fun k hk => by
        apply div_nonneg (Real.log_natCast_nonneg k) (Nat.cast_nonneg k)) (X + 1)
    have h3 : B * (Real.log (3 : ℕ) / ((3 : ℕ) : ℝ)) ≤ B := by
      have := hf1 3
      calc _ ≤ B * 1 := mul_le_mul_of_nonneg_left this hB0
        _ = B := mul_one B
    calc _ ≤ ‖∑ k ∈ Ico (1:ℕ) 3, χ (k : ZMod N) * ((Real.log k / k : ℝ) : ℂ)‖
          + ‖∑ k ∈ Ico (3:ℕ) (X + 1), χ (k : ZMod N) * ((Real.log k / k : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 + B := add_le_add h1 (h2.trans h3)
  · calc _ ≤ ∑ k ∈ Ico 1 (X + 1), ‖χ (k : ZMod N) * ((Real.log k / k : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Ico 1 (X + 1), (1 : ℝ) := Finset.sum_le_sum fun k _ => hterm k
      _ ≤ 2 + B := by
        simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        have : (X : ℝ) ≤ 1 := by exact_mod_cast (by omega : X ≤ 1)
        have : ((X + 1 - 1 : ℕ) : ℝ) ≤ X := by simp
        linarith

open ArithmeticFunction in
theorem bs2_psi_nat (X : ℕ) : ∑ d ∈ Ioc 0 X, vonMangoldt d ≤ (Real.log 4 + 4) * X := by
  have h := Chebyshev.psi_le_const_mul_self (x := (X : ℝ)) (Nat.cast_nonneg X)
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Finset.Icc_eq_cons_Ioc (Nat.zero_le X),
    Finset.sum_cons] at h
  simpa using h

open ArithmeticFunction in
theorem bs2_nonprincipal_mertens {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ X : ℕ, ‖∑ n ∈ Ioc 0 X, χ (n : ZMod N) * (vonMangoldt n : ℂ) / (n : ℂ)‖ ≤ C := by
  obtain ⟨B, hB⟩ := bs2_block hχ
  obtain ⟨L, hL0, hL⟩ := bs2_Lval hχ B hB
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 0)
  have hLpos : 0 < ‖L‖ := norm_pos_iff.mpr hL0
  refine ⟨((2 + B) + B * (Real.log 4 + 4)) / ‖L‖, fun X => ?_⟩
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · rw [Finset.Ioc_self, Finset.sum_empty, norm_zero]
    exact div_nonneg (by nlinarith [Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]) hLpos.le
  set a : ℕ → ℂ := fun d => χ (d : ZMod N) * (vonMangoldt d : ℂ) / (d : ℂ) with ha
  set S : ℕ → ℂ := fun y => ∑ m ∈ Ioc 0 y, χ (m : ZMod N) / (m : ℂ) with hS
  have hSI : ∀ y, S y = ∑ k ∈ Ico 1 (y + 1), χ (k : ZMod N) / (k : ℂ) := by
    intro y
    have : Ioc 0 y = Ico 1 (y + 1) := by ext k; simp; omega
    simp only [hS, this]
  have hid : ∑ n ∈ Ioc 0 X, χ (n : ZMod N) * (Real.log n : ℂ) / (n : ℂ)
      = ∑ d ∈ Ioc 0 X, a d * S (X / d) := bs2_identity χ X
  have hlog := bs2_logsum χ B hB X
  have hsplit : ∑ d ∈ Ioc 0 X, a d * S (X / d) = L * ∑ d ∈ Ioc 0 X, a d
      + ∑ d ∈ Ioc 0 X, a d * (S (X / d) - L) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hE : ‖∑ d ∈ Ioc 0 X, a d * (S (X / d) - L)‖ ≤ B * (Real.log 4 + 4) := by
    calc _ ≤ ∑ d ∈ Ioc 0 X, ‖a d * (S (X / d) - L)‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Ioc 0 X, (vonMangoldt d * (B / X)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd0 : 0 < d := (Finset.mem_Ioc.mp hd).1
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
        have hXR : (0 : ℝ) < X := by exact_mod_cast hX
        rw [norm_mul]
        have h1 : ‖a d‖ ≤ vonMangoldt d / d := by
          simp only [ha, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_natCast]
          rw [abs_of_nonneg vonMangoldt_nonneg]
          exact div_le_div_of_nonneg_right
            (by calc _ ≤ 1 * vonMangoldt d :=
                  mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) vonMangoldt_nonneg
                _ = _ := one_mul _) hdR.le
        have h2 : ‖S (X / d) - L‖ ≤ B / ((X / d : ℕ) + 1) := by
          rw [norm_sub_rev, hSI]; exact hL _
        have h3 : (X : ℝ) ≤ d * (((X / d : ℕ) : ℝ) + 1) := by
          have : X < d * (X / d + 1) := by
            have := Nat.div_add_mod X d
            have := Nat.mod_lt X hd0
            nlinarith
          exact_mod_cast this.le
        calc ‖a d‖ * ‖S (X / d) - L‖ ≤ (vonMangoldt d / d) * (B / ((X / d : ℕ) + 1)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = vonMangoldt d * B / (d * (((X / d : ℕ) : ℝ) + 1)) := by
              field_simp
          _ ≤ vonMangoldt d * B / X := by
              apply div_le_div_of_nonneg_left (mul_nonneg vonMangoldt_nonneg hB0) hXR h3
          _ = vonMangoldt d * (B / X) := by ring
      _ = (∑ d ∈ Ioc 0 X, vonMangoldt d) * (B / X) := by rw [Finset.sum_mul]
      _ ≤ ((Real.log 4 + 4) * X) * (B / X) :=
          mul_le_mul_of_nonneg_right (bs2_psi_nat X) (by positivity)
      _ = B * (Real.log 4 + 4) := by
          have : (X : ℝ) ≠ 0 := by exact_mod_cast hX.ne'
          field_simp
  have hmain : ‖L‖ * ‖∑ d ∈ Ioc 0 X, a d‖ ≤ (2 + B) + B * (Real.log 4 + 4) := by
    have e : L * ∑ d ∈ Ioc 0 X, a d = ∑ n ∈ Ioc 0 X, χ (n : ZMod N) * (Real.log n : ℂ) / (n : ℂ)
        - ∑ d ∈ Ioc 0 X, a d * (S (X / d) - L) := by
      rw [hid, hsplit]; ring
    rw [← norm_mul, e]
    calc _ ≤ ‖∑ n ∈ Ioc 0 X, χ (n : ZMod N) * (Real.log n : ℂ) / (n : ℂ)‖
          + ‖∑ d ∈ Ioc 0 X, a d * (S (X / d) - L)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hlog hE
  rw [le_div_iff₀ hLpos, mul_comm]
  exact hmain

open ArithmeticFunction in
theorem bs2_sum_log_eq (X : ℕ) :
    ∑ n ∈ Ioc 0 X, Real.log n = ∑ d ∈ Ioc 0 X, vonMangoldt d * ((X / d : ℕ) : ℝ) := by
  have h1 : ∀ n ∈ Ioc 0 X, Real.log n = ((vonMangoldt * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)) n) := by
    intro n _
    rw [vonMangoldt_mul_zeta, ArithmeticFunction.log_apply]
  rw [Finset.sum_congr rfl h1, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  have := congrArg (fun n : ℕ => (n : ℝ)) (ArithmeticFunction.sum_Ioc_zeta (X / d))
  simp only [Nat.cast_sum] at this
  rw [← this]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : m ≠ 0 := by have := (Finset.mem_Ioc.mp hm).1; omega
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hm0]

open ArithmeticFunction in
theorem bs2_mertens_principal (X : ℕ) (hX : 1 ≤ X) :
    |∑ d ∈ Ioc 0 X, vonMangoldt d / (d : ℝ) - Real.log X| ≤ Real.log 4 + 5 := by
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hfl : ⌊(X : ℝ)⌋₊ = X := Nat.floor_natCast X
  have hup := Real.sum_log_le hXR
  have hlo := Real.le_sum_log hXR
  rw [hfl] at hup hlo
  have hid := bs2_sum_log_eq X
  set Sg := ∑ d ∈ Ioc 0 X, vonMangoldt d / (d : ℝ) with hSg
  have hpsi := bs2_psi_nat X
  have hlogX : Real.log X ≤ X := (Real.log_le_sub_one_of_pos hX0).trans (by linarith)
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hXR
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  -- encadrement de la somme de ⌊X/d⌋
  have hle : ∑ d ∈ Ioc 0 X, vonMangoldt d * ((X / d : ℕ) : ℝ) ≤ X * Sg := by
    rw [hSg, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdR : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
    have : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := Nat.cast_div_le
    calc _ ≤ vonMangoldt d * ((X : ℝ) / d) := mul_le_mul_of_nonneg_left this vonMangoldt_nonneg
      _ = _ := by ring
  have hge : X * Sg - ∑ d ∈ Ioc 0 X, vonMangoldt d ≤ ∑ d ∈ Ioc 0 X, vonMangoldt d * ((X / d : ℕ) : ℝ) := by
    rw [hSg, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd0 : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have h3 : (X : ℝ) / d ≤ ((X / d : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hdR]
      have : X < d * (X / d + 1) := by
        have := Nat.div_add_mod X d
        have := Nat.mod_lt X hd0
        nlinarith
      have : (X : ℝ) ≤ d * (((X / d : ℕ) : ℝ) + 1) := by exact_mod_cast this.le
      linarith
    have := mul_le_mul_of_nonneg_left h3 (vonMangoldt_nonneg (n := d))
    have e : (X : ℝ) * (vonMangoldt d / d) = vonMangoldt d * ((X : ℝ) / d) := by ring
    rw [e]
    linarith
  have hSg_up : Sg ≤ Real.log X + (Real.log 4 + 5) := by
    have h1 : (X : ℝ) * Sg ≤ X * Real.log X - X + Real.log X + 1 + (Real.log 4 + 4) * X := by
      linarith
    have h2 : (X : ℝ) * Sg ≤ X * (Real.log X + (Real.log 4 + 5)) := by
      nlinarith
    exact le_of_mul_le_mul_left h2 hX0
  have hSg_lo : Real.log X - 2 ≤ Sg := by
    have h1 : X * Real.log X - X - Real.log X + 1 ≤ X * Sg := by linarith
    have h2 : (X : ℝ) * (Real.log X - 2) ≤ X * Sg := by nlinarith
    exact le_of_mul_le_mul_left h2 hX0
  rw [abs_le]
  constructor <;> linarith

open ArithmeticFunction in
/-- Les puissances de premiers divisant `M` : somme bornée indépendamment de `X`. -/
theorem bs2_noncoprime_sum (M : ℕ) (hM0 : M ≠ 0) (X : ℕ) :
    ∑ k ∈ (Ioc 0 X).filter (fun k => ¬ Nat.Coprime k M), vonMangoldt k / (k : ℝ)
      ≤ ∑ p ∈ M.primeFactors, Real.log p := by
  classical
  set U : Finset ℕ := (M.primeFactors ×ˢ Ioc 0 X).image (fun pj : ℕ × ℕ => pj.1 ^ pj.2) with hU
  set g : ℕ → ℝ := fun k => vonMangoldt k / (k : ℝ) with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg k)
  have h1 : ∑ k ∈ (Ioc 0 X).filter (fun k => ¬ Nat.Coprime k M), g k
      = ∑ k ∈ ((Ioc 0 X).filter (fun k => ¬ Nat.Coprime k M)).filter (fun k => g k ≠ 0), g k :=
    (Finset.sum_filter_ne_zero _).symm
  have h2 : ((Ioc 0 X).filter (fun k => ¬ Nat.Coprime k M)).filter (fun k => g k ≠ 0) ⊆ U := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hk
    obtain ⟨⟨⟨hk0, hkX⟩, hcop⟩, hgk⟩ := hk
    have hΛ : vonMangoldt k ≠ 0 := by
      intro h; apply hgk; simp [hg, h]
    have hpp : IsPrimePow k := by
      by_contra h; exact hΛ (vonMangoldt_eq_zero_iff.mpr h)
    obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff k).mp hpp
    have hpM : p ∣ M := by
      by_contra hn
      apply hcop
      exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)
    rw [hU, Finset.mem_image]
    refine ⟨(p, j), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_Ioc, Nat.mem_primeFactors]
    refine ⟨⟨hp, hpM, hM0⟩, hj, ?_⟩
    calc j ≤ p ^ j := (Nat.lt_pow_self hp.one_lt).le
      _ ≤ X := hkX
  have h3 : ∑ k ∈ ((Ioc 0 X).filter (fun k => ¬ Nat.Coprime k M)).filter (fun k => g k ≠ 0), g k ≤ ∑ k ∈ U, g k :=
    Finset.sum_le_sum_of_subset_of_nonneg h2 (fun k _ _ => hg0 k)
  have h4 : ∑ k ∈ U, g k ≤ ∑ pj ∈ M.primeFactors ×ˢ Ioc 0 X, g (pj.1 ^ pj.2) :=
    Finset.sum_image_le_of_nonneg (fun k _ => hg0 k)
  rw [Finset.sum_product] at h4
  have h5 : ∀ p ∈ M.primeFactors, ∑ j ∈ Ioc 0 X, g (p ^ j) ≤ Real.log p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hr0 : 0 ≤ (1 / (p : ℝ)) := by positivity
    have hr1 : (1 / (p : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have e : ∀ j ∈ Ioc 0 X, g (p ^ j) = Real.log p * (1 / (p : ℝ)) ^ j := by
      intro j hj
      have hj0 : j ≠ 0 := by have := (Finset.mem_Ioc.mp hj).1; omega
      simp only [hg]
      rw [vonMangoldt_apply_pow hj0, vonMangoldt_apply_prime hpp]
      push_cast
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have hIoc : Ioc 0 X = Ico 1 (X + 1) := by ext k; simp; omega
    rw [hIoc]
    have hgeo := geom_sum_Ico_le_of_lt_one (m := 1) (n := X + 1) hr0 hr1
    have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have : (1 / (p : ℝ)) ^ 1 / (1 - 1 / (p : ℝ)) ≤ 1 := by
      rw [pow_one, div_le_one (by linarith)]
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    calc _ ≤ Real.log p * 1 := mul_le_mul_of_nonneg_left (hgeo.trans this) hlog
      _ = _ := mul_one _
  calc _ = ∑ k ∈ (Ioc 0 X).filter (fun k => ¬ Nat.Coprime k M), g k := rfl
    _ ≤ _ := h1.le
    _ ≤ _ := h3
    _ ≤ _ := h4
    _ ≤ _ := Finset.sum_le_sum h5

theorem bs2_chiK_cast (d : ℕ) [Fact d.Prime] (n : ℕ) :
    ((chiK d (n : ZMod d) : ℤ) : ℂ) = ((legendreSym d (n : ℤ) : ℤ) : ℂ) := by
  have : chiK d (n : ZMod d) = legendreSym d (n : ℤ) := by
    unfold chiK legendreSym; simp
  rw [this]

open ArithmeticFunction in
theorem bs2_lambda_complex (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (k : ℕ) :
    (lambdaClass d M k : ℂ) = ((Nat.totient M : ℕ) : ℂ)⁻¹ *
      ∑ ξ : DirichletCharacter ℂ M, (ξ (k : ZMod M) * (vonMangoldt k : ℂ)
        - quadTwist ξ d (k : ZMod (M * d)) * (vonMangoldt k : ℂ)) := by
  have hres := vonMangoldt.residueClass_apply (q := M) (a := (1 : ZMod M)) isUnit_one k
  have hL : (lambdaClass d M k : ℂ) = (vonMangoldt.residueClass (1 : ZMod M) k : ℂ)
      * (1 - ((chiK d (k : ZMod d) : ℤ) : ℂ)) := by
    unfold lambdaClass; push_cast; rfl
  rw [hL, hres, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have hq := own_quadTwist_apply ξ d (k : ℤ)
  rw [Int.cast_natCast, ← bs2_chiK_cast d k] at hq
  have hq' : quadTwist ξ d (k : ZMod (M * d)) = ξ (k : ZMod M) * ((chiK d (k : ZMod d) : ℤ) : ℂ) := by
    simpa using hq
  have h1 : ((1 : ZMod M)⁻¹) = 1 := by simp
  rw [hq', h1, map_one]
  ring

open ArithmeticFunction in
theorem bs2_lambda_sum_bound (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd2 : d ≠ 2)
    (hcop : M.Coprime d) :
    ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      |∑ k ∈ Ioc 0 X, lambdaClass d M k / (k : ℝ) - Real.log X / (Nat.totient M : ℝ)| ≤ C := by
  classical
  have hφ : (0 : ℝ) < (Nat.totient M : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hP : ∀ ξ : DirichletCharacter ℂ M, ∃ C : ℝ, ξ ≠ 1 → ∀ X : ℕ,
      ‖∑ n ∈ Ioc 0 X, ξ (n : ZMod M) * (vonMangoldt n : ℂ) / (n : ℂ)‖ ≤ C := by
    intro ξ
    by_cases h : ξ = 1
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨C, hC⟩ := bs2_nonprincipal_mertens h
      exact ⟨C, fun _ => hC⟩
  have hQ : ∀ ξ : DirichletCharacter ℂ M, ∃ C : ℝ, ∀ X : ℕ,
      ‖∑ n ∈ Ioc 0 X, quadTwist ξ d (n : ZMod (M * d)) * (vonMangoldt n : ℂ) / (n : ℂ)‖ ≤ C := by
    intro ξ
    exact bs2_nonprincipal_mertens (own_quadTwist_ne_one ξ d hd2 hcop)
  choose CP hCP using hP
  choose CQ hCQ using hQ
  refine ⟨((Nat.totient M : ℝ))⁻¹ * ((Real.log 4 + 5) + ∑ p ∈ M.primeFactors, Real.log p
      + ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, |CP ξ|
      + ∑ ξ : DirichletCharacter ℂ M, |CQ ξ|), fun X hX => ?_⟩
  set P : DirichletCharacter ℂ M → ℂ := fun ξ =>
    ∑ n ∈ Ioc 0 X, ξ (n : ZMod M) * (vonMangoldt n : ℂ) / (n : ℂ) with hPdef
  set Q : DirichletCharacter ℂ M → ℂ := fun ξ =>
    ∑ n ∈ Ioc 0 X, quadTwist ξ d (n : ZMod (M * d)) * (vonMangoldt n : ℂ) / (n : ℂ) with hQdef
  have hsum : ((∑ k ∈ Ioc 0 X, lambdaClass d M k / (k : ℝ) : ℝ) : ℂ)
      = ((Nat.totient M : ℕ) : ℂ)⁻¹ * ∑ ξ : DirichletCharacter ℂ M, (P ξ - Q ξ) := by
    push_cast
    have e1 : ∀ n ∈ Ioc 0 X, (lambdaClass d M n : ℂ) / (n : ℂ) = ((Nat.totient M : ℕ) : ℂ)⁻¹ *
        ∑ ξ : DirichletCharacter ℂ M, ((ξ (n : ZMod M) * (vonMangoldt n : ℂ)
          - quadTwist ξ d (n : ZMod (M * d)) * (vonMangoldt n : ℂ)) / (n : ℂ)) := by
      intro n _
      rw [bs2_lambda_complex, mul_div_assoc, Finset.sum_div]
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [hPdef, hQdef, ← Finset.sum_sub_distrib, sub_div]
  have hP1 : P 1 = (((∑ k ∈ Ioc 0 X, vonMangoldt k / (k : ℝ))
      - ∑ k ∈ (Ioc 0 X).filter (fun k => ¬ Nat.Coprime k M), vonMangoldt k / (k : ℝ) : ℝ) : ℂ) := by
    have e : ∑ k ∈ Ioc 0 X, vonMangoldt k / (k : ℝ)
        = ∑ k ∈ (Ioc 0 X).filter (fun k => Nat.Coprime k M), vonMangoldt k / (k : ℝ)
          + ∑ k ∈ (Ioc 0 X).filter (fun k => ¬ Nat.Coprime k M), vonMangoldt k / (k : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [e, add_sub_cancel_right]
    simp only [hPdef]
    push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : Nat.Coprime n M
    · have hu : IsUnit (n : ZMod M) := (ZMod.isUnit_iff_coprime n M).mpr h
      rw [if_pos h, MulChar.one_apply hu]; ring
    · have hu : ¬ IsUnit (n : ZMod M) := fun hh => h ((ZMod.isUnit_iff_coprime n M).mp hh)
      rw [if_neg h, MulChar.map_nonunit _ hu]; simp
  have hmert := bs2_mertens_principal X hX
  have hnc := bs2_noncoprime_sum M (NeZero.ne M) X
  have hnc0 : 0 ≤ ∑ k ∈ (Ioc 0 X).filter (fun k => ¬ Nat.Coprime k M), vonMangoldt k / (k : ℝ) :=
    Finset.sum_nonneg fun k _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg k)
  set S := ∑ k ∈ Ioc 0 X, vonMangoldt k / (k : ℝ) with hS
  set Nn := ∑ k ∈ (Ioc 0 X).filter (fun k => ¬ Nat.Coprime k M), vonMangoldt k / (k : ℝ) with hN
  have hdecomp : ∑ ξ : DirichletCharacter ℂ M, (P ξ - Q ξ)
      = P 1 + ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, P ξ - ∑ ξ, Q ξ := by
    rw [Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ M))]
  have hPb : ‖∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, P ξ‖
      ≤ ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, |CP ξ| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ hξ => ?_)
    have hne : ξ ≠ 1 := Finset.ne_of_mem_erase hξ
    exact (hCP ξ hne X).trans (le_abs_self _)
  have hQb : ‖∑ ξ : DirichletCharacter ℂ M, Q ξ‖ ≤ ∑ ξ : DirichletCharacter ℂ M, |CQ ξ| :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun ξ _ => (hCQ ξ X).trans (le_abs_self _))
  have hP1b : ‖P 1 - (Real.log X : ℂ)‖ ≤ (Real.log 4 + 5) + ∑ p ∈ M.primeFactors, Real.log p := by
    rw [hP1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_le.mp hmert
    rw [abs_le]
    constructor <;> linarith [hnc0, hnc, h1.1, h1.2]
  have key : (((∑ k ∈ Ioc 0 X, lambdaClass d M k / (k : ℝ) - Real.log X / (Nat.totient M : ℝ) : ℝ)) : ℂ)
      = ((Nat.totient M : ℕ) : ℂ)⁻¹ * ((P 1 - (Real.log X : ℂ))
        + ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, P ξ - ∑ ξ, Q ξ) := by
    have hφc : ((Nat.totient M : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
    push_cast
    push_cast at hsum
    rw [hsum, hdecomp]
    field_simp
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, key, norm_mul, norm_inv, Complex.norm_natCast]
  have hφ' : ((Nat.totient M : ℕ) : ℝ) = (Nat.totient M : ℝ) := rfl
  calc (Nat.totient M : ℝ)⁻¹ * ‖(P 1 - (Real.log X : ℂ))
        + ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, P ξ - ∑ ξ, Q ξ‖
      ≤ (Nat.totient M : ℝ)⁻¹ * (((Real.log 4 + 5) + ∑ p ∈ M.primeFactors, Real.log p)
        + ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, |CP ξ|
        + ∑ ξ : DirichletCharacter ℂ M, |CQ ξ|) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hφ.le)
        calc _ ≤ ‖(P 1 - (Real.log X : ℂ)) + ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, P ξ‖
              + ‖∑ ξ, Q ξ‖ := norm_sub_le _ _
          _ ≤ (‖P 1 - (Real.log X : ℂ)‖ + ‖∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ M)).erase 1, P ξ‖)
              + ‖∑ ξ, Q ξ‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ _ := by linarith [hP1b, hPb, hQb]
    _ = _ := by ring

/-- **BS2-a.** Plafond borné (exposant 0) de `primeError`, pour tout `x ≥ 1`, sans théorème externe. -/
theorem bs2_primeError_le_const (d : ℕ) [Fact d.Prime] (M : ℕ) [NeZero M] (hd2 : d ≠ 2)
    (hcop : M.Coprime d) : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeError d M x ≤ C := by
  classical
  obtain ⟨C0, hC0⟩ := bs2_lambda_sum_bound d M hd2 hcop
  have hφ : (0 : ℝ) < (Nat.totient M : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  refine ⟨C0 - (logDerivMean d M 1).re, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set X := ⌊x⌋₊ with hXdef
  have hX1 : 1 ≤ X := Nat.le_floor (by simpa using hx)
  have hXx : (X : ℝ) ≤ x := Nat.floor_le hx0.le
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hIcc : Icc 1 X = Ioc 0 X := by ext k; simp; omega
  have h0 : lambdaSum d M 0 x = ∑ k ∈ Ioc 0 X, lambdaClass d M k / (k : ℝ) := by
    simp only [lambdaSum, pow_zero, mul_one, div_one]
    rw [← hIcc]
  have h1 : 0 ≤ lambdaSum d M 1 x := by
    unfold lambdaSum
    refine div_nonneg (Finset.sum_nonneg fun k hk => ?_) (by positivity)
    exact mul_nonneg (div_nonneg (own_lambdaClass_nonneg_and_abs_le d M k).1 (Nat.cast_nonneg k))
      (by positivity)
  have hlog : Real.log X ≤ Real.log x := Real.log_le_log hXpos hXx
  have hb := abs_le.mp (hC0 X hX1)
  have hdiv : Real.log X / (Nat.totient M : ℝ) ≤ Real.log x / (Nat.totient M : ℝ) :=
    div_le_div_of_nonneg_right hlog hφ.le
  unfold primeError
  rw [h0]
  linarith [hb.2]

/-- **BS2-b.** Le même plafond, pour tout jeu de paramètres `P` (hypothèses de coprimalité tirées de `d_congr`). -/
theorem bs2_primeError_le_const_parameters (P : Parameters) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeError P.d P.N₀ x ≤ C := by
  have hN : 18480 ∣ P.N₀ := P.dvd_N₀
  have hN0 : 0 < P.N₀ := Nat.pos_of_ne_zero (NeZero.ne P.N₀)
  have hN1 : 18480 ≤ P.N₀ := Nat.le_of_dvd hN0 hN
  have hd2 : P.d ≠ 2 := by
    intro h
    have h6 : P.N₀ ∣ 6 := by have := P.d_congr.1; rw [h] at this; simpa using this
    have := Nat.le_of_dvd (by norm_num) h6
    omega
  have hcop : P.N₀.Coprime P.d := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd P.d_prime).2 ?_)
    intro hdN
    have h1 : P.d ∣ 2 * (P.d + 1) := hdN.trans P.d_congr.1
    have h2 : P.d ∣ 2 := by
      have e : 2 * (P.d + 1) = 2 * P.d + 2 := by ring
      rw [e] at h1
      exact (Nat.dvd_add_right (dvd_mul_left P.d 2)).mp h1
    have := (Nat.prime_dvd_prime_iff_eq P.d_prime Nat.prime_two).mp h2
    exact hd2 this
  exact bs2_primeError_le_const P.d P.N₀ hd2 hcop

open RHV3Lean in
theorem bs2_local_ceiling_at_every_meeting (q : ℕ) [NeZero q]
    (d : Nat.Primes) (hd : InClass q d) :
    ∃ C : ℝ, ∀ n : ℕ,
      primeError (classParameters q d hd).d (classParameters q d hd).N₀ (meetingScale n) ≤ C := by
  obtain ⟨C, hC⟩ := bs2_primeError_le_const_parameters (classParameters q d hd)
  refine ⟨C, fun n => hC _ ?_⟩
  have h2 : (2 : ℕ) ≤ fnPrimeAtRank (n + 1) := (Nat.prime_nth_prime (n + 1)).two_le
  show (1 : ℝ) ≤ ((fnPrimeAtRank (n + 1) : ℕ) : ℝ)
  have : (2 : ℝ) ≤ ((fnPrimeAtRank (n + 1) : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

open RHV3Lean in
/-- **BS2-c.** Plafond borné au raccord sortant de tout porteur OFF, constante indépendante du rang. -/
theorem bs2_local_ceiling_at_offCarrier_junction (q : ℕ) [NeZero q]
    (d : Nat.Primes) (hd : InClass q d) :
    ∃ C : ℝ, ∀ K : RHV6Fresh.OffCarrier,
      primeError (classParameters q d hd).d (classParameters q d hd).N₀
          ((fnPrimeAtRank (K.n + 1) : ℕ) : ℝ) ≤ C := by
  obtain ⟨C, hC⟩ := bs2_local_ceiling_at_every_meeting q d hd
  exact ⟨C, fun K => hC K.n⟩

end RHClosure

#print axioms RHClosure.bs2_primeError_le_const
#print axioms RHClosure.bs2_primeError_le_const_parameters
#print axioms RHClosure.bs2_local_ceiling_at_every_meeting
#print axioms RHClosure.bs2_local_ceiling_at_offCarrier_junction
assert_avoids RHClosure.bs2_primeError_le_const : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bs2_primeError_le_const_parameters : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bs2_local_ceiling_at_every_meeting : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bs2_local_ceiling_at_offCarrier_junction : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
audit_external RHClosure.bs2_primeError_le_const
audit_external RHClosure.bs2_local_ceiling_at_offCarrier_junction
