import Bridge.StepAK
import Bridge.StepBS2
import Bridge.StepBS3

/-!
# E519 (BT3) : convergence des sommes de Mertens tordues `∑ ψ(n)Λ(n)/n`

Cible (b). Pour un caractère de Dirichlet non principal `ψ` (en particulier `χ_K`), `∑_{n ≤ N} ψ(n)Λ(n)/n` converge.
Aucun théorème du paquet externe : seulement Mathlib, notre port PNT (`WeakPNT_AP`) et nos modules BS2/BS3.

Route (Möbius, argument d'Axer). Notons `c = μψ`, `M(N) = ∑_{n ≤ N} c(n)`.
(1) `ψ(y) := ∑_{m ≤ y} ψ(m)Λ(m) = o(y)` : `WeakPNT_AP` pour chaque classe `a` première à `q`, somme pondérée par `ψ(a)`,
    `∑_a ψ(a) = 0`.
(2) `μ log = −μ * Λ` donne `∑_{n ≤ N} μψ(n) log n = −∑_d μψ(d) ψ(N/d) = o(N log N)` ; puis
    `M(N) log N = ∑ μψ log n + ∑ μψ(n) log(N/n)` avec `∑_{n ≤ N} log(N/n) ≤ N` (`N^N/N! ≤ e^N`) donne `M(N) = o(N)`.
(3) Lemme général `bt3_G` : si `M = o` et `|v_j| ≤ W/√j`, alors `∑_{k ≤ N} (c_k/k) v_{⌊N/k⌋} → 0`
    (blocs `k ∈ (N/(j+1), N/j]` par Abel pour `j ≤ J`, borne en `1/√J` au-delà).
(4) Hyperbole `∑ μψ(k)/k · ∑_{m ≤ N/k} ψ(m)/m = 1` et `∑ μψ(k)/k · ∑_{m ≤ N/k} ψ(m)log m/m = ∑_{n ≤ N} ψΛ(n)/n`, avec
    `∑_{m ≤ j} ψ(m)/m = L + O(1/j)` (`bs2_Lval`, `L ≠ 0`) et `∑_{m ≤ j} ψ(m)log m/m = U + O(1/√j)` (Abel, `log m/m` décroissant) :
    `∑ μψ(k)/k → 1/L` puis `∑ ψΛ(n)/n → U/L` (limite non identifiée ici).
-/

open Complex Finset Filter Topology ArithmeticFunction

attribute [-instance] complexPlace instSecondCountableTopologyComplex_lib instContinuousAddComplex_lib
  instValuativeArcComplex IsAICLocal.toIsDomain instIsAICLocal instIsAICOfIsAlgClosed
attribute [-simp] NeZero.ne

namespace RHClosure

/-- Hyperbola : `∑_{n ≤ N} H n = ∑_{d ≤ N} F d · ∑_{m ≤ N/d} G m` si `H = F * G` (convolution de Dirichlet). -/
theorem bt3_hyp (F G H : ℕ → ℂ)
    (hH : ∀ n, 0 < n → ∑ d ∈ n.divisors, F d * G (n / d) = H n) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, H n = ∑ d ∈ Ioc 0 N, F d * ∑ m ∈ Ioc 0 (N / d), G m := by
  let f : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else F n, by simp⟩
  let g : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else G n, by simp⟩
  have h1 := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f g N
  have hfg : ∀ n ∈ Ioc 0 N, (f * g) n = H n := by
    intro n hn
    have hn0 : 0 < n := (Finset.mem_Ioc.mp hn).1
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b), ← hH n hn0]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd
    have he0 : n / d ≠ 0 := by
      intro h
      have := Nat.div_mul_cancel hdn
      rw [h] at this; omega
    show (if d = 0 then 0 else F d) * (if n / d = 0 then 0 else G (n / d)) = _
    rw [if_neg hd0, if_neg he0]
  rw [Finset.sum_congr rfl hfg] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := by have := (Finset.mem_Ioc.mp hd).1; omega
  show (if d = 0 then 0 else F d) * _ = _
  rw [if_neg hd0]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : m ≠ 0 := by have := (Finset.mem_Ioc.mp hm).1; omega
  exact (if_neg hm0)

theorem bt3_mu_Lam_real (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (n / d)
      = -((ArithmeticFunction.moebius n : ℝ) * Real.log n) := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ) * Real.log n)
    (g := fun n : ℕ => -ArithmeticFunction.vonMangoldt n)).mp
    (fun n _ => by
      have := @ArithmeticFunction.sum_moebius_mul_log_eq n
      simpa [ArithmeticFunction.log_apply] using this) n hn
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℝ) * (-ArithmeticFunction.vonMangoldt b))] at key
  rw [← key, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

theorem bt3_mu_log_real (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ)
      = ArithmeticFunction.vonMangoldt n := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n : ℕ => ArithmeticFunction.vonMangoldt n)
    (g := fun n : ℕ => Real.log n)).mp
    (fun n hn => by
      have := ArithmeticFunction.vonMangoldt_sum (n := n)
      exact this) n hn
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℝ) * Real.log b)] at key
  exact key

theorem bt3_mu_sum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h2 : ((∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) = ((if n = 1 then 1 else 0 : ℤ) : ℂ) := by
    rw [h]
  push_cast at h2
  split_ifs at h2 ⊢ <;> simpa using h2


/-- Pour `d ∣ n`, `n > 0` : écriture `n = d * e`. -/
theorem bt3_div_data {n d : ℕ} (hn : 0 < n) (hd : d ∈ n.divisors) :
    d ≠ 0 ∧ n / d ≠ 0 ∧ n = d * (n / d) := by
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have he := Nat.mul_div_cancel' hdn
  refine ⟨hd0, ?_, he.symm⟩
  intro h; rw [h] at he; omega

theorem bt3_S_identity (χ : ℕ → ℂ) (hmul : ∀ a b, χ (a * b) = χ a * χ b) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (-((ArithmeticFunction.moebius n : ℂ) * χ n * (Real.log n : ℂ)))
      = ∑ d ∈ Ioc 0 N, ((ArithmeticFunction.moebius d : ℂ) * χ d) *
          ∑ m ∈ Ioc 0 (N / d), χ m * (ArithmeticFunction.vonMangoldt m : ℂ) := by
  refine bt3_hyp (fun d => (ArithmeticFunction.moebius d : ℂ) * χ d)
    (fun m => χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) _ ?_ N
  intro n hn
  have hR := bt3_mu_Lam_real n hn
  have hC : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) * (ArithmeticFunction.vonMangoldt (n / d) : ℂ)
      = -((ArithmeticFunction.moebius n : ℂ) * (Real.log n : ℂ)) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hR
    simpa using this
  have : ∀ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℂ) * χ d) * (χ (n / d) * (ArithmeticFunction.vonMangoldt (n / d) : ℂ))
      = χ n * ((ArithmeticFunction.moebius d : ℂ) * (ArithmeticFunction.vonMangoldt (n / d) : ℂ)) := by
    intro d hd
    obtain ⟨h1, h2, h3⟩ := bt3_div_data hn hd
    have : χ n = χ d * χ (n / d) := by
      conv_lhs => rw [h3]
      exact hmul _ _
    rw [this]; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hC]
  ring

theorem bt3_A0_identity (χ : ℕ → ℂ) (hmul : ∀ a b, χ (a * b) = χ a * χ b) (hone : χ 1 = 1)
    (N : ℕ) (hN : 1 ≤ N) :
    (1 : ℂ) = ∑ d ∈ Ioc 0 N, ((ArithmeticFunction.moebius d : ℂ) * χ d / (d : ℂ)) *
          ∑ m ∈ Ioc 0 (N / d), χ m / (m : ℂ) := by
  have h := bt3_hyp (fun d => (ArithmeticFunction.moebius d : ℂ) * χ d / (d : ℂ))
    (fun m => χ m / (m : ℂ)) (fun n => if n = 1 then 1 else 0) ?_ N
  · rw [← h]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exfalso; apply h; simp; omega
  · intro n hn
    have : ∀ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℂ) * χ d / (d : ℂ)) * (χ (n / d) / ((n / d : ℕ) : ℂ))
        = χ n / (n : ℂ) * (ArithmeticFunction.moebius d : ℂ) := by
      intro d hd
      obtain ⟨h1, h2, h3⟩ := bt3_div_data hn hd
      have e1 : χ n = χ d * χ (n / d) := by
        conv_lhs => rw [h3]
        exact hmul _ _
      have e2 : (n : ℂ) = (d : ℂ) * ((n / d : ℕ) : ℂ) := by
        exact_mod_cast h3
      have : (d : ℂ) ≠ 0 := by exact_mod_cast h1
      have : ((n / d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h2
      rw [e1, e2]; field_simp
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, bt3_mu_sum n hn]
    by_cases h1 : n = 1
    · subst h1; simp [hone]
    · simp [h1]

theorem bt3_A_identity (χ : ℕ → ℂ) (hmul : ∀ a b, χ (a * b) = χ a * χ b) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ)
      = ∑ d ∈ Ioc 0 N, ((ArithmeticFunction.moebius d : ℂ) * χ d / (d : ℂ)) *
          ∑ m ∈ Ioc 0 (N / d), χ m * (Real.log m : ℂ) / (m : ℂ) := by
  refine bt3_hyp (fun d => (ArithmeticFunction.moebius d : ℂ) * χ d / (d : ℂ))
    (fun m => χ m * (Real.log m : ℂ) / (m : ℂ)) _ ?_ N
  intro n hn
  have hR := bt3_mu_log_real n hn
  have hC : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)
      = (ArithmeticFunction.vonMangoldt n : ℂ) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hR
    simpa using this
  have : ∀ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℂ) * χ d / (d : ℂ)) * (χ (n / d) * (Real.log ((n / d : ℕ) : ℝ) : ℂ) / ((n / d : ℕ) : ℂ))
      = χ n / (n : ℂ) * ((ArithmeticFunction.moebius d : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) := by
    intro d hd
    obtain ⟨h1, h2, h3⟩ := bt3_div_data hn hd
    have e1 : χ n = χ d * χ (n / d) := by
      conv_lhs => rw [h3]
      exact hmul _ _
    have e2 : (n : ℂ) = (d : ℂ) * ((n / d : ℕ) : ℂ) := by
      exact_mod_cast h3
    have : (d : ℂ) ≠ 0 := by exact_mod_cast h1
    have : ((n / d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h2
    rw [e1, e2]; field_simp
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hC]
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp


theorem bt3_block_identity (c : ℕ → ℂ) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Ioc a b, c k / (k : ℂ) = (∑ n ∈ Ioc 0 b, c n) / (b : ℂ) - (∑ n ∈ Ioc 0 a, c n) / (a : ℂ)
      + ∑ k ∈ Ico a b, (∑ n ∈ Ioc 0 k, c n) / ((k : ℂ) * ((k : ℂ) + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp [Finset.Ioc_self]
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top hab, ih, Finset.sum_Ico_succ_top hab,
      Finset.sum_Ioc_succ_top (Nat.zero_le b)]
    have hb : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have hb1 : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : b + 1 ≠ 0)
    push_cast
    field_simp
    ring

theorem bt3_block_bound (c : ℕ → ℂ) {ε : ℝ} {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hM : ∀ n, a ≤ n → ‖∑ k ∈ Ioc 0 n, c k‖ ≤ ε * n) (hε : 0 ≤ ε) (hb : b ≤ 2 * a + 1) :
    ‖∑ k ∈ Ioc a b, c k / (k : ℂ)‖ ≤ 3 * ε := by
  rw [bt3_block_identity c ha b hab]
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have h1 : ‖(∑ n ∈ Ioc 0 b, c n) / (b : ℂ)‖ ≤ ε := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hb0]
    exact hM b hab
  have h2 : ‖(∑ n ∈ Ioc 0 a, c n) / (a : ℂ)‖ ≤ ε := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ ha0]
    exact hM a le_rfl
  have h3 : ‖∑ k ∈ Ico a b, (∑ n ∈ Ioc 0 k, c n) / ((k : ℂ) * ((k : ℂ) + 1))‖ ≤ ε := by
    have hterm : ∀ k ∈ Ico a b, ‖(∑ n ∈ Ioc 0 k, c n) / ((k : ℂ) * ((k : ℂ) + 1))‖ ≤ ε / ((a : ℝ) + 1) := by
      intro k hk
      have hka := (Finset.mem_Ico.mp hk).1
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hkr : (a : ℝ) ≤ k := by exact_mod_cast hka
      rw [norm_div, norm_mul]
      have e1 : ‖(k : ℂ)‖ = k := Complex.norm_natCast k
      have e2 : ‖(k : ℂ) + 1‖ = k + 1 := by
        have : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_natCast]; push_cast; ring
      rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
      have := hM k hka
      calc ‖∑ n ∈ Ioc 0 k, c n‖ * ((a : ℝ) + 1) ≤ ε * k * ((k : ℝ) + 1) := by
            apply mul_le_mul this (by linarith) (by positivity) (by positivity)
        _ = ε * (k * (k + 1)) := by ring
    calc _ ≤ ∑ k ∈ Ico a b, ‖(∑ n ∈ Ioc 0 k, c n) / ((k : ℂ) * ((k : ℂ) + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Ico a b, ε / ((a : ℝ) + 1) := Finset.sum_le_sum hterm
      _ = ((b - a : ℕ) : ℝ) * (ε / ((a : ℝ) + 1)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ((a + 1 : ℕ) : ℝ) * (ε / ((a : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (by omega : b - a ≤ a + 1)
      _ = ε := by push_cast; field_simp
  calc _ ≤ ‖(∑ n ∈ Ioc 0 b, c n) / (b : ℂ) - (∑ n ∈ Ioc 0 a, c n) / (a : ℂ)‖ +
        ‖∑ k ∈ Ico a b, (∑ n ∈ Ioc 0 k, c n) / ((k : ℂ) * ((k : ℂ) + 1))‖ := norm_add_le _ _
    _ ≤ (ε + ε) + ε := by
        gcongr
        exact (norm_sub_le _ _).trans (by linarith)
    _ = 3 * ε := by ring

theorem bt3_sum_inv_sqrt (m : ℕ) : ∑ k ∈ Ioc 0 m, 1 / Real.sqrt k ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp [Finset.Ioc_self]
  | succ m ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le m)]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    set r := Real.sqrt m with hr
    set s := Real.sqrt ((m + 1 : ℕ) : ℝ) with hs
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = (m : ℝ) + 1 := by rw [hs, Real.sq_sqrt (by positivity)]; push_cast; ring
    have hr2 : r ^ 2 = (m : ℝ) := Real.sq_sqrt hm
    have hs0 : 0 < s := by
      rw [hs]; exact Real.sqrt_pos.mpr (by positivity)
    have : 1 / s ≤ 2 * s - 2 * r := by
      rw [div_le_iff₀ hs0]
      nlinarith [sq_nonneg (s - r)]
    linarith


theorem bt3_fiber (N j k : ℕ) (hj : 1 ≤ j) (hk : 0 < k) :
    N / k = j ↔ (N / (j + 1) < k ∧ k ≤ N / j) := by
  have e1 : j ≤ N / k ↔ j * k ≤ N := Nat.le_div_iff_mul_le hk
  have e2 : N / k < j + 1 ↔ N < (j + 1) * k := Nat.div_lt_iff_lt_mul hk
  have e3 : N / (j + 1) < k ↔ N < k * (j + 1) := Nat.div_lt_iff_lt_mul (by omega)
  have e4 : k ≤ N / j ↔ k * j ≤ N := Nat.le_div_iff_mul_le (by omega)
  constructor
  · intro h
    have h1 : j ≤ N / k := h.ge
    have h2 : N / k < j + 1 := by omega
    rw [e1] at h1; rw [e2] at h2
    refine ⟨e3.mpr (by nlinarith), e4.mpr (by nlinarith)⟩
  · rintro ⟨h1, h2⟩
    rw [e3] at h1; rw [e4] at h2
    have : j ≤ N / k := e1.mpr (by nlinarith)
    have : N / k < j + 1 := e2.mpr (by nlinarith)
    omega

theorem bt3_block_tendsto (c : ℕ → ℂ)
    (hM : ∀ ε > 0, ∃ K : ℕ, ∀ n ≥ K, ‖∑ k ∈ Ioc 0 n, c k‖ ≤ ε * n) (j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun N : ℕ => ∑ k ∈ Ioc (N / (j + 1)) (N / j), c k / (k : ℂ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := hM (ε / 4) (by positivity)
  refine ⟨(max K 1) * (j + 1), fun N hN => ?_⟩
  have hKa : max K 1 ≤ N / (j + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hN
  have ha : 1 ≤ N / (j + 1) := le_trans (le_max_right _ _) hKa
  have hab : N / (j + 1) ≤ N / j := Nat.div_le_div_left (by omega) (by omega)
  have hb : N / j ≤ 2 * (N / (j + 1)) + 1 := by
    have h1 : N < (N / (j + 1) + 1) * (j + 1) := by
      have := Nat.lt_mul_div_succ N (show 0 < j + 1 by omega)
      nlinarith
    have : N / j < 2 * (N / (j + 1)) + 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith
    omega
  have := bt3_block_bound c ha hab (ε := ε / 4) (fun n hn => hK n (le_trans (le_trans (le_max_left _ _) hKa) hn)) (by positivity) hb
  rw [dist_zero_right]
  linarith

theorem bt3_tail (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) (v : ℕ → ℂ) (W : ℝ)
    (hv : ∀ j, 1 ≤ j → ‖v j‖ ≤ W / Real.sqrt j) (hW : 0 ≤ W) (J N : ℕ) (hN : 1 ≤ N) :
    ‖∑ k ∈ (Ioc 0 N).filter (fun k => ¬ N / k ≤ J), (c k / (k : ℂ)) * v (N / k)‖
      ≤ 2 * Real.sqrt 2 * W / Real.sqrt ((J : ℝ) + 1) := by
  set m := N / (J + 1) with hm
  have hsub : (Ioc 0 N).filter (fun k => ¬ N / k ≤ J) ⊆ Ioc 0 m := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Ioc] at hk
    obtain ⟨⟨hk0, hkN⟩, hk1⟩ := hk
    rw [Finset.mem_Ioc]
    refine ⟨hk0, ?_⟩
    have h1 : J + 1 ≤ N / k := by omega
    rw [Nat.le_div_iff_mul_le hk0] at h1
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ k ∈ (Ioc 0 N).filter (fun k => ¬ N / k ≤ J),
      ‖(c k / (k : ℂ)) * v (N / k)‖ ≤ (Real.sqrt 2 * W / Real.sqrt N) * (1 / Real.sqrt k) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Ioc] at hk
    obtain ⟨⟨hk0, hkN⟩, hk1⟩ := hk
    set q := N / k with hq
    have hq1 : 1 ≤ q := by omega
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hNq : N ≤ 2 * k * q := by
      have := Nat.lt_mul_div_succ N hk0
      nlinarith
    have hNqr : (N : ℝ) ≤ 2 * k * q := by exact_mod_cast hNq
    have hsq : Real.sqrt N ≤ Real.sqrt 2 * Real.sqrt k * Real.sqrt q := by
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hNqr
    have hsqrtq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
    have hsqrtk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkpos
    have hsqrtN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have hvq := hv q hq1
    have h1 : 1 / Real.sqrt q ≤ Real.sqrt 2 * Real.sqrt k / Real.sqrt N := by
      rw [div_le_div_iff₀ hsqrtq hsqrtN]; linarith
    rw [norm_mul, norm_div, Complex.norm_natCast]
    have hck : ‖c k‖ / k ≤ 1 / k := by
      apply div_le_div_of_nonneg_right (hc k) hkpos.le
    calc ‖c k‖ / k * ‖v q‖ ≤ (1 / k) * (W / Real.sqrt q) := by
          apply mul_le_mul hck hvq (norm_nonneg _) (by positivity)
      _ = (W / k) * (1 / Real.sqrt q) := by ring
      _ ≤ (W / k) * (Real.sqrt 2 * Real.sqrt k / Real.sqrt N) := by
          apply mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Real.sqrt 2 * W / Real.sqrt N) * (1 / Real.sqrt k) := by
          have hkk : (k : ℝ) = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt hkpos.le).symm
          generalize Real.sqrt k = s at hkk hsqrtk ⊢
          rw [hkk]
          field_simp
  calc _ ≤ ∑ k ∈ (Ioc 0 N).filter (fun k => ¬ N / k ≤ J), ‖(c k / (k : ℂ)) * v (N / k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ (Ioc 0 N).filter (fun k => ¬ N / k ≤ J), (Real.sqrt 2 * W / Real.sqrt N) * (1 / Real.sqrt k) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Ioc 0 m, (Real.sqrt 2 * W / Real.sqrt N) * (1 / Real.sqrt k) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro k _ _
        have : 0 ≤ Real.sqrt 2 * W / Real.sqrt N := by positivity
        positivity
    _ = (Real.sqrt 2 * W / Real.sqrt N) * ∑ k ∈ Ioc 0 m, (1 / Real.sqrt k) := by rw [← Finset.mul_sum]
    _ ≤ (Real.sqrt 2 * W / Real.sqrt N) * (2 * Real.sqrt m) := by
        apply mul_le_mul_of_nonneg_left (bt3_sum_inv_sqrt m) (by positivity)
    _ ≤ (Real.sqrt 2 * W / Real.sqrt N) * (2 * (Real.sqrt N / Real.sqrt ((J : ℝ) + 1))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hmle : (m : ℝ) ≤ N / ((J : ℝ) + 1) := by
          have := Nat.cast_div_le (α := ℝ) (m := N) (n := J + 1)
          simpa using this
        have : Real.sqrt m ≤ Real.sqrt (N / ((J : ℝ) + 1)) := Real.sqrt_le_sqrt hmle
        rw [Real.sqrt_div hNpos.le] at this
        linarith
    _ = 2 * Real.sqrt 2 * W / Real.sqrt ((J : ℝ) + 1) := by
        have hsqrtN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
        field_simp


theorem bt3_G (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1)
    (hM : ∀ ε > 0, ∃ K : ℕ, ∀ n ≥ K, ‖∑ k ∈ Ioc 0 n, c k‖ ≤ ε * n)
    (v : ℕ → ℂ) (W : ℝ) (hv : ∀ j, 1 ≤ j → ‖v j‖ ≤ W / Real.sqrt j) :
    Tendsto (fun N : ℕ => ∑ k ∈ Ioc 0 N, (c k / (k : ℂ)) * v (N / k)) atTop (𝓝 0) := by
  have hW : 0 ≤ W := by
    have := hv 1 le_rfl
    simp only [Nat.cast_one, Real.sqrt_one, div_one] at this
    linarith [norm_nonneg (v 1)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := exists_nat_gt ((4 * Real.sqrt 2 * W / ε) ^ 2)
  have hJ2 : 2 * Real.sqrt 2 * W / Real.sqrt ((J : ℝ) + 1) < ε / 2 := by
    have h0 : 0 ≤ 4 * Real.sqrt 2 * W / ε := by positivity
    have h1 : 4 * Real.sqrt 2 * W / ε < Real.sqrt ((J : ℝ) + 1) := by
      rw [Real.lt_sqrt h0]; linarith
    have hs : 0 < Real.sqrt ((J : ℝ) + 1) := lt_of_le_of_lt h0 h1
    rw [div_lt_iff₀ hs]
    rw [div_lt_iff₀ hε] at h1
    linarith
  -- partie finie
  have hfin : Tendsto (fun N : ℕ => ∑ j ∈ Icc 1 J, v j *
      ∑ k ∈ Ioc (N / (j + 1)) (N / j), c k / (k : ℂ)) atTop (𝓝 0) := by
    have : (0 : ℂ) = ∑ j ∈ Icc 1 J, v j * 0 := by simp
    rw [this]
    refine tendsto_finsetSum _ fun j hj => ?_
    exact (bt3_block_tendsto c hM j (Finset.mem_Icc.mp hj).1).const_mul (v j)
  rw [Metric.tendsto_atTop] at hfin
  obtain ⟨N1, hN1⟩ := hfin (ε / 2) (by positivity)
  refine ⟨max N1 1, fun N hN => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : 1 ≤ N := le_trans (le_max_right _ _) hN
  rw [dist_zero_right]
  rw [← Finset.sum_filter_add_sum_filter_not (Ioc 0 N) (fun k => N / k ≤ J)]
  have hA : ∑ k ∈ (Ioc 0 N).filter (fun k => N / k ≤ J), (c k / (k : ℂ)) * v (N / k)
      = ∑ j ∈ Icc 1 J, v j * ∑ k ∈ Ioc (N / (j + 1)) (N / j), c k / (k : ℂ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Ioc 0 N).filter (fun k => N / k ≤ J))
      (t := Icc 1 J) (g := fun k => N / k)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      rw [Finset.mul_sum]
      have hset : ((Ioc 0 N).filter (fun k => N / k ≤ J)).filter (fun k => N / k = j)
          = Ioc (N / (j + 1)) (N / j) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨⟨hk0, hkN⟩, _⟩, hkj⟩
          exact (bt3_fiber N j k hj1 hk0).mp hkj
        · rintro ⟨h1, h2⟩
          have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le _) h1
          have hkj := (bt3_fiber N j k hj1 hk0).mpr ⟨h1, h2⟩
          refine ⟨⟨⟨hk0, le_trans h2 (Nat.div_le_self _ _)⟩, by rw [hkj]; exact (Finset.mem_Icc.mp hj).2⟩, hkj⟩
      rw [hset]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hk).1
      have := (bt3_fiber N j k hj1 hk0).mpr (Finset.mem_Ioc.mp hk)
      rw [this]; ring
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ioc] at hk
      obtain ⟨⟨hk0, hkN⟩, hkJ⟩ := hk
      rw [Finset.mem_Icc]
      exact ⟨Nat.div_pos hkN hk0, hkJ⟩
  rw [hA]
  have h1 := hN1 N hN1'
  rw [dist_zero_right] at h1
  have h2 := bt3_tail c hc v W hv hW J N hNpos
  calc _ ≤ _ + _ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h1 (le_trans h2 hJ2.le)
    _ = ε := by ring



theorem bt3_harmonic (N : ℕ) : ∑ d ∈ Ioc 0 N, (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log N := by
  have h : ∑ d ∈ Ioc 0 N, (1 : ℝ) / (d : ℝ) = (harmonic N : ℝ) := by
    induction N with
    | zero => simp [Finset.Ioc_self]
    | succ n ih =>
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih, harmonic_succ]
      push_cast; ring
  rw [h]
  exact_mod_cast harmonic_le_one_add_log N

theorem bt3_sum_log (N : ℕ) : ∑ n ∈ Ioc 0 N, Real.log n = Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => simp [Finset.Ioc_self]
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne')]
    ring

theorem bt3_sum_log_div (N : ℕ) : ∑ n ∈ Ioc 0 N, (Real.log N - Real.log n) ≤ N := by
  rw [Finset.sum_sub_distrib, bt3_sum_log, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have h := Real.pow_div_factorial_le_exp (N : ℝ) hN'.le N
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_div (by positivity) hf.ne', Real.log_exp, Real.log_pow] at h2
  linarith

/-- Borne de `S(N) = ∑ μ χ log` à partir de `ψ_χ(y) = o(y)`. -/
theorem bt3_S_bound (χ : ℕ → ℂ) (hmul : ∀ a b, χ (a * b) = χ a * χ b) (hbd : ∀ n, ‖χ n‖ ≤ 1)
    {ε : ℝ} {Y : ℕ} (hε : 0 ≤ ε)
    (hY : ∀ y : ℕ, Y ≤ y → ‖∑ m ∈ Ioc 0 y, χ m * (ArithmeticFunction.vonMangoldt m : ℂ)‖ ≤ ε * y) (N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, (ArithmeticFunction.moebius n : ℂ) * χ n * (Real.log n : ℂ)‖
      ≤ ε * N * (1 + Real.log N) + ((Real.log 4 + 4) * Y) * N := by
  have h := bt3_S_identity χ hmul N
  have hS : ∑ n ∈ Ioc 0 N, (ArithmeticFunction.moebius n : ℂ) * χ n * (Real.log n : ℂ)
      = -∑ d ∈ Ioc 0 N, ((ArithmeticFunction.moebius d : ℂ) * χ d) *
          ∑ m ∈ Ioc 0 (N / d), χ m * (ArithmeticFunction.vonMangoldt m : ℂ) := by
    rw [← h, Finset.sum_neg_distrib, neg_neg]
  have hC : (0 : ℝ) ≤ (Real.log 4 + 4) * Y := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  have hψ : ∀ y : ℕ, ‖∑ m ∈ Ioc 0 y, χ m * (ArithmeticFunction.vonMangoldt m : ℂ)‖
      ≤ ε * y + (Real.log 4 + 4) * Y := by
    intro y
    by_cases hy : Y ≤ y
    · have := hY y hy; linarith
    · push Not at hy
      have hyr : (y : ℝ) ≤ Y := by exact_mod_cast hy.le
      have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      calc _ ≤ ∑ m ∈ Ioc 0 y, ‖χ m * (ArithmeticFunction.vonMangoldt m : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Ioc 0 y, ArithmeticFunction.vonMangoldt m := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            calc ‖χ m‖ * ArithmeticFunction.vonMangoldt m ≤ 1 * ArithmeticFunction.vonMangoldt m :=
                  mul_le_mul_of_nonneg_right (hbd m) ArithmeticFunction.vonMangoldt_nonneg
              _ = _ := one_mul _
        _ ≤ (Real.log 4 + 4) * y := bs2_psi_nat y
        _ ≤ (Real.log 4 + 4) * Y := mul_le_mul_of_nonneg_left hyr (by linarith)
        _ ≤ ε * y + (Real.log 4 + 4) * Y := by
            have : 0 ≤ ε * y := by positivity
            linarith
  have hmu : ∀ d : ℕ, ‖(ArithmeticFunction.moebius d : ℂ) * χ d‖ ≤ 1 := by
    intro d
    rw [norm_mul]
    have h1 : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := d)
      have e : ‖(ArithmeticFunction.moebius d : ℂ)‖ = |((ArithmeticFunction.moebius d : ℤ) : ℝ)| := by
        rw [show ((ArithmeticFunction.moebius d : ℤ) : ℂ) = (((ArithmeticFunction.moebius d : ℤ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
      rw [e]; exact_mod_cast this
    calc _ ≤ 1 * 1 := mul_le_mul h1 (hbd d) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [hS, norm_neg]
  calc _ ≤ ∑ d ∈ Ioc 0 N, ‖((ArithmeticFunction.moebius d : ℂ) * χ d) *
          ∑ m ∈ Ioc 0 (N / d), χ m * (ArithmeticFunction.vonMangoldt m : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Ioc 0 N, (ε * ((N : ℝ) / d) + (Real.log 4 + 4) * Y) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
        rw [norm_mul]
        have h2 := hψ (N / d)
        have h3 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le
        calc _ ≤ 1 * (ε * ((N / d : ℕ) : ℝ) + (Real.log 4 + 4) * Y) :=
              mul_le_mul (hmu d) h2 (norm_nonneg _) zero_le_one
          _ ≤ _ := by
              rw [one_mul]
              have := mul_le_mul_of_nonneg_left h3 hε
              linarith
    _ = ε * N * ∑ d ∈ Ioc 0 N, (1 : ℝ) / (d : ℝ) + ∑ d ∈ Ioc 0 N, (Real.log 4 + 4) * Y := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
    _ ≤ ε * N * (1 + Real.log N) + ((Real.log 4 + 4) * Y) * N := by
        rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_comm (N : ℝ)]
        have := bt3_harmonic N
        have h0 : 0 ≤ ε * N := by positivity
        have := mul_le_mul_of_nonneg_left this h0
        linarith

theorem bt3_M_bound (χ : ℕ → ℂ) (hbd : ∀ n, ‖χ n‖ ≤ 1) (N : ℕ) (hN : 2 ≤ N) :
    ‖∑ n ∈ Ioc 0 N, (ArithmeticFunction.moebius n : ℂ) * χ n‖ * Real.log N
      ≤ ‖∑ n ∈ Ioc 0 N, (ArithmeticFunction.moebius n : ℂ) * χ n * (Real.log n : ℂ)‖ + N := by
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have h1 : (∑ n ∈ Ioc 0 N, (ArithmeticFunction.moebius n : ℂ) * χ n) * (Real.log N : ℂ)
      = ∑ n ∈ Ioc 0 N, (ArithmeticFunction.moebius n : ℂ) * χ n * (Real.log n : ℂ)
        + ∑ n ∈ Ioc 0 N, (ArithmeticFunction.moebius n : ℂ) * χ n * ((Real.log N - Real.log n : ℝ) : ℂ) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast; ring
  have h2 : ‖∑ n ∈ Ioc 0 N, (ArithmeticFunction.moebius n : ℂ) * χ n * ((Real.log N - Real.log n : ℝ) : ℂ)‖ ≤ N := by
    refine le_trans (norm_sum_le _ _) (le_trans ?_ (bt3_sum_log_div N))
    refine Finset.sum_le_sum fun n hn => ?_
    have hn' := Finset.mem_Ioc.mp hn
    have hnr : (n : ℝ) ≤ N := by exact_mod_cast hn'.2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'.1
    have hd : 0 ≤ Real.log N - Real.log n := sub_nonneg.mpr (Real.log_le_log hn0 hnr)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
    have hmu : ‖(ArithmeticFunction.moebius n : ℂ) * χ n‖ ≤ 1 := by
      rw [norm_mul]
      have h1 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
        have := ArithmeticFunction.abs_moebius_le_one (n := n)
        have e : ‖(ArithmeticFunction.moebius n : ℂ)‖ = |((ArithmeticFunction.moebius n : ℤ) : ℝ)| := by
          rw [show ((ArithmeticFunction.moebius n : ℤ) : ℂ) = (((ArithmeticFunction.moebius n : ℤ) : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs]
        rw [e]; exact_mod_cast this
      calc _ ≤ 1 * 1 := mul_le_mul h1 (hbd n) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc _ ≤ 1 * (Real.log N - Real.log n) := mul_le_mul_of_nonneg_right hmu hd
      _ = _ := one_mul _
  have h3 := congrArg norm h1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog.le] at h3
  rw [h3]
  calc _ ≤ _ + _ := norm_add_le _ _
    _ ≤ _ := by linarith



theorem bt3_mu_chi_le (χ : ℕ → ℂ) (hbd : ∀ n, ‖χ n‖ ≤ 1) (n : ℕ) :
    ‖(ArithmeticFunction.moebius n : ℂ) * χ n‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := n)
    have e : ‖(ArithmeticFunction.moebius n : ℂ)‖ = |((ArithmeticFunction.moebius n : ℤ) : ℝ)| := by
      rw [show ((ArithmeticFunction.moebius n : ℤ) : ℂ) = (((ArithmeticFunction.moebius n : ℤ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
    rw [e]; exact_mod_cast this
  calc _ ≤ 1 * 1 := mul_le_mul h1 (hbd n) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `M(N) = ∑_{n ≤ N} μ(n)χ(n) = o(N)` à partir de `ψ_χ(y) = o(y)`. -/
theorem bt3_M_little (χ : ℕ → ℂ) (hmul : ∀ a b, χ (a * b) = χ a * χ b) (hbd : ∀ n, ‖χ n‖ ≤ 1)
    (hpsi : ∀ ε > 0, ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
      ‖∑ m ∈ Ioc 0 y, χ m * (ArithmeticFunction.vonMangoldt m : ℂ)‖ ≤ ε * y) :
    ∀ ε > 0, ∃ K : ℕ, ∀ n ≥ K, ‖∑ k ∈ Ioc 0 n, (ArithmeticFunction.moebius k : ℂ) * χ k‖ ≤ ε * n := by
  intro ε hε
  obtain ⟨Y, hY⟩ := hpsi (ε / 4) (by positivity)
  set C : ℝ := (Real.log 4 + 4) * Y with hC
  have hC0 : 0 ≤ C := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  set X0 : ℝ := max 1 (4 * (C + 1) / ε) with hX0
  refine ⟨⌈Real.exp X0⌉₊ + 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hnr : Real.exp X0 ≤ n := by
    have h1 : Real.exp X0 ≤ ⌈Real.exp X0⌉₊ := Nat.le_ceil _
    have h2 : (⌈Real.exp X0⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈Real.exp X0⌉₊ ≤ n)
    linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hnr
  have hL : X0 ≤ Real.log n := (Real.le_log_iff_exp_le hnpos).mpr hnr
  have hL1 : 1 ≤ Real.log n := le_trans (le_max_left _ _) hL
  have hL2 : 4 * (C + 1) / ε ≤ Real.log n := le_trans (le_max_right _ _) hL
  have hLpos : 0 < Real.log n := by linarith
  have h1 := bt3_M_bound χ hbd n hn2
  have h2 := bt3_S_bound χ hmul hbd (ε := ε / 4) (Y := Y) (by positivity) hY n
  have h3 : C + 1 ≤ ε / 4 * Real.log n := by
    rw [div_le_iff₀ hε] at hL2
    nlinarith
  have h4 : ‖∑ k ∈ Ioc 0 n, (ArithmeticFunction.moebius k : ℂ) * χ k‖ * Real.log n ≤ (ε * n) * Real.log n := by
    have hn' : (0 : ℝ) ≤ n := hnpos.le
    have e1 : ε / 4 * n * (1 + Real.log n) ≤ ε / 4 * n * (2 * Real.log n) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : (C + 1) * n ≤ ε / 4 * Real.log n * n := mul_le_mul_of_nonneg_right h3 hn'
    nlinarith
  exact le_of_mul_le_mul_right h4 hLpos


theorem bt3_f_le (a : ℝ) (ha : 1 ≤ a) : Real.log a / a ≤ 2 / Real.sqrt a := by
  have ha0 : 0 < a := by linarith
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hss : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
  have h1 : Real.log (Real.sqrt a) ≤ Real.sqrt a - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log (Real.sqrt a) = Real.log a / 2 := Real.log_sqrt ha0.le
  rw [div_le_div_iff₀ ha0 hs]
  have : Real.log a ≤ 2 * Real.sqrt a := by linarith
  nlinarith

theorem bt3_U_diff (χ : ℕ → ℂ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Ioc 0 n, χ k * (Real.log k : ℂ) / (k : ℂ) - ∑ k ∈ Ioc 0 m, χ k * (Real.log k : ℂ) / (k : ℂ)
      = ∑ k ∈ Ico (m + 1) (n + 1), χ k * (((Real.log k / k : ℝ)) : ℂ) := by
  have h := Finset.sum_Ioc_consecutive (fun k => χ k * (Real.log k : ℂ) / (k : ℂ)) (Nat.zero_le m) hmn
  rw [← h]
  rw [add_sub_cancel_left]
  have : Ioc m n = Ico (m + 1) (n + 1) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [this]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast; ring

/-- `∑ χ(m) log m / m` converge, avec reste `O(1/√j)`. -/
theorem bt3_U_limit (χ : ℕ → ℂ) (B : ℝ) (hB : ∀ m n, ‖∑ k ∈ Ico m n, χ k‖ ≤ B) :
    ∃ (U : ℂ) (W : ℝ),
      Tendsto (fun j : ℕ => ∑ m ∈ Ioc 0 j, χ m * (Real.log m : ℂ) / (m : ℂ)) atTop (𝓝 U) ∧
      ∀ j : ℕ, 1 ≤ j → ‖∑ m ∈ Ioc 0 j, χ m * (Real.log m : ℂ) / (m : ℂ) - U‖ ≤ W / Real.sqrt j := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 0)
  set Uf : ℕ → ℂ := fun j => ∑ m ∈ Ioc 0 j, χ m * (Real.log m : ℂ) / (m : ℂ) with hUf
  -- borne de bloc
  have hblock : ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      ‖Uf n - Uf m‖ ≤ B * (Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    intro m n hm hmn
    have e := bt3_U_diff χ hmn
    simp only [hUf]
    rw [e]
    have := bs2_abel_block χ (fun k => Real.log k / k) (m + 1) B hB ?_ ?_ (n + 1)
    · exact this
    · intro k hk
      have h3 : (3 : ℝ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
      have he : Real.exp 1 ≤ k := by
        have := Real.exp_one_lt_three; linarith
      have := Real.log_div_self_antitoneOn (Set.mem_Ici.mpr he)
        (Set.mem_Ici.mpr (by push_cast; linarith : Real.exp 1 ≤ ((k + 1 : ℕ) : ℝ)))
        (by push_cast; linarith)
      exact this
    · intro k hk
      have h3 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      exact div_nonneg (Real.log_nonneg h3) (by linarith)
  -- Cauchy
  have hcauchy : CauchySeq (fun n : ℕ => Uf (n + 2)) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * B / ε) ^ 2)
    refine ⟨N, fun n hn => ?_⟩
    have h := hblock (N + 2) (n + 2) (by omega) (by omega)
    have hf := bt3_f_le (((N + 2 + 1 : ℕ) : ℝ)) (by exact_mod_cast (by omega : 1 ≤ N + 2 + 1))
    rw [dist_eq_norm]
    have hpos : (0 : ℝ) < ((N + 2 + 1 : ℕ) : ℝ) := by positivity
    have hs : 2 * B / ε < Real.sqrt ((N + 2 + 1 : ℕ) : ℝ) := by
      rw [Real.lt_sqrt (by positivity)]
      push_cast; nlinarith
    have hsp : 0 < Real.sqrt ((N + 2 + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos
    have : B * (2 / Real.sqrt ((N + 2 + 1 : ℕ) : ℝ)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hsp]
      rw [div_lt_iff₀ hε] at hs
      linarith
    calc _ ≤ _ := h
      _ ≤ B * (2 / Real.sqrt ((N + 2 + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hf hB0
      _ < ε := this
  obtain ⟨U, hU⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hU' : Tendsto Uf atTop (𝓝 U) := (tendsto_add_atTop_iff_nat 2).mp hU
  -- reste
  have htail : ∀ j : ℕ, 2 ≤ j → ‖Uf j - U‖ ≤ 2 * B / Real.sqrt j := by
    intro j hj
    have hlim : Tendsto (fun n : ℕ => ‖Uf n - Uf j‖) atTop (𝓝 ‖U - Uf j‖) :=
      ((hU'.sub_const (Uf j)).norm)
    have hle : ‖U - Uf j‖ ≤ B * (Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop j] with n hn
      exact hblock j n hj hn
    have hf := bt3_f_le (((j + 1 : ℕ) : ℝ)) (by exact_mod_cast (by omega : 1 ≤ j + 1))
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hsj : 0 < Real.sqrt j := Real.sqrt_pos.mpr (by linarith)
    have hsle : Real.sqrt j ≤ Real.sqrt ((j + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    rw [norm_sub_rev]
    calc _ ≤ _ := hle
      _ ≤ B * (2 / Real.sqrt ((j + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hf hB0
      _ ≤ B * (2 / Real.sqrt j) := by
          apply mul_le_mul_of_nonneg_left _ hB0
          exact div_le_div_of_nonneg_left (by norm_num) hsj hsle
      _ = 2 * B / Real.sqrt j := by ring
  refine ⟨U, max (2 * B) ‖U‖, hU', fun j hj => ?_⟩
  rcases Nat.lt_or_ge j 2 with h | h
  · have hj1 : j = 1 := by omega
    subst hj1
    have : Uf 1 = 0 := by simp [hUf]
    show ‖Uf 1 - U‖ ≤ _
    rw [this, zero_sub, norm_neg]
    simp
  · calc ‖Uf j - U‖ ≤ 2 * B / Real.sqrt j := htail j h
      _ ≤ max (2 * B) ‖U‖ / Real.sqrt j :=
          div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)


/-- **Convergence générique.** Soit `χ` complètement multiplicatif, borné par 1, à sommes de blocs bornées, avec
`L = ∑ χ(m)/m ≠ 0` (reste `≤ B/(m+1)`), et `ψ_χ(y) = ∑_{m ≤ y} χ(m)Λ(m) = o(y)`. Alors `∑_{n ≤ N} χ(n)Λ(n)/n` converge. -/
theorem bt3_convergence (χ : ℕ → ℂ) (hmul : ∀ a b, χ (a * b) = χ a * χ b) (hone : χ 1 = 1)
    (hbd : ∀ n, ‖χ n‖ ≤ 1) (B : ℝ) (hB : ∀ m n, ‖∑ k ∈ Ico m n, χ k‖ ≤ B)
    (L : ℂ) (hL0 : L ≠ 0) (hL : ∀ m : ℕ, ‖L - ∑ k ∈ Ico 1 (m + 1), χ k / (k : ℂ)‖ ≤ B / ((m : ℝ) + 1))
    (hpsi : ∀ ε > 0, ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
      ‖∑ m ∈ Ioc 0 y, χ m * (ArithmeticFunction.vonMangoldt m : ℂ)‖ ≤ ε * y) :
    ∃ b : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ Ioc 0 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ))
      atTop (𝓝 b) := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 0)
  set c : ℕ → ℂ := fun k => (ArithmeticFunction.moebius k : ℂ) * χ k with hc
  have hcn : ∀ k, ‖c k‖ ≤ 1 := fun k => bt3_mu_chi_le χ hbd k
  have hM : ∀ ε > 0, ∃ K : ℕ, ∀ n ≥ K, ‖∑ k ∈ Ioc 0 n, c k‖ ≤ ε * n :=
    bt3_M_little χ hmul hbd hpsi
  -- (1) `∑ c(k)/k → 1/L`
  set v0 : ℕ → ℂ := fun j => (∑ m ∈ Ioc 0 j, χ m / (m : ℂ)) - L with hv0
  have hv0b : ∀ j : ℕ, 1 ≤ j → ‖v0 j‖ ≤ B / Real.sqrt j := by
    intro j hj
    have h := hL j
    have e : Ico 1 (j + 1) = Ioc 0 j := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
    rw [e] at h
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hsj : 0 < Real.sqrt j := Real.sqrt_pos.mpr (by linarith)
    have hsle : Real.sqrt j ≤ (j : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    rw [hv0]; simp only
    rw [norm_sub_rev]
    calc _ ≤ B / ((j : ℝ) + 1) := h
      _ ≤ B / Real.sqrt j := div_le_div_of_nonneg_left hB0 hsj hsle
  have hG0 := bt3_G c hcn hM v0 B hv0b
  have hA0 : Tendsto (fun N : ℕ => ∑ k ∈ Ioc 0 N, c k / (k : ℂ)) atTop (𝓝 (1 / L)) := by
    have hlim : Tendsto (fun N : ℕ => (1 - ∑ k ∈ Ioc 0 N, (c k / (k : ℂ)) * v0 (N / k)) / L) atTop
        (𝓝 ((1 - 0) / L)) := (tendsto_const_nhds.sub hG0).div_const L
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h := bt3_A0_identity χ hmul hone N hN
    have h2 : (1 : ℂ) = L * ∑ k ∈ Ioc 0 N, c k / (k : ℂ) + ∑ k ∈ Ioc 0 N, (c k / (k : ℂ)) * v0 (N / k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [h]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hv0, hc]
      ring
    rw [div_eq_iff hL0]
    linear_combination h2
  -- (2) `U`
  obtain ⟨U, W, hU, hW⟩ := bt3_U_limit χ B hB
  have hG1 := bt3_G c hcn hM (fun j => (∑ m ∈ Ioc 0 j, χ m * (Real.log m : ℂ) / (m : ℂ)) - U) W hW
  refine ⟨U * (1 / L), ?_⟩
  have hlim : Tendsto (fun N : ℕ => U * ∑ k ∈ Ioc 0 N, c k / (k : ℂ) +
      ∑ k ∈ Ioc 0 N, (c k / (k : ℂ)) * ((∑ m ∈ Ioc 0 (N / k), χ m * (Real.log m : ℂ) / (m : ℂ)) - U)) atTop
      (𝓝 (U * (1 / L) + 0)) := (hA0.const_mul U).add hG1
  rw [add_zero] at hlim
  refine hlim.congr fun N => ?_
  rw [bt3_A_identity χ hmul N]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc]
  ring


theorem bt3_class_limit {q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q) (ha' : a < q) :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (if n % q = a then ArithmeticFunction.vonMangoldt n else 0)) / (N : ℝ))
      atTop (𝓝 (1 / (q.totient : ℝ))) := by
  have hW := WeakPNT_AP hq ha ha'
  have heq : ∀ N : ℕ, ∑ n ∈ Ioc 0 N, (if n % q = a then ArithmeticFunction.vonMangoldt n else 0)
      = cumsum (fun n => if n % q = a then ArithmeticFunction.vonMangoldt n else 0) (N + 1) := by
    intro N
    unfold cumsum
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [ArithmeticFunction.map_zero, ite_self, zero_add]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
  have h1 : Tendsto (fun N : ℕ => cumsum (fun n => if n % q = a then ArithmeticFunction.vonMangoldt n else 0) (N + 1)
      / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 (1 / (q.totient : ℝ))) :=
    hW.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    push_cast; field_simp
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [heq N]
  have : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp


theorem bt3_sum_range_char {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) :
    ∑ a ∈ Finset.range q, ψ (a : ZMod q) = 0 := by
  have h0 := MulChar.sum_eq_zero_of_ne_one hψ
  rw [← h0]
  have : (Finset.univ : Finset (ZMod q)) = (Finset.range q).image (fun a : ℕ => (a : ZMod q)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_image, Finset.mem_range, true_iff]
    obtain ⟨a, ha⟩ := ZMod.natCast_zmod_surjective x
    refine ⟨a % q, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q)), ?_⟩
    rw [ZMod.natCast_mod, ha]
  rw [this, Finset.sum_image]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have := (ZMod.natCast_eq_natCast_iff' a b q).mp hab
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem bt3_psi_tendsto {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, ψ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) / (N : ℂ))
      atTop (𝓝 0) := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  set cs : ℕ → ℕ → ℝ := fun a N => ∑ n ∈ Ioc 0 N, (if n % q = a then ArithmeticFunction.vonMangoldt n else 0) with hcs
  have key : ∀ N : ℕ, ∑ n ∈ Ioc 0 N, ψ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)
      = ∑ a ∈ Finset.range q, ψ (a : ZMod q) * ((cs a N : ℝ) : ℂ) := by
    intro N
    simp only [hcs]
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_eq_single (n % q)]
    · simp [ZMod.natCast_mod]
    · intro a _ hne
      have : n % q ≠ a := fun h => hne h.symm
      simp [this]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) h
  have hterm : ∀ a ∈ Finset.range q, Tendsto (fun N : ℕ => ψ (a : ZMod q) * (((cs a N / N : ℝ)) : ℂ)) atTop
      (𝓝 (ψ (a : ZMod q) * (((1 / (q.totient : ℝ)) : ℝ) : ℂ))) := by
    intro a ha
    have haq : a < q := Finset.mem_range.mp ha
    by_cases hcop : a.Coprime q
    · exact (Complex.continuous_ofReal.tendsto _ |>.comp (bt3_class_limit hq hcop haq)).const_mul _
    · have hz : ψ (a : ZMod q) = 0 := by
        apply MulChar.map_nonunit
        rwa [ZMod.isUnit_iff_coprime]
      simp only [hz, zero_mul]
      exact tendsto_const_nhds
  have hsum := tendsto_finsetSum (Finset.range q) hterm
  have hlim : ∑ a ∈ Finset.range q, ψ (a : ZMod q) * (((1 / (q.totient : ℝ)) : ℝ) : ℂ) = 0 := by
    rw [← Finset.sum_mul, bt3_sum_range_char ψ hψ, zero_mul]
  rw [hlim] at hsum
  refine hsum.congr fun N => ?_
  rw [key N, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  push_cast
  ring

theorem bt3_psi_o {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) :
    ∀ ε > 0, ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
      ‖∑ m ∈ Ioc 0 y, ψ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)‖ ≤ ε * y := by
  intro ε hε
  have h := bt3_psi_tendsto ψ hψ
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N0, hN0⟩ := h ε hε
  refine ⟨max N0 1, fun y hy => ?_⟩
  have hy1 : 1 ≤ y := le_trans (le_max_right _ _) hy
  have h2 := hN0 y (le_trans (le_max_left _ _) hy)
  rw [dist_zero_right, norm_div, Complex.norm_natCast] at h2
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy1
  rw [div_lt_iff₀ hyr] at h2
  linarith

/-- **Cible (b), cas général.** Pour tout caractère de Dirichlet non principal `ψ` modulo `q`,
`∑_{k ≤ N} ψ(k)Λ(k)/k` converge. -/
theorem bt3_dirichlet_converges {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (hψ : ψ ≠ 1) :
    ∃ b : ℂ, Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, ψ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ) / (k : ℂ))
      atTop (𝓝 b) := by
  obtain ⟨B, hB⟩ := bs2_block hψ
  obtain ⟨L, hL0, hL⟩ := bs2_Lval hψ B hB
  obtain ⟨b, hb⟩ := bt3_convergence (fun n : ℕ => ψ (n : ZMod q))
    (fun a b => by simp [Nat.cast_mul])
    (by simp) (fun n => DirichletCharacter.norm_le_one ψ _) B hB L hL0 hL (bt3_psi_o ψ hψ)
  refine ⟨b, ?_⟩
  have e : ∀ N : ℕ, Finset.Icc 1 N = Ioc 0 N := fun N => by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  simpa only [e] using hb


section Twisted
variable (d : ℕ) [Fact d.Prime]

/-- **Cible (b) : convergence des sommes de Mertens tordues pour `χ_K`.**
C'est exactement l'hypothèse `hb` de `primeError_one_tendsto_of_inputs` (StepBS3). -/
theorem bt3_twisted_mertens_converges (hd2 : d ≠ 2) :
    ∃ b : ℝ, Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, chr d k * ArithmeticFunction.vonMangoldt k / k)
      atTop (𝓝 b) := by
  have : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  obtain ⟨b, hb⟩ := bt3_dirichlet_converges (chic d) (chic_ne_one d hd2)
  refine ⟨b.re, ?_⟩
  have e : ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, (chic d) (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ) / (k : ℂ)
      = ((∑ k ∈ Finset.Icc 1 N, chr d k * ArithmeticFunction.vonMangoldt k / k : ℝ) : ℂ) := by
    intro N
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [chic_apply]
  have h := (Complex.continuous_re.tendsto b).comp hb
  refine h.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [e N, Complex.ofReal_re]

/-- Corollaire bon marché du port : `∑_{k ≤ N} χ_K(k)Λ(k) = o(N)` (quotient → 0). -/
theorem bt3_twisted_psi_tendsto (hd2 : d ≠ 2) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, chr d k * ArithmeticFunction.vonMangoldt k) / (N : ℝ))
      atTop (𝓝 0) := by
  have : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  have h := bt3_psi_tendsto (chic d) (chic_ne_one d hd2)
  have h2 := (Complex.continuous_re.tendsto 0).comp h
  simp only [Complex.zero_re] at h2
  refine h2.congr fun N => ?_
  simp only [Function.comp_apply]
  have e : ∑ n ∈ Ioc 0 N, (chic d) (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)
      = ((∑ k ∈ Finset.Icc 1 N, chr d k * ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr ?_ fun k _ => by rw [chic_apply]
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [e, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Même corollaire sous la forme `=o[atTop]`. -/
theorem bt3_twisted_psi_isLittleO (hd2 : d ≠ 2) :
    (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, chr d k * ArithmeticFunction.vonMangoldt k)
      =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · exact bt3_twisted_psi_tendsto d hd2
  · filter_upwards [eventually_ge_atTop 1] with N hN h
    exact absurd h (by exact_mod_cast (by omega : N ≠ 0))

end Twisted

end RHClosure

assert_avoids RHClosure.bt3_G : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt3_M_little : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt3_convergence : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt3_psi_tendsto : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt3_psi_o : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt3_dirichlet_converges : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt3_twisted_mertens_converges : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt3_twisted_psi_tendsto : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.bt3_twisted_psi_isLittleO : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis

#print axioms RHClosure.bt3_G
#print axioms RHClosure.bt3_M_little
#print axioms RHClosure.bt3_convergence
#print axioms RHClosure.bt3_psi_tendsto
#print axioms RHClosure.bt3_psi_o
#print axioms RHClosure.bt3_dirichlet_converges
#print axioms RHClosure.bt3_twisted_mertens_converges
#print axioms RHClosure.bt3_twisted_psi_tendsto
#print axioms RHClosure.bt3_twisted_psi_isLittleO

audit_external RHClosure.bt3_G
audit_external RHClosure.bt3_M_little
audit_external RHClosure.bt3_convergence
audit_external RHClosure.bt3_psi_tendsto
audit_external RHClosure.bt3_psi_o
audit_external RHClosure.bt3_dirichlet_converges
audit_external RHClosure.bt3_twisted_mertens_converges
audit_external RHClosure.bt3_twisted_psi_tendsto
audit_external RHClosure.bt3_twisted_psi_isLittleO
