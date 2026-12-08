import Bridge.StepAK
import New.Endgame.PrimeError
import RHV6Fresh.PNTPort.Consequences
import RHV6Fresh.Terminal.OffCarrier
import Bridge.StepZ

/-!
# E518 BS3 : barreau L2, cas `M = 1` : `primeError d 1 x`

Résultat obtenu (voir les énoncés finaux) : borne bilatérale `|primeError d 1 x| ≤ C` pour `x ≥ 1` (d premier ≠ 2),
en particulier au premier de raccord de toute porteuse OFF, et `ψ(x)/x → 1` (notre port PNT).
Aucun théorème du paquet externe n'est appelé : seulement ses définitions (`primeError`, `lambdaSum`, `lambdaClass`,
`logDerivMean`, `chiK`).
-/

attribute [-instance] complexPlace instSecondCountableTopologyComplex_lib instContinuousAddComplex_lib
  instValuativeArcComplex IsAICLocal.toIsDomain instIsAICLocal instIsAICOfIsAlgClosed
attribute [-simp] NeZero.ne

open ArithmeticFunction Finset Filter Real
local notation "Lam" => ArithmeticFunction.vonMangoldt

namespace RHClosure
theorem sum_log_eq_sum_vonMangoldt_floor (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Real.log n = ∑ d ∈ Ioc 0 N, Lam d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∀ n ∈ Ioc 0 N, Real.log n = ∑ d ∈ n.divisors, Lam d := fun n _ => vonMangoldt_sum.symm
  rw [Finset.sum_congr rfl h1]
  have h2 : ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, Lam d
      = ∑ d ∈ Ioc 0 N, ∑ n ∈ (Ioc 0 N).filter (fun n => d ∣ n), Lam d := by
    refine Finset.sum_comm' ?_
    intro n d
    simp only [Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h0, hN⟩, hd, hn⟩
      have hdn : d ≤ n := Nat.le_of_dvd h0 hd
      exact ⟨⟨⟨h0, hN⟩, hd⟩, Nat.pos_of_dvd_of_pos hd h0, by omega⟩
    · rintro ⟨⟨⟨h0, hN⟩, hd⟩, h3, h4⟩
      exact ⟨⟨h0, hN⟩, hd, by omega⟩
  rw [h2]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]





theorem psi_nat_eq (N : ℕ) : Chebyshev.psi (N : ℝ) = ∑ d ∈ Ioc 0 N, Lam d := by
  simp [Chebyshev.psi]

section Abel
variable (c f : ℕ → ℝ)

/-- partial sums -/
noncomputable def pSum (c : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Ioc 0 n, c k

theorem abel_shift (N : ℕ) : ∀ M : ℕ, N ≤ M →
    ∑ n ∈ Ioc N M, c n * f n = (pSum c M - pSum c N) * f (M + 1)
      + ∑ n ∈ Ioc N M, (pSum c n - pSum c N) * (f n - f (n + 1)) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp only [Finset.Ioc_self, Finset.sum_empty, sub_self, zero_mul, add_zero]
  | succ M hM ih =>
    rw [Finset.sum_Ioc_succ_top hM, Finset.sum_Ioc_succ_top hM, ih]
    have hP : pSum c (M + 1) = pSum c M + c (M + 1) := by
      unfold pSum; rw [Finset.sum_Ioc_succ_top (Nat.zero_le M)]
    rw [hP]; ring

theorem telescope_Ioc (N : ℕ) : ∀ M : ℕ, N ≤ M →
    ∑ n ∈ Ioc N M, (f n - f (n + 1)) = f (N + 1) - f (M + 1) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp only [Finset.Ioc_self, Finset.sum_empty, sub_self]
  | succ M hM ih => rw [Finset.sum_Ioc_succ_top hM, ih]; ring

theorem abel_tail {B : ℝ} (hB : ∀ n, |pSum c n| ≤ B) (N : ℕ)
    (hf0 : ∀ n, N + 1 ≤ n → 0 ≤ f n) (hf1 : ∀ n, N + 1 ≤ n → f (n + 1) ≤ f n)
    (M : ℕ) (hM : N ≤ M) :
    |∑ n ∈ Ioc N M, c n * f n| ≤ 2 * B * f (N + 1) := by
  rw [abel_shift c f N M hM]
  have hd : ∀ n, |pSum c n - pSum c N| ≤ 2 * B := fun n =>
    (abs_sub _ _).trans (by linarith [hB n, hB N])
  have h1 : |(pSum c M - pSum c N) * f (M + 1)| ≤ 2 * B * f (M + 1) := by
    rw [abs_mul, abs_of_nonneg (hf0 _ (by omega))]
    exact mul_le_mul_of_nonneg_right (hd M) (hf0 _ (by omega))
  have h2 : |∑ n ∈ Ioc N M, (pSum c n - pSum c N) * (f n - f (n + 1))|
      ≤ 2 * B * (f (N + 1) - f (M + 1)) := by
    rw [← telescope_Ioc f N M hM, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn' := Finset.mem_Ioc.mp hn
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hf1 n (by omega)))]
    exact mul_le_mul_of_nonneg_right (hd n) (sub_nonneg.mpr (hf1 n (by omega)))
  calc _ ≤ |(pSum c M - pSum c N) * f (M + 1)|
        + |∑ n ∈ Ioc N M, (pSum c n - pSum c N) * (f n - f (n + 1))| := abs_add_le _ _
    _ ≤ _ := by linarith

end Abel

theorem rpow_diff_le (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    0 ≤ (n : ℝ) ^ (-s) - ((n : ℝ) + 1) ^ (-s) ∧
    (n : ℝ) ^ (-s) - ((n : ℝ) + 1) ^ (-s) ≤ 2 / (n : ℝ) ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  constructor
  · have := Real.rpow_le_rpow_of_nonpos hn0 (by linarith : (n : ℝ) ≤ n + 1) (by linarith : -s ≤ 0)
    linarith
  · -- (n+1)^(-s) = n^(-s) * (1+1/n)^(-s)
    have hy : (1 : ℝ) ≤ 1 + 1 / n := by have : 0 ≤ 1 / (n : ℝ) := by positivity
                                        linarith
    have e : ((n : ℝ) + 1) ^ (-s) = (n : ℝ) ^ (-s) * (1 + 1 / (n : ℝ)) ^ (-s) := by
      rw [← Real.mul_rpow hn0.le (by linarith)]
      congr 1; field_simp
    -- 1 - y^(-s) ≤ s * log y ≤ s / n
    have h3 : 1 - (1 + 1 / (n : ℝ)) ^ (-s) ≤ s * (1 / n) := by
      have hpos : (0 : ℝ) < 1 + 1 / n := by linarith
      have e2 : (1 + 1 / (n : ℝ)) ^ (-s) = Real.exp (-s * Real.log (1 + 1 / n)) := by
        rw [Real.rpow_def_of_pos hpos]; ring_nf
      rw [e2]
      have := Real.add_one_le_exp (-s * Real.log (1 + 1 / (n : ℝ)))
      have hl : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / n := by
        have := Real.log_le_sub_one_of_pos hpos; linarith
      have hl0 : 0 ≤ Real.log (1 + 1 / (n : ℝ)) := Real.log_nonneg hy
      nlinarith
    have h4 : (n : ℝ) ^ (-s) ≤ 1 / n := by
      rw [Real.rpow_neg hn0.le]
      have : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le hn' h1
      rw [Real.rpow_one] at this
      exact one_div_le_one_div_of_le hn0 this |>.trans' (by rw [one_div]) |>.trans (le_of_eq rfl)
    have h5 : (n : ℝ) ^ (-s) ≥ 0 := by positivity
    rw [e]
    calc (n : ℝ) ^ (-s) - (n : ℝ) ^ (-s) * (1 + 1 / (n : ℝ)) ^ (-s)
        = (n : ℝ) ^ (-s) * (1 - (1 + 1 / (n : ℝ)) ^ (-s)) := by ring
      _ ≤ (1 / n) * (s * (1 / n)) := by
          apply mul_le_mul h4 h3 _ (by positivity)
          have : (1 + 1 / (n : ℝ)) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith)
          linarith
      _ ≤ 2 / (n : ℝ) ^ 2 := by
          have : (1 / (n : ℝ)) * (s * (1 / n)) = s / n ^ 2 := by field_simp
          rw [this]
          exact div_le_div_of_nonneg_right h2 (by positivity)


section Char
variable (d : ℕ) [Fact d.Prime]

/-- Le caractère (·/d) sur ℕ, à valeurs réelles. -/
noncomputable def chr (n : ℕ) : ℝ := (((chiK d) (n : ZMod d) : ℤ) : ℝ)

theorem chr_mul (a b : ℕ) : chr d (a * b) = chr d a * chr d b := by
  unfold chr; rw [Nat.cast_mul, map_mul]; push_cast; rfl

theorem chr_add_period (n : ℕ) : chr d (n + d) = chr d n := by
  unfold chr
  have : ((n + d : ℕ) : ZMod d) = (n : ZMod d) := by simp
  rw [this]

theorem abs_chr_le (n : ℕ) : |chr d n| ≤ 1 := by
  unfold chr
  by_cases h : ((n : ZMod d)) = 0
  · have : (chiK d) (n : ZMod d) = 0 := by rw [h]; exact MulChar.map_zero _
    rw [this]; simp
  · have h2 : (chiK d) (n : ZMod d) = 1 ∨ (chiK d) (n : ZMod d) = -1 :=
      by unfold chiK; convert quadraticChar_dichotomy (F := ZMod d) h
    rcases h2 with h1 | h1 <;> rw [h1] <;> simp

theorem chr_period_sum (hd2 : d ≠ 2) (n : ℕ) : ∑ j ∈ range d, chr d (n + j) = 0 := by
  haveI : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  have hring : ringChar (ZMod d) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hd2
  have h0 := quadraticChar_sum_zero hring
  have hinj : Set.InjOn (fun j : ℕ => ((n + j : ℕ) : ZMod d)) (range d : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have : ((n + a : ℕ) : ZMod d) = ((n + b : ℕ) : ZMod d) := hab
    rw [ZMod.natCast_eq_natCast_iff] at this
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' n this) ha hb
  have himg : (range d).image (fun j : ℕ => ((n + j : ℕ) : ZMod d)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, ZMod.card]
  rw [← himg, Finset.sum_image hinj] at h0
  unfold chr
  rw [← Int.cast_sum]
  have e : chiK d = quadraticChar (ZMod d) := by unfold chiK; congr; exact Subsingleton.elim _ _
  rw [e]
  exact_mod_cast h0


theorem abs_pSum_chr_le (hd2 : d ≠ 2) (n : ℕ) : |pSum (chr d) n| ≤ d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n ≤ d
    · unfold pSum
      calc |∑ k ∈ Ioc 0 n, chr d k| ≤ ∑ k ∈ Ioc 0 n, |chr d k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Ioc 0 n, (1 : ℝ) := Finset.sum_le_sum fun k _ => abs_chr_le d k
        _ = n := by simp
        _ ≤ d := by exact_mod_cast hn
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + d := ⟨n - d, by omega⟩
      have hd0 : 0 < d := (Fact.out : d.Prime).pos
      have h1 : pSum (chr d) (m + d) = pSum (chr d) m + ∑ k ∈ Ioc m (m + d), chr d k := by
        unfold pSum; rw [Finset.sum_Ioc_consecutive _ (Nat.zero_le m) (by omega)]
      have h2 : ∑ k ∈ Ioc m (m + d), chr d k = 0 := by
        rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range]
        have : (m + d + 1) - (m + 1) = d := by omega
        rw [this]
        have := chr_period_sum d hd2 (m + 1)
        simpa [Nat.succ_eq_add_one] using this
      rw [h1, h2, add_zero]
      exact ih m (by omega)


/-- somme partielle de χ(n)/n -/
noncomputable def gsum (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, chr d n * (1 / (n : ℝ))

theorem abs_gsum_sub_le (hd2 : d ≠ 2) (N M : ℕ) (hNM : N ≤ M) :
    |gsum d M - gsum d N| ≤ 2 * d * (1 / ((N + 1 : ℕ) : ℝ)) := by
  have h := abel_tail (chr d) (fun n : ℕ => 1 / (n : ℝ)) (abs_pSum_chr_le d hd2) N
    (fun n hn => by positivity)
    (fun n hn => by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have : (n : ℝ) ≤ n + 1 := by linarith
      push_cast
      exact one_div_le_one_div_of_le (by positivity) this) M hNM
  have e : gsum d M - gsum d N = ∑ n ∈ Ioc N M, chr d n * (1 / (n : ℝ)) := by
    unfold gsum
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le N) hNM]; ring
  rw [e]; exact h

theorem exists_gsum_limit (hd2 : d ≠ 2) : ∃ L : ℝ, Tendsto (gsum d) atTop (nhds L) ∧
    ∀ N : ℕ, |L - gsum d N| ≤ 2 * d * (1 / ((N + 1 : ℕ) : ℝ)) := by
  have hc : CauchySeq (gsum d) := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * d * (1 / ((N + 1 : ℕ) : ℝ))) ?_ ?_
    · intro n m N hn hm
      rw [Real.dist_eq]
      rcases le_total n m with h | h
      · calc |gsum d n - gsum d m| = |gsum d m - gsum d n| := abs_sub_comm _ _
          _ ≤ 2 * d * (1 / ((n + 1 : ℕ) : ℝ)) := abs_gsum_sub_le d hd2 n m h
          _ ≤ _ := by
            have : (N + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hn
            push_cast
            have : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            have : (0 : ℝ) ≤ 2 * d := by positivity
            nlinarith
      · calc |gsum d n - gsum d m| ≤ 2 * d * (1 / ((m + 1 : ℕ) : ℝ)) := abs_gsum_sub_le d hd2 m n h
          _ ≤ _ := by
            push_cast
            have : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) (by have : (N : ℝ) ≤ m := by exact_mod_cast hm
                                                           linarith)
            have : (0 : ℝ) ≤ 2 * d := by positivity
            nlinarith
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * (d : ℝ))
      simpa [mul_assoc] using this
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, hL, fun N => ?_⟩
  have h2 : Tendsto (fun M => |gsum d M - gsum d N|) atTop (nhds |L - gsum d N|) :=
    (hL.sub_const _).abs
  have h3 : |L - gsum d N| ≤ 2 * d * (1 / ((N + 1 : ℕ) : ℝ)) := by
    refine le_of_tendsto h2 ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    exact abs_gsum_sub_le d hd2 N M hM
  exact h3


theorem log_div_le_one (n : ℕ) : Real.log n / n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have hn : (0 : ℝ) < n := by exact_mod_cast h
    rw [div_le_one hn]; exact Real.log_le_self hn.le

theorem abs_sum_chr_log_div_le (hd2 : d ≠ 2) (M : ℕ) :
    |∑ n ∈ Ioc 0 M, chr d n * (Real.log n / n)| ≤ 2 + 2 * d := by
  have hterm : ∀ n : ℕ, |chr d n * (Real.log n / n)| ≤ 1 := by
    intro n
    rw [abs_mul]
    have h0 : 0 ≤ Real.log n / n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · exact div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n)
    rw [abs_of_nonneg h0]
    calc |chr d n| * (Real.log n / n) ≤ 1 * 1 :=
          mul_le_mul (abs_chr_le d n) (log_div_le_one n) h0 zero_le_one
      _ = 1 := one_mul 1
  by_cases hM : M ≤ 2
  · calc |∑ n ∈ Ioc 0 M, chr d n * (Real.log n / n)|
        ≤ ∑ n ∈ Ioc 0 M, |chr d n * (Real.log n / n)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Ioc 0 M, (1 : ℝ) := Finset.sum_le_sum fun n _ => hterm n
      _ = M := by simp
      _ ≤ 2 + 2 * d := by
        have : (M : ℝ) ≤ 2 := by exact_mod_cast hM
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith
  · have hM' : 2 ≤ M := by omega
    have hsplit : ∑ n ∈ Ioc 0 M, chr d n * (Real.log n / n)
        = ∑ n ∈ Ioc 0 2, chr d n * (Real.log n / n) + ∑ n ∈ Ioc 2 M, chr d n * (Real.log n / n) :=
      (Finset.sum_Ioc_consecutive _ (Nat.zero_le 2) hM').symm
    have h1 : |∑ n ∈ Ioc 0 2, chr d n * (Real.log n / n)| ≤ 2 := by
      calc _ ≤ ∑ n ∈ Ioc 0 2, |chr d n * (Real.log n / n)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Ioc 0 2, (1 : ℝ) := Finset.sum_le_sum fun n _ => hterm n
        _ = 2 := by simp
    have h2 := abel_tail (chr d) (fun n : ℕ => Real.log n / n) (abs_pSum_chr_le d hd2) 2
      (fun n hn => div_nonneg (Real.log_natCast_nonneg n) (Nat.cast_nonneg n))
      (fun n hn => by
        have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
        have he : Real.exp 1 ≤ 3 := by
          have := Real.exp_one_lt_d9; linarith
        push_cast
        exact Real.log_div_self_antitoneOn (le_trans he h3) (le_trans he (by linarith))
          (by linarith)) M hM'
    have h3 : (2 : ℝ) * d * (Real.log ((2 + 1 : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ)) ≤ 2 * d := by
      have := log_div_le_one (2 + 1)
      have : (0 : ℝ) ≤ 2 * d := by positivity
      nlinarith
    rw [hsplit]
    calc _ ≤ |∑ n ∈ Ioc 0 2, chr d n * (Real.log n / n)| + |∑ n ∈ Ioc 2 M, chr d n * (Real.log n / n)| :=
          abs_add_le _ _
      _ ≤ _ := by linarith


theorem sum_filter_dvd_div (N a : ℕ) (ha : 0 < a) (h : ℕ → ℝ) :
    ∑ n ∈ (Ioc 0 N).filter (fun n => a ∣ n), h (n / a) = ∑ b ∈ Ioc 0 (N / a), h b := by
  refine Finset.sum_nbij' (fun n => n / a) (fun b => a * b) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    obtain ⟨⟨h0, hN⟩, ⟨c, rfl⟩⟩ := hn
    rw [Nat.mul_div_cancel_left _ ha]
    refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h0), ?_⟩
    exact (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hN)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hb ⊢
    refine ⟨⟨Nat.mul_pos ha hb.1, ?_⟩, dvd_mul_right _ _⟩
    have := (Nat.le_div_iff_mul_le ha).mp hb.2
    rw [mul_comm]; exact this
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    exact Nat.mul_div_cancel' hn.2
  · intro b hb
    exact Nat.mul_div_cancel_left _ ha
  · intro n hn; rfl

theorem hyperbola_identity (N : ℕ) :
    ∑ n ∈ Ioc 0 N, chr d n * (Real.log n / n)
      = ∑ a ∈ Ioc 0 N, (chr d a * Lam a / a) * gsum d (N / a) := by
  have h1 : ∀ n ∈ Ioc 0 N, chr d n * (Real.log n / n)
      = ∑ a ∈ n.divisors, (chr d a * Lam a / a) * (chr d (n / a) * (1 / ((n / a : ℕ) : ℝ))) := by
    intro n hn
    have hn0 : 0 < n := (Finset.mem_Ioc.mp hn).1
    rw [← ArithmeticFunction.vonMangoldt_sum (n := n), Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨b, rfl⟩ := Nat.dvd_of_mem_divisors ha
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; simp at hn0
      · exact h
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h; simp at hn0
      · exact h
    rw [Nat.mul_div_cancel_left _ ha0, chr_mul]
    have : (a : ℝ) ≠ 0 := by exact_mod_cast ha0.ne'
    have : (b : ℝ) ≠ 0 := by exact_mod_cast hb0.ne'
    push_cast
    field_simp
  rw [Finset.sum_congr rfl h1]
  have h2 : ∑ n ∈ Ioc 0 N, ∑ a ∈ n.divisors, (chr d a * Lam a / a) * (chr d (n / a) * (1 / ((n / a : ℕ) : ℝ)))
      = ∑ a ∈ Ioc 0 N, ∑ n ∈ (Ioc 0 N).filter (fun n => a ∣ n),
          (chr d a * Lam a / a) * (chr d (n / a) * (1 / ((n / a : ℕ) : ℝ))) := by
    refine Finset.sum_comm' ?_
    intro n a
    simp only [Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h0, hN⟩, hd, hn⟩
      have hdn : a ≤ n := Nat.le_of_dvd h0 hd
      exact ⟨⟨⟨h0, hN⟩, hd⟩, Nat.pos_of_dvd_of_pos hd h0, by omega⟩
    · rintro ⟨⟨⟨h0, hN⟩, hd⟩, h3, h4⟩
      exact ⟨⟨h0, hN⟩, hd, by omega⟩
  rw [h2]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha0 : 0 < a := (Finset.mem_Ioc.mp ha).1
  rw [← Finset.mul_sum, sum_filter_dvd_div N a ha0 (fun b => chr d b * (1 / (b : ℝ)))]
  rfl


/-- la somme tordue `∑_{a ≤ N} χ(a) Λ(a) / a` -/
noncomputable def tsum_tw (N : ℕ) : ℝ := ∑ a ∈ Ioc 0 N, chr d a * Lam a / a

theorem twisted_aux (hd2 : d ≠ 2) {L : ℝ}
    (hL : ∀ N : ℕ, |L - gsum d N| ≤ 2 * d * (1 / ((N + 1 : ℕ) : ℝ))) (N : ℕ) (hN : 1 ≤ N) :
    |L * tsum_tw d N| ≤ (2 + 2 * d) + 2 * d * (Real.log 4 + 4) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hid := hyperbola_identity d N
  have hsplit : ∑ a ∈ Ioc 0 N, (chr d a * Lam a / a) * gsum d (N / a)
      = L * tsum_tw d N + ∑ a ∈ Ioc 0 N, (chr d a * Lam a / a) * (gsum d (N / a) - L) := by
    unfold tsum_tw
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hrem : |∑ a ∈ Ioc 0 N, (chr d a * Lam a / a) * (gsum d (N / a) - L)|
      ≤ 2 * d * (Real.log 4 + 4) := by
    have hterm : ∀ a ∈ Ioc 0 N, |(chr d a * Lam a / a) * (gsum d (N / a) - L)|
        ≤ 2 * d * (Lam a / N) := by
      intro a ha
      have ha0 : 0 < a := (Finset.mem_Ioc.mp ha).1
      have haN : a ≤ N := (Finset.mem_Ioc.mp ha).2
      have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
      have hlam : 0 ≤ Lam a := ArithmeticFunction.vonMangoldt_nonneg
      have h1 : |gsum d (N / a) - L| ≤ 2 * d * (1 / ((N / a + 1 : ℕ) : ℝ)) := by
        rw [abs_sub_comm]; exact hL _
      have h2 : (1 / ((N / a + 1 : ℕ) : ℝ)) ≤ a / N := by
        rw [div_le_div_iff₀ (by positivity) hN']
        have : (N : ℝ) ≤ a * ((N / a + 1 : ℕ) : ℝ) := by
          have := Nat.lt_succ_iff.mpr (le_refl (N / a))
          have h3 : N < a * (N / a + 1) := by
            have := Nat.lt_mul_div_succ N ha0
            simpa [mul_comm] using this
          exact_mod_cast h3.le
        linarith
      have h3 : 0 ≤ (2 : ℝ) * d := by positivity
      rw [abs_mul]
      have e1 : |chr d a * Lam a / a| ≤ Lam a / a := by
        rw [abs_div, abs_mul, abs_of_nonneg hlam, abs_of_pos ha']
        apply div_le_div_of_nonneg_right _ ha'.le
        calc |chr d a| * Lam a ≤ 1 * Lam a := mul_le_mul_of_nonneg_right (abs_chr_le d a) hlam
          _ = Lam a := one_mul _
      calc |chr d a * Lam a / a| * |gsum d (N / a) - L|
          ≤ (Lam a / a) * (2 * d * (a / N)) := by
            apply mul_le_mul e1 (h1.trans (mul_le_mul_of_nonneg_left h2 h3)) (abs_nonneg _)
              (by positivity)
        _ = 2 * d * (Lam a / N) := by field_simp
    calc _ ≤ ∑ a ∈ Ioc 0 N, |(chr d a * Lam a / a) * (gsum d (N / a) - L)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Ioc 0 N, 2 * d * (Lam a / N) := Finset.sum_le_sum hterm
      _ = 2 * d * (Chebyshev.psi (N : ℝ) / N) := by
          rw [psi_nat_eq, ← Finset.mul_sum, ← Finset.sum_div]
      _ ≤ 2 * d * (Real.log 4 + 4) := by
          have := Chebyshev.psi_le_const_mul_self hN'.le
          have h3 : 0 ≤ (2 : ℝ) * d := by positivity
          apply mul_le_mul_of_nonneg_left _ h3
          rw [div_le_iff₀ hN']; linarith
  have hlog := abs_sum_chr_log_div_le d hd2 N
  have : L * tsum_tw d N = ∑ n ∈ Ioc 0 N, chr d n * (Real.log n / n)
      - ∑ a ∈ Ioc 0 N, (chr d a * Lam a / a) * (gsum d (N / a) - L) := by
    rw [hid, hsplit]; ring
  rw [this]
  calc _ ≤ |∑ n ∈ Ioc 0 N, chr d n * (Real.log n / n)|
        + |∑ a ∈ Ioc 0 N, (chr d a * Lam a / a) * (gsum d (N / a) - L)| := abs_sub _ _
    _ ≤ _ := by linarith


theorem pSum_zero (c : ℕ → ℝ) : pSum c 0 = 0 := by
  unfold pSum; rw [Finset.Ioc_self, Finset.sum_empty]

/-- la série d'Abel de `L(s, χ)`. -/
noncomputable def Gs (s : ℝ) : ℝ :=
  ∑' n : ℕ, pSum (chr d) n * ((n : ℝ) ^ (-s) - ((n : ℝ) + 1) ^ (-s))

theorem Gs_continuousOn (hd2 : d ≠ 2) : ContinuousOn (Gs d) (Set.Icc 1 2) := by
  unfold Gs
  have hu : Summable (fun n : ℕ => (d : ℝ) * (2 / (n : ℝ) ^ 2)) := by
    have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have := this.mul_left (2 * (d : ℝ))
    refine this.congr fun n => ?_
    ring
  refine continuousOn_tsum (u := fun n : ℕ => (d : ℝ) * (2 / (n : ℝ) ^ 2)) (fun n => ?_) hu
    (fun n s hs => ?_)
  · rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp only [pSum_zero, zero_mul]; exact continuousOn_const
    · have hne : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      apply Continuous.continuousOn
      exact continuous_const.mul
        ((continuous_const.rpow continuous_neg (fun _ => Or.inl hne)).sub
          (continuous_const.rpow continuous_neg (fun _ => Or.inl hne1)))
  · rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [pSum_zero]
    · obtain ⟨h0, h1⟩ := rpow_diff_le n h hs.1 hs.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact mul_le_mul (abs_pSum_chr_le d hd2 n) h1 h0 (by positivity)


theorem sum_Ioc_eq_sum_range {M : Type*} [AddCommMonoid M] (h : ℕ → M) (h0 : h 0 = 0) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, h n = ∑ n ∈ range (N + 1), h n := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N), h0, zero_add,
    ← Finset.Ico_add_one_add_one_eq_Ioc]
  rfl

theorem partial_abel (s : ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, chr d n * (n : ℝ) ^ (-s)
      = pSum (chr d) N * ((N : ℝ) + 1) ^ (-s)
        + ∑ n ∈ Ioc 0 N, pSum (chr d) n * ((n : ℝ) ^ (-s) - ((n : ℝ) + 1) ^ (-s)) := by
  have := abel_shift (chr d) (fun n : ℕ => (n : ℝ) ^ (-s)) 0 N (Nat.zero_le N)
  simp only [pSum_zero, sub_zero] at this
  push_cast at this
  exact this


theorem Gs_summand_summable (hd2 : d ≠ 2) {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 2) :
    Summable (fun n : ℕ => pSum (chr d) n * ((n : ℝ) ^ (-s) - ((n : ℝ) + 1) ^ (-s))) := by
  have hu : Summable (fun n : ℕ => (d : ℝ) * (2 / (n : ℝ) ^ 2)) := by
    have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have := this.mul_left (2 * (d : ℝ))
    refine this.congr fun n => ?_
    ring
  refine Summable.of_norm_bounded hu (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [pSum_zero]
  · obtain ⟨h0, h1⟩ := rpow_diff_le n h hs.1 hs.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul (abs_pSum_chr_le d hd2 n) h1 h0 (by positivity)

theorem tendsto_partial (hd2 : d ≠ 2) {s : ℝ} (hs : s ∈ Set.Icc (1 : ℝ) 2) :
    Tendsto (fun N : ℕ => ∑ n ∈ Ioc 0 N, chr d n * (n : ℝ) ^ (-s)) atTop (nhds (Gs d s)) := by
  have hsum := Gs_summand_summable d hd2 hs
  have h1 : Tendsto (fun N : ℕ => ∑ n ∈ Ioc 0 N,
      pSum (chr d) n * ((n : ℝ) ^ (-s) - ((n : ℝ) + 1) ^ (-s))) atTop (nhds (Gs d s)) := by
    have := (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun N => ?_
    simp only [Function.comp]
    rw [sum_Ioc_eq_sum_range _ (by simp [pSum_zero]) N]
  have h2 : Tendsto (fun N : ℕ => pSum (chr d) N * ((N : ℝ) + 1) ^ (-s)) atTop (nhds 0) := by
    have hb : Tendsto (fun N : ℕ => (d : ℝ) * (1 / ((N : ℝ) + 1))) atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (d : ℝ)
      simpa using this
    refine squeeze_zero_norm (fun N => ?_) hb
    have hp : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (-s) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    apply mul_le_mul (abs_pSum_chr_le d hd2 N) _ hp (by positivity)
    rw [Real.rpow_neg (by positivity), ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc ((N : ℝ) + 1) = ((N : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hs.1
  have := h2.add h1
  rw [zero_add] at this
  refine this.congr fun N => ?_
  rw [partial_abel]


/-- Le caractère complexe `χ_K` (mod d). -/
noncomputable def chic : DirichletCharacter ℂ d := (chiK d).ringHomComp (algebraMap ℤ ℂ)

theorem chic_apply (n : ℕ) : chic d n = ((chr d n : ℝ) : ℂ) := by
  unfold chic chr
  simp

theorem chic_ne_one (hd2 : d ≠ 2) : chic d ≠ 1 := by
  have hring : ringChar (ZMod d) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hd2
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (F := ZMod d) hring
  intro h
  have h1 := congrArg (fun χ : DirichletCharacter ℂ d => χ (a : ZMod d)) h
  simp only [chic, MulChar.ringHomComp_apply] at h1
  have e : (chiK d) (a : ZMod d) = -1 := by unfold chiK; convert ha
  rw [e, MulChar.one_apply_coe] at h1
  norm_num at h1

theorem LFunction_chic_eq_Gs (hd2 : d ≠ 2) {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) :
    DirichletCharacter.LFunction (chic d) (s : ℂ) = (Gs d s : ℂ) := by
  haveI : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  have hre : 1 < (s : ℂ).re := by simpa using hs1
  rw [DirichletCharacter.LFunction_eq_LSeries _ hre]
  have hsum := DirichletCharacter.LSeriesSummable_of_one_lt_re (chic d) hre
  have h1 := (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have h2 := (Complex.continuous_ofReal.tendsto _).comp (tendsto_partial d hd2 ⟨hs1.le, hs2⟩)
  have h3 : (fun N : ℕ => ∑ i ∈ range (N + 1), LSeries.term (fun n => (chic d) n) (s : ℂ) i)
      = (Complex.ofReal ∘ fun N : ℕ => ∑ n ∈ Ioc 0 N, chr d n * (n : ℝ) ^ (-s)) := by
    funext N
    simp only [Function.comp]
    rw [← sum_Ioc_eq_sum_range (fun i => LSeries.term (fun n => (chic d) n) (s : ℂ) i) (by simp) N]
    push_cast
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [LSeries.term_of_ne_zero hn0, chic_apply, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [Complex.ofReal_natCast, Complex.ofReal_neg, Complex.cpow_neg, div_eq_mul_inv]
  rw [Function.comp_def, h3] at h1
  exact tendsto_nhds_unique h1 h2

theorem gsum_eq_partial (N : ℕ) : gsum d N = ∑ n ∈ Ioc 0 N, chr d n * (n : ℝ) ^ (-(1 : ℝ)) := by
  unfold gsum
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Real.rpow_neg_one, one_div]

theorem L_eq_LFunction_one (hd2 : d ≠ 2) {L : ℝ} (hL : Tendsto (gsum d) atTop (nhds L)) :
    DirichletCharacter.LFunction (chic d) 1 = (L : ℂ) := by
  haveI : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  have hG1 : Gs d 1 = L := by
    have h := tendsto_partial d hd2 (s := 1) ⟨le_refl _, by norm_num⟩
    have h' : Tendsto (gsum d) atTop (nhds (Gs d 1)) := by
      refine h.congr fun N => ?_
      rw [gsum_eq_partial]
    exact tendsto_nhds_unique h' hL
  have hcont := (DirichletCharacter.differentiable_LFunction (chic_ne_one d hd2)).continuous
  -- limite le long de s → 1+
  have hA : Tendsto (fun s : ℝ => DirichletCharacter.LFunction (chic d) (s : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (DirichletCharacter.LFunction (chic d) 1)) := by
    have := (hcont.tendsto ((1 : ℝ) : ℂ)).comp ((Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ))))
    rw [Complex.ofReal_one] at this
    exact this
  have hB : Tendsto (fun s : ℝ => (Gs d s : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (L : ℂ)) := by
    have hc : ContinuousWithinAt (Gs d) (Set.Icc 1 2) 1 :=
      (Gs_continuousOn d hd2) 1 ⟨le_refl _, by norm_num⟩
    have hmem : Set.Icc (1 : ℝ) 2 ∈ nhdsWithin (1 : ℝ) (Set.Ioi 1) := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Iio 2, isOpen_Iio, by norm_num, fun x hx => ⟨hx.2.le, hx.1.le⟩⟩
    have h1 : Tendsto (Gs d) (nhdsWithin 1 (Set.Ioi 1)) (nhds (Gs d 1)) :=
      (hc.mono_of_mem_nhdsWithin hmem).tendsto
    rw [← hG1]
    exact (Complex.continuous_ofReal.tendsto _).comp h1
  have hEq : (fun s : ℝ => DirichletCharacter.LFunction (chic d) (s : ℂ)) =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      (fun s : ℝ => (Gs d s : ℂ)) := by
    have : Set.Ioo (1 : ℝ) 2 ∈ nhdsWithin (1 : ℝ) (Set.Ioi 1) := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Iio 2, isOpen_Iio, by norm_num, fun x hx => ⟨hx.2, hx.1⟩⟩
    filter_upwards [this] with s hs
    exact LFunction_chic_eq_Gs d hd2 hs.1 hs.2.le
  exact tendsto_nhds_unique hA (hB.congr' hEq.symm)


theorem twisted_mertens_bounded (hd2 : d ≠ 2) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → |∑ a ∈ Ioc 0 N, chr d a * Lam a / a| ≤ C := by
  obtain ⟨L, hLt, hLb⟩ := exists_gsum_limit d hd2
  haveI : NeZero d := ⟨(Fact.out : d.Prime).ne_zero⟩
  have hL0 : L ≠ 0 := by
    intro h0
    have := L_eq_LFunction_one d hd2 hLt
    rw [h0] at this
    exact DirichletCharacter.LFunction_apply_one_ne_zero (chic_ne_one d hd2) (by simpa using this)
  have hLpos : 0 < |L| := abs_pos.mpr hL0
  refine ⟨((2 + 2 * d) + 2 * d * (Real.log 4 + 4)) / |L|, fun N hN => ?_⟩
  have := twisted_aux d hd2 hLb N hN
  rw [abs_mul] at this
  rw [le_div_iff₀ hLpos, mul_comm]
  exact this

end Char

theorem mertens_bound_nat : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    |∑ d ∈ Ioc 0 N, Lam d / d - Real.log N| ≤ C := by
  refine ⟨4 + Real.log 4 + 1, by positivity, fun N hN => ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  set S := ∑ d ∈ Ioc 0 N, Lam d / d with hS
  have hid := sum_log_eq_sum_vonMangoldt_floor N
  have hup : ∑ d ∈ Ioc 0 N, Lam d * ((N / d : ℕ) : ℝ) ≤ N * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
    have := Nat.cast_div_le (α := ℝ) (m := N) (n := d)
    calc Lam d * ((N / d : ℕ) : ℝ) ≤ Lam d * ((N : ℝ) / d) :=
          mul_le_mul_of_nonneg_left this vonMangoldt_nonneg
      _ = N * (Lam d / d) := by ring
  have hlow : N * S - Chebyshev.psi (N : ℝ) ≤ ∑ d ∈ Ioc 0 N, Lam d * ((N / d : ℕ) : ℝ) := by
    rw [hS, Finset.mul_sum, psi_nat_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
    have h1 : (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
      have := Nat.sub_one_lt_floor ((N : ℝ) / d)
      rw [Nat.floor_div_eq_div (K := ℝ)] at this
      exact this.le
    have := mul_le_mul_of_nonneg_left h1 (vonMangoldt_nonneg (n := d))
    calc (N : ℝ) * (Lam d / d) - Lam d = Lam d * ((N : ℝ) / d - 1) := by ring
      _ ≤ _ := this
  have hlogup : ∑ n ∈ Ioc 0 N, Real.log n ≤ N * Real.log N := by
    have := Real.sum_log_le' (x := (N : ℝ)) hN'
    simpa using this
  have hloglow : N * Real.log N - 2 * N ≤ ∑ n ∈ Ioc 0 N, Real.log n := by
    have := Real.le_sum_log' (x := (N : ℝ)) hN'
    simpa using this
  have hpsi : Chebyshev.psi (N : ℝ) ≤ (Real.log 4 + 4) * N :=
    Chebyshev.psi_le_const_mul_self hNpos.le
  have hpsi0 : 0 ≤ Chebyshev.psi (N : ℝ) := Chebyshev.psi_nonneg _
  rw [abs_le]
  constructor
  · -- S ≥ log N - 2
    have : N * (Real.log N - 2) ≤ N * S := by nlinarith
    have := le_of_mul_le_mul_left this hNpos
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num), Real.log_pos (show (1 : ℝ) < 4 by norm_num)]
  · have : N * S ≤ N * (Real.log N + (Real.log 4 + 4)) := by nlinarith
    have := le_of_mul_le_mul_left this hNpos
    nlinarith [Real.log_pos (show (1 : ℝ) < 4 by norm_num)]



/-! ## Réduction de `primeError d 1 x` à des sommes sur les premiers puissances -/

section PE
variable (d : ℕ) [Fact d.Prime]

theorem lambdaClass_one (k : ℕ) : lambdaClass d 1 k = Lam k * (1 - chr d k) := by
  have h : (k : ZMod 1) = 1 := Subsingleton.elim _ _
  unfold lambdaClass chr
  rw [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_mem (by simpa using h)]

theorem Icc_one_eq_Ioc (n : ℕ) : Icc 1 n = Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem lambdaSum_one_zero (x : ℝ) :
    lambdaSum d 1 0 x = ∑ k ∈ Ioc 0 ⌊x⌋₊, Lam k / k - ∑ k ∈ Ioc 0 ⌊x⌋₊, chr d k * Lam k / k := by
  unfold lambdaSum
  simp only [pow_zero, div_one, mul_one]
  rw [Icc_one_eq_Ioc, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lambdaClass_one]; ring

theorem lambdaSum_one_one (x : ℝ) :
    lambdaSum d 1 1 x = (∑ k ∈ Ioc 0 ⌊x⌋₊, Lam k * (1 - chr d k)) / x := by
  unfold lambdaSum
  simp only [pow_one]
  rw [Icc_one_eq_Ioc]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : (k : ℝ) ≠ 0 := by
    have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast this.ne'
  rw [lambdaClass_one]; field_simp

theorem lambdaSum_one_one_bounds {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ lambdaSum d 1 1 x ∧ lambdaSum d 1 1 x ≤ 2 * (Real.log 4 + 4) := by
  have hx0 : 0 < x := by linarith
  rw [lambdaSum_one_one]
  have hchr : ∀ k : ℕ, 0 ≤ 1 - chr d k ∧ 1 - chr d k ≤ 2 := fun k => by
    have := abs_le.mp (abs_chr_le d k); constructor <;> linarith [this.1, this.2]
  have hpsi : Chebyshev.psi x = ∑ k ∈ Ioc 0 ⌊x⌋₊, Lam k := by
    rw [Chebyshev.psi_eq_psi_coe_floor, psi_nat_eq]
  constructor
  · apply div_nonneg _ hx0.le
    exact Finset.sum_nonneg fun k _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hchr k).1
  · rw [div_le_iff₀ hx0]
    calc ∑ k ∈ Ioc 0 ⌊x⌋₊, Lam k * (1 - chr d k) ≤ ∑ k ∈ Ioc 0 ⌊x⌋₊, 2 * Lam k :=
          Finset.sum_le_sum fun k _ => by
            have := (hchr k).2
            have h0 := ArithmeticFunction.vonMangoldt_nonneg (n := k)
            nlinarith
      _ = 2 * Chebyshev.psi x := by rw [hpsi, Finset.mul_sum]
      _ ≤ 2 * ((Real.log 4 + 4) * x) := by
          have := Chebyshev.psi_le_const_mul_self hx0.le; linarith
      _ = _ := by ring

theorem mertens_real : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    |∑ k ∈ Ioc 0 ⌊x⌋₊, Lam k / k - Real.log x| ≤ C := by
  obtain ⟨C, hC, h⟩ := mertens_bound_nat
  refine ⟨C + Real.log 2, by positivity [Real.log_pos (show (1 : ℝ) < 2 by norm_num)], fun x hx => ?_⟩
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hN' : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN
  have h1 := h ⌊x⌋₊ hN
  have h2 : Real.log ⌊x⌋₊ ≤ Real.log x :=
    Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
  have h3 : Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
    rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    have := Nat.lt_floor_add_one x
    linarith
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]


/-- **BS3-1.** (notre port PNT) `ψ(x)/x → 1`. -/
theorem psi_div_tendsto : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (nhds 1) := by
  have := (Asymptotics.isEquivalent_iff_tendsto_one
    (u := Chebyshev.psi) (v := fun x : ℝ => x) (l := atTop)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using hx.ne')).mp WeakPNT''
  exact this

/-- **BS3-2.** Partie sans caractère : `∑_{ν ≤ x} Λ(ν)(1/ν − 1/x) − log x` est bornée sur `x ≥ 1`. -/
theorem chiFree_part_bounded : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    |∑ k ∈ Icc 1 ⌊x⌋₊, Lam k * (1 / (k : ℝ) - 1 / x) - Real.log x| ≤ C := by
  obtain ⟨C1, hC1, h1⟩ := mertens_real
  refine ⟨C1 + (Real.log 4 + 4), by positivity [Real.log_pos (show (1 : ℝ) < 4 by norm_num)], fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have e : ∑ k ∈ Icc 1 ⌊x⌋₊, Lam k * (1 / (k : ℝ) - 1 / x)
      = ∑ k ∈ Ioc 0 ⌊x⌋₊, Lam k / k - Chebyshev.psi x / x := by
    rw [Icc_one_eq_Ioc, Chebyshev.psi_eq_psi_coe_floor, psi_nat_eq, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hp0 : 0 ≤ Chebyshev.psi x / x := div_nonneg (Chebyshev.psi_nonneg x) hx0.le
  have hp1 : Chebyshev.psi x / x ≤ Real.log 4 + 4 := by
    rw [div_le_iff₀ hx0]; have := Chebyshev.psi_le_const_mul_self hx0.le; linarith
  have := h1 x hx
  rw [abs_le] at this ⊢
  rw [e]; constructor <;> linarith [this.1, this.2]

/-- **BS3-3.** Borne bilatérale de `primeError d 1 x` sur `x ≥ 1` (d premier impair), sans théorème externe :
Mertens (élémentaire) pour la partie sans caractère, et pour la partie tordue l'identité de l'hyperbole avec
`L(1, χ_K) ≠ 0` (Mathlib). -/
theorem primeError_one_bounded (hd2 : d ≠ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → |primeError d 1 x| ≤ C := by
  obtain ⟨C1, hC1, h1⟩ := mertens_real
  obtain ⟨C2, h2⟩ := twisted_mertens_bounded d hd2
  refine ⟨C1 + |C2| + 2 * (Real.log 4 + 4) + |(logDerivMean d 1 1).re| + 1,
    by positivity [abs_nonneg C2, abs_nonneg (logDerivMean d 1 1).re,
      Real.log_pos (show (1 : ℝ) < 4 by norm_num)], fun x hx => ?_⟩
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hA := h1 x hx
  have hB' := (abs_le.mp ((h2 ⌊x⌋₊ hN).trans (le_abs_self C2)))
  have hR := lambdaSum_one_one_bounds d hx
  have hE : primeError d 1 x = (∑ k ∈ Ioc 0 ⌊x⌋₊, Lam k / k - Real.log x)
      - ∑ k ∈ Ioc 0 ⌊x⌋₊, chr d k * Lam k / k - lambdaSum d 1 1 x - (logDerivMean d 1 1).re := by
    unfold primeError
    rw [lambdaSum_one_zero]
    simp only [Nat.totient_one, Nat.cast_one, div_one]
    ring
  rw [hE]
  rw [abs_le] at hA ⊢
  have hcc := neg_abs_le (logDerivMean d 1 1).re
  have hcc2 := le_abs_self (logDerivMean d 1 1).re
  constructor <;> linarith [hA.1, hA.2, hB'.1, hB'.2, hR.1, hR.2, abs_nonneg C2,
    abs_nonneg (logDerivMean d 1 1).re, neg_abs_le C2, le_abs_self C2]

end PE

/-- Le premier de raccord est ≥ 1 (c'est un premier). -/
theorem one_le_fnPrimeAtRank (n : ℕ) : (1 : ℝ) ≤ ((RHV3Lean.fnPrimeAtRank n : ℕ) : ℝ) := by
  have hp : (RHV3Lean.fnPrimeAtRank n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  exact_mod_cast hp.one_lt.le

/-- **BS3-4.** (jonction OFF) Pour tout porteur OFF `K`, `|primeError d 1 p_{K.n+1}| ≤ C`, C indépendant de `K`. -/
theorem primeError_one_bounded_at_offCarrier_junction (d : ℕ) [Fact d.Prime] (hd2 : d ≠ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : RHV6Fresh.OffCarrier,
      |primeError d 1 ((RHV3Lean.fnPrimeAtRank (K.n + 1) : ℕ) : ℝ)| ≤ C := by
  obtain ⟨C, hC, h⟩ := primeError_one_bounded d hd2
  exact ⟨C, hC, fun K => h _ (one_le_fnPrimeAtRank _)⟩


theorem inClass_ne_two (q : ℕ) [NeZero q] (d : Nat.Primes) (hd : InClass q d) : (d : ℕ) ≠ 2 := by
  have h : ((d : ℕ) : ZMod (18480 * q)) = 9240 * q - 1 := hd
  intro h2
  rw [h2] at h
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h3 : ((9240 * q - 3 : ℕ) : ZMod (18480 * q)) = 0 := by
    rw [Nat.cast_sub (by omega)]
    push_cast at h ⊢
    linear_combination -h
  rw [ZMod.natCast_eq_zero_iff] at h3
  have := Nat.le_of_dvd (by omega) h3
  omega

/-- **BS3-5.** Même énoncé pour les paramètres de la classe `InClass`, à `M = 1` (terme `primeError P.d 1` de Z2). -/
theorem primeError_one_bounded_at_class_junction (q : ℕ) [NeZero q] (d : Nat.Primes) (hd : InClass q d) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : RHV6Fresh.OffCarrier,
      |primeError (classParameters q d hd).d 1 ((RHV3Lean.fnPrimeAtRank (K.n + 1) : ℕ) : ℝ)| ≤ C :=
  primeError_one_bounded_at_offCarrier_junction (classParameters q d hd).d (inClass_ne_two q d hd)


section Conditional
variable (d : ℕ) [Fact d.Prime]

theorem primeError_one_eq (x : ℝ) : primeError d 1 x =
    (∑ k ∈ Icc 1 ⌊x⌋₊, Lam k / k - Real.log x)
      - ∑ k ∈ Icc 1 ⌊x⌋₊, chr d k * Lam k / k - lambdaSum d 1 1 x - (logDerivMean d 1 1).re := by
  unfold primeError
  rw [lambdaSum_one_zero, Icc_one_eq_Ioc]
  simp only [Nat.totient_one, Nat.cast_one, div_one]
  ring

/-- **BS3-6 (réduction exacte du manque).** La limite de `primeError d 1 x` s'obtient dès que l'on dispose des trois
entrées analytiques suivantes, qui sont précisément ce que nos moyens n'atteignent pas :
(a) `∑_{ν ≤ x} Λ(ν)/ν − log x → a` (convergence de `∫ (ψ(t) − t)/t² dt`, `a = −γ`) ;
(b) `∑_{ν ≤ N} χ_K(ν)Λ(ν)/ν → b` (`b = −L'/L(1, χ_K)`) ;
(c) `lambdaSum d 1 1 x → 1` (PNT pour le poids positif `Λ(1 − χ_K)`).
Alors `primeError d 1 x → a − b − 1 − Re logDerivMean d 1 1`. -/
theorem primeError_one_tendsto_of_inputs {a b : ℝ}
    (ha : Tendsto (fun x : ℝ => ∑ k ∈ Icc 1 ⌊x⌋₊, Lam k / k - Real.log x) atTop (nhds a))
    (hb : Tendsto (fun N : ℕ => ∑ k ∈ Icc 1 N, chr d k * Lam k / k) atTop (nhds b))
    (hc : Tendsto (fun x : ℝ => lambdaSum d 1 1 x) atTop (nhds 1)) :
    Tendsto (fun x : ℝ => primeError d 1 x) atTop (nhds (a - b - 1 - (logDerivMean d 1 1).re)) := by
  have hb' : Tendsto (fun x : ℝ => ∑ k ∈ Icc 1 ⌊x⌋₊, chr d k * Lam k / k) atTop (nhds b) :=
    hb.comp tendsto_nat_floor_atTop
  have := ((ha.sub hb').sub hc).sub_const ((logDerivMean d 1 1).re)
  refine this.congr fun x => ?_
  rw [primeError_one_eq]

end Conditional

end RHClosure

assert_avoids RHClosure.twisted_mertens_bounded : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.psi_div_tendsto : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.chiFree_part_bounded : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.primeError_one_bounded : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.primeError_one_bounded_at_offCarrier_junction : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.primeError_one_bounded_at_class_junction : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis
assert_avoids RHClosure.primeError_one_tendsto_of_inputs : star_inequality exists_data eventually_primeError_le_rpow New.grh riemannHypothesis

#print axioms RHClosure.twisted_mertens_bounded
#print axioms RHClosure.psi_div_tendsto
#print axioms RHClosure.chiFree_part_bounded
#print axioms RHClosure.primeError_one_bounded
#print axioms RHClosure.primeError_one_bounded_at_offCarrier_junction
#print axioms RHClosure.primeError_one_bounded_at_class_junction
#print axioms RHClosure.primeError_one_tendsto_of_inputs

audit_external RHClosure.twisted_mertens_bounded
audit_external RHClosure.psi_div_tendsto
audit_external RHClosure.chiFree_part_bounded
audit_external RHClosure.primeError_one_bounded
audit_external RHClosure.primeError_one_bounded_at_offCarrier_junction
audit_external RHClosure.primeError_one_bounded_at_class_junction
audit_external RHClosure.primeError_one_tendsto_of_inputs
