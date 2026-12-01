import Bridge.StepI

/-!
# E486, module H3 : plafond du reste brut aux entiers à l'exposant `1/2 + ε`, sous la ligne critique

Plafond du reste brut `ψ(N) − N` aux entiers à l'exposant `1/2 + ε`, sous l'hypothèse explicite que tous les
zéros non triviaux sont sur la ligne `Re = 1/2` (hypothèse de théorème, jamais prémisse globale). Aucun appel
à la preuve externe.
Preuve : la somme partielle des restes bruts vaut `Re(M·R(M)) + Re(B(M)) + M/2` où `B(M) = c0·M + c1 + M·T(M)`
(fond lisse, `T` = zéros triviaux, `‖M·T(M)‖ ≤ Kt`) ; la différence pondérée de H2 contrôle `S(M+h) − S(M)` ;
la fenêtre de longueur `h = ⌈√N⌉` donne `|r N| ≤ C·N^{1/2+ε}`.
-/

namespace RHClosure

open RHV3Lean

/-! ## Constantes et objet de fond -/

noncomputable def Jc0 : ℝ := ‖-logDeriv riemannZeta 0‖

noncomputable def Jkt : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2

noncomputable def Jbg (M : ℕ) : ℂ :=
  ((M : ℝ) : ℂ) * (smoothedZeroBackground (M : ℝ) - ((M : ℝ) : ℂ) / 2)

abbrev JHyp (K s : ℝ) : Prop :=
  ∀ x h : ℝ, 1 < x → 0 < h →
    ‖((x + h : ℝ) : ℂ) * RHV6Fresh.smoothedRemainder (x + h) -
        (x : ℂ) * RHV6Fresh.smoothedRemainder x‖
      ≤ K * h ^ (1 - s) * (x + h) ^ (1 / 2 + s)

theorem Jkt_nonneg : 0 ≤ Jkt := by
  unfold Jkt
  exact tsum_nonneg (fun n => by positivity)

theorem Jc0_nonneg : 0 ≤ Jc0 := norm_nonneg _

/-! ## (a) Somme partielle = partie réelle du terme lissé + fond -/

theorem Jpartial_sub_half (M : ℕ) :
    rawPartialSum M - (M : ℝ) / 2 =
      (((M : ℝ) : ℂ) * RHV6Fresh.smoothedRemainder (M : ℝ)).re + (Jbg M).re := by
  have hid := RHV6Fresh.natMul_smoothedVonMangoldtSum_eq M
  have hz : (((RHV6Fresh.rawCumulative M - (M : ℝ) ^ 2 / 2 : ℝ)) : ℂ) =
      ((M : ℝ) : ℂ) * (RHV6Fresh.smoothedRemainder (M : ℝ) +
        (smoothedZeroBackground (M : ℝ) - ((M : ℝ) : ℂ) / 2)) := by
    unfold RHV6Fresh.smoothedRemainder
    push_cast
    linear_combination (-1 : ℂ) * hid
  have hS : rawPartialSum M = (RHV6Fresh.rawCumulative M - (M : ℝ) ^ 2 / 2) + (M : ℝ) / 2 := by
    unfold rawPartialSum
    rw [RHV6Fresh.sum_psiRemainder]
    ring
  have hz2 : (((RHV6Fresh.rawCumulative M - (M : ℝ) ^ 2 / 2 : ℝ)) : ℂ) =
      ((M : ℝ) : ℂ) * RHV6Fresh.smoothedRemainder (M : ℝ) + Jbg M := by
    rw [hz]
    unfold Jbg
    ring
  have hre := congrArg Complex.re hz2
  rw [Complex.ofReal_re, Complex.add_re] at hre
  linarith

/-! ## Forme explicite du fond -/

theorem Jbg_eq (M : ℕ) (hM : 2 ≤ M) :
    Jbg M = (-logDeriv riemannZeta 0) * ((M : ℝ) : ℂ) + logDeriv riemannZeta (-1) +
      ((M : ℝ) : ℂ) * ∑' n : ℕ, trivialZeroResidueTerm (M : ℝ) n := by
  have hM0 : ((M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hinv : ((M : ℝ) : ℂ) * (logDeriv riemannZeta (-1) * ((M : ℝ) : ℂ)⁻¹) =
      logDeriv riemannZeta (-1) := by
    rw [mul_comm (logDeriv riemannZeta (-1)), ← mul_assoc, mul_inv_cancel₀ hM0, one_mul]
  unfold Jbg smoothedZeroBackground
  linear_combination hinv

/-! ## (b) Décroissance du terme des zéros triviaux -/

theorem Jtriv_norm_le (M : ℕ) (hM : 2 ≤ M) :
    ‖((M : ℝ) : ℂ) * ∑' n : ℕ, trivialZeroResidueTerm (M : ℝ) n‖ ≤ Jkt := by
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hMpos : (0 : ℝ) < M := by linarith
  have h : ‖∑' n : ℕ, trivialZeroResidueTerm (M : ℝ) n‖ ≤ Jkt / M := by
    unfold Jkt
    exact trivialZeroSum_norm_le_inv hM1
  have e : ‖((M : ℝ) : ℂ) * ∑' n : ℕ, trivialZeroResidueTerm (M : ℝ) n‖ =
      (M : ℝ) * ‖∑' n : ℕ, trivialZeroResidueTerm (M : ℝ) n‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
  rw [e]
  calc (M : ℝ) * ‖∑' n : ℕ, trivialZeroResidueTerm (M : ℝ) n‖ ≤ (M : ℝ) * (Jkt / M) :=
        mul_le_mul_of_nonneg_left h hMpos.le
    _ = Jkt := by field_simp

/-! ## (c) Variation du fond -/

theorem Jnorm_three {A B C : ℂ} : ‖A + B - C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ := by
  have h1 := norm_sub_le (A + B) C
  have h2 := norm_add_le A B
  linarith

theorem Jbg_re_diff_le (M h : ℕ) (hM : 2 ≤ M) :
    |(Jbg (M + h)).re - (Jbg M).re| ≤ Jc0 * h + 2 * Jkt := by
  have hM' : 2 ≤ M + h := by omega
  have hcast : (((M + h : ℕ) : ℝ) : ℂ) = ((M : ℝ) : ℂ) + ((h : ℝ) : ℂ) := by
    rw [Nat.cast_add, Complex.ofReal_add]
  have e : Jbg (M + h) - Jbg M = (-logDeriv riemannZeta 0) * ((h : ℝ) : ℂ) +
      ((((M + h : ℕ) : ℝ) : ℂ) * ∑' n : ℕ, trivialZeroResidueTerm ((M + h : ℕ) : ℝ) n) -
      (((M : ℝ) : ℂ) * ∑' n : ℕ, trivialZeroResidueTerm (M : ℝ) n) := by
    rw [Jbg_eq (M + h) hM', Jbg_eq M hM]
    linear_combination (-logDeriv riemannZeta 0) * hcast
  have n1 : ‖(-logDeriv riemannZeta 0) * ((h : ℝ) : ℂ)‖ = ‖-logDeriv riemannZeta 0‖ * (h : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have n2 := Jtriv_norm_le (M + h) hM'
  have n3 := Jtriv_norm_le M hM
  have hn : ‖Jbg (M + h) - Jbg M‖ ≤ ‖-logDeriv riemannZeta 0‖ * (h : ℝ) + Jkt + Jkt := by
    rw [e]
    have := Jnorm_three (A := (-logDeriv riemannZeta 0) * ((h : ℝ) : ℂ))
      (B := (((M + h : ℕ) : ℝ) : ℂ) * ∑' n : ℕ, trivialZeroResidueTerm ((M + h : ℕ) : ℝ) n)
      (C := ((M : ℝ) : ℂ) * ∑' n : ℕ, trivialZeroResidueTerm (M : ℝ) n)
    linarith
  have hre := Complex.abs_re_le_norm (Jbg (M + h) - Jbg M)
  rw [Complex.sub_re] at hre
  have hJ : Jc0 = ‖-logDeriv riemannZeta 0‖ := rfl
  rw [hJ]
  linarith

/-! ## (d) Variation de la somme partielle -/

theorem Jraw_diff_le {K s : ℝ} (hK : JHyp K s) (M h : ℕ) (hM : 2 ≤ M) (hh : 1 ≤ h) :
    |rawPartialSum (M + h) - rawPartialSum M| ≤
      K * (h : ℝ) ^ (1 - s) * ((M : ℝ) + h) ^ (1 / 2 + s) + Jc0 * h + 2 * Jkt + (h : ℝ) / 2 := by
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hc : (((M + h : ℕ)) : ℝ) = (M : ℝ) + (h : ℝ) := Nat.cast_add M h
  have a1 := Jpartial_sub_half (M + h)
  have a0 := Jpartial_sub_half M
  rw [hc] at a1
  have k := hK (M : ℝ) (h : ℝ) hM1 hh0
  have kre := Complex.abs_re_le_norm
    ((((M : ℝ) + h : ℝ) : ℂ) * RHV6Fresh.smoothedRemainder ((M : ℝ) + h) -
      ((M : ℝ) : ℂ) * RHV6Fresh.smoothedRemainder (M : ℝ))
  rw [Complex.sub_re] at kre
  have kk := kre.trans k
  have bd := Jbg_re_diff_le M h hM
  obtain ⟨l1, l2⟩ := abs_le.mp kk
  obtain ⟨b1, b2⟩ := abs_le.mp bd
  rw [abs_le]
  constructor <;> linarith

/-! ## (e) Bornes supérieure et inférieure du reste brut par une fenêtre -/

theorem Jupper {K s : ℝ} (hK : JHyp K s) {N h : ℕ} (hN : 2 ≤ N) (hh : 1 ≤ h) :
    (h : ℝ) * RHV6Fresh.psiRemainder N ≤
      K * (h : ℝ) ^ (1 - s) * ((N : ℝ) + h) ^ (1 / 2 + s) + Jc0 * h + 2 * Jkt + (h : ℝ) / 2 +
        (h : ℝ) * h / 2 := by
  have d := Jraw_diff_le hK N h hN hh
  have u := sum_up N h
  have d2 := (abs_le.mp d).2
  linarith

theorem Jlower {K s : ℝ} (hK : JHyp K s) {N h : ℕ} (hN : 2 ≤ N + 1 - h) (hh : 1 ≤ h)
    (hhN : h ≤ N + 1) :
    -(K * (h : ℝ) ^ (1 - s) * ((N : ℝ) + 1) ^ (1 / 2 + s) + Jc0 * h + 2 * Jkt + (h : ℝ) / 2) -
        (h : ℝ) * h / 2 ≤ (h : ℝ) * RHV6Fresh.psiRemainder N := by
  have hM : N + 1 - h + h = N + 1 := by omega
  have d := Jraw_diff_le hK (N + 1 - h) h hN hh
  rw [hM] at d
  have hc : ((N + 1 - h : ℕ) : ℝ) + (h : ℝ) = (N : ℝ) + 1 := by exact_mod_cast hM
  rw [hc] at d
  have dn := sum_down N h hhN
  have d1 := (abs_le.mp d).1
  linarith

/-! ## (g) Lemme réel d'interpolation -/

theorem Jcore_rpow {t hR u s : ℝ} (ht : 1 ≤ t) (h1 : t ≤ hR) (h2 : hR ≤ 2 * t) (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hu : 0 < u) (hu2 : u ≤ 2 * t ^ 2) :
    hR ^ (1 - s) * u ^ (1 / 2 + s) ≤ 4 * hR * t ^ (1 + s) := by
  have ht0 : 0 < t := by linarith
  have hR0 : 0 < hR := by linarith
  have A : t ^ s ≤ hR ^ s := Real.rpow_le_rpow ht0.le h1 hs0.le
  have B : hR ^ (1 - s) * hR ^ s = hR := by
    rw [← Real.rpow_add hR0, sub_add_cancel, Real.rpow_one]
  have C : u ^ (1 / 2 + s) ≤ (2 * t ^ 2) ^ (1 / 2 + s) :=
    Real.rpow_le_rpow hu.le hu2 (by linarith)
  have D : (2 * t ^ 2) ^ (1 / 2 + s) = (2 : ℝ) ^ (1 / 2 + s) * (t ^ 2) ^ (1 / 2 + s) :=
    Real.mul_rpow (by norm_num) (by positivity)
  have E : (t ^ 2) ^ (1 / 2 + s) = t ^ (1 + 2 * s) := by
    rw [← Real.rpow_two, ← Real.rpow_mul ht0.le]
    congr 1
    ring
  have F0 : (2 : ℝ) ^ (1 / 2 + s) ≤ (2 : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have F1 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [Real.rpow_two]; norm_num
  have F : (2 : ℝ) ^ (1 / 2 + s) ≤ 4 := by rw [F1] at F0; exact F0
  have G : t ^ (1 + 2 * s) = t ^ (1 + s) * t ^ s := by
    rw [← Real.rpow_add ht0]
    congr 1
    ring
  have hq0 : 0 ≤ t ^ (1 + s) := Real.rpow_nonneg ht0.le _
  have hts0 : 0 ≤ t ^ s := Real.rpow_nonneg ht0.le _
  have hhs0 : 0 ≤ hR ^ (1 - s) := Real.rpow_nonneg hR0.le _
  have I1 : u ^ (1 / 2 + s) ≤ 4 * (t ^ (1 + s) * t ^ s) := by
    calc u ^ (1 / 2 + s) ≤ (2 * t ^ 2) ^ (1 / 2 + s) := C
      _ = (2 : ℝ) ^ (1 / 2 + s) * t ^ (1 + 2 * s) := by rw [D, E]
      _ = (2 : ℝ) ^ (1 / 2 + s) * (t ^ (1 + s) * t ^ s) := by rw [G]
      _ ≤ 4 * (t ^ (1 + s) * t ^ s) := mul_le_mul_of_nonneg_right F (mul_nonneg hq0 hts0)
  have I2 : hR ^ (1 - s) * u ^ (1 / 2 + s) ≤ hR ^ (1 - s) * (4 * (t ^ (1 + s) * t ^ s)) :=
    mul_le_mul_of_nonneg_left I1 hhs0
  have I3 : hR ^ (1 - s) * t ^ s ≤ hR := by
    calc hR ^ (1 - s) * t ^ s ≤ hR ^ (1 - s) * hR ^ s := mul_le_mul_of_nonneg_left A hhs0
      _ = hR := B
  calc hR ^ (1 - s) * u ^ (1 / 2 + s) ≤ hR ^ (1 - s) * (4 * (t ^ (1 + s) * t ^ s)) := I2
    _ = 4 * t ^ (1 + s) * (hR ^ (1 - s) * t ^ s) := by ring
    _ ≤ 4 * t ^ (1 + s) * hR := mul_le_mul_of_nonneg_left I3 (mul_nonneg (by norm_num) hq0)
    _ = 4 * hR * t ^ (1 + s) := by ring

/-! ## (f)(g) Le plafond pour `N ≥ 4` -/

theorem Jraw_ge_four {K ε : ℝ} (hK0 : 0 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hK : JHyp K (2 * ε)) {N : ℕ} (hN : 4 ≤ N) :
    |RHV6Fresh.psiRemainder N| ≤ (4 * K + Jc0 + 2 * Jkt + 2) * (N : ℝ) ^ (1 / 2 + ε) := by
  have hkt := Jkt_nonneg
  have hc0 := Jc0_nonneg
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = Real.sqrt (N : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht_def]; exact Real.sqrt_nonneg _
  have ht2 : t ^ 2 = (N : ℝ) := by rw [ht_def]; exact Real.sq_sqrt hNpos.le
  have ht_ge2 : 2 ≤ t := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_nonneg ht0 (by linarith : (0 : ℝ) ≤ 2 - t)]
  have ht1 : 1 ≤ t := by linarith
  have hceil0 : t ≤ ((⌈t⌉₊ : ℕ) : ℝ) := Nat.le_ceil t
  have hceil2 : ((⌈t⌉₊ : ℕ) : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = ⌈t⌉₊ := ⟨_, rfl⟩
  rw [← hh] at hceil0 hceil2
  have hR1 : (1 : ℝ) ≤ (h : ℝ) := by linarith
  have hR0 : (0 : ℝ) < (h : ℝ) := by linarith
  have hh1 : 1 ≤ h := by exact_mod_cast hR1
  have htN : 2 * t ≤ (N : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left ht_ge2 ht0]
  have hRN : (h : ℝ) + 1 ≤ N := by linarith
  have hhN : h + 1 ≤ N := by exact_mod_cast hRN
  have hR2t : (h : ℝ) ≤ 2 * t := by linarith
  have hs0 : 0 < 2 * ε := by linarith
  have hs1 : 2 * ε ≤ 1 := by linarith
  have hq1 : 1 ≤ t ^ (1 + 2 * ε) := Real.one_le_rpow ht1 (by linarith)
  have htq : t ≤ t ^ (1 + 2 * ε) := by
    calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ (1 + 2 * ε) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hq : (N : ℝ) ^ (1 / 2 + ε) = t ^ (1 + 2 * ε) := by
    have e1 : (N : ℝ) = t ^ (2 : ℝ) := by
      rw [Real.rpow_two]; exact ht2.symm
    rw [e1, ← Real.rpow_mul ht0]
    congr 1
    ring
  rw [hq]
  have hu1 : (N : ℝ) + (h : ℝ) ≤ 2 * t ^ 2 := by linarith
  have hu2 : (N : ℝ) + 1 ≤ 2 * t ^ 2 := by linarith
  have c1 := Jcore_rpow ht1 hceil0 hR2t hs0 hs1 (by linarith : (0 : ℝ) < (N : ℝ) + h) hu1
  have c2 := Jcore_rpow ht1 hceil0 hR2t hs0 hs1 (by linarith : (0 : ℝ) < (N : ℝ) + 1) hu2
  have up := Jupper hK (N := N) (h := h) (by omega) hh1
  have lo := Jlower hK (N := N) (h := h) (by omega) hh1 (by omega)
  have m1 : K * ((h : ℝ) ^ (1 - 2 * ε) * ((N : ℝ) + h) ^ (1 / 2 + 2 * ε)) ≤
      K * (4 * (h : ℝ) * t ^ (1 + 2 * ε)) := mul_le_mul_of_nonneg_left c1 hK0
  have m2 : K * ((h : ℝ) ^ (1 - 2 * ε) * ((N : ℝ) + 1) ^ (1 / 2 + 2 * ε)) ≤
      K * (4 * (h : ℝ) * t ^ (1 + 2 * ε)) := mul_le_mul_of_nonneg_left c2 hK0
  have f3 : (h : ℝ) ≤ (h : ℝ) * t ^ (1 + 2 * ε) := le_mul_of_one_le_right hR0.le hq1
  have f1 : Jc0 * (h : ℝ) ≤ Jc0 * ((h : ℝ) * t ^ (1 + 2 * ε)) :=
    mul_le_mul_of_nonneg_left f3 hc0
  have f2' : (1 : ℝ) ≤ (h : ℝ) * t ^ (1 + 2 * ε) := one_le_mul_of_one_le_of_one_le hR1 hq1
  have f2 : 2 * Jkt ≤ 2 * Jkt * ((h : ℝ) * t ^ (1 + 2 * ε)) :=
    le_mul_of_one_le_right (by linarith) f2'
  have f4 : (h : ℝ) * h ≤ (h : ℝ) * (2 * t ^ (1 + 2 * ε)) :=
    mul_le_mul_of_nonneg_left (by linarith) hR0.le
  rw [abs_le]
  constructor
  · have key : (h : ℝ) * (-((4 * K + Jc0 + 2 * Jkt + 2) * t ^ (1 + 2 * ε))) ≤
        (h : ℝ) * RHV6Fresh.psiRemainder N := by
      nlinarith [lo, m2, f1, f2, f3, f4]
    exact le_of_mul_le_mul_left key hR0
  · have key : (h : ℝ) * RHV6Fresh.psiRemainder N ≤
        (h : ℝ) * ((4 * K + Jc0 + 2 * Jkt + 2) * t ^ (1 + 2 * ε)) := by
      nlinarith [up, m1, f1, f2, f3, f4]
    exact le_of_mul_le_mul_left key hR0

/-! ## (h) Théorème J1 -/

/-- **J1.** Sous la ligne critique, plafond du reste brut aux entiers à l'exposant `1/2 + ε`. -/
theorem raw_ceiling_of_line (hline : ∀ ρ : RHV6Fresh.ExplicitIndex, (ρ : ℂ).re = 1 / 2)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      |RHV6Fresh.psiRemainder N| ≤ C * (N : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨K, hK0, hK⟩ := weighted_smoothedRemainder_diff_le hline (s := 2 * ε)
    (by linarith) (by linarith)
  have hkt := Jkt_nonneg
  have hc0 := Jc0_nonneg
  have hC0 : 0 ≤ 4 * K + Jc0 + 2 * Jkt + 2 := by linarith
  have a1 := abs_nonneg (RHV6Fresh.psiRemainder 1)
  have a2 := abs_nonneg (RHV6Fresh.psiRemainder 2)
  have a3 := abs_nonneg (RHV6Fresh.psiRemainder 3)
  refine ⟨(4 * K + Jc0 + 2 * Jkt + 2) + |RHV6Fresh.psiRemainder 1| + |RHV6Fresh.psiRemainder 2| +
    |RHV6Fresh.psiRemainder 3|, by linarith, ?_⟩
  intro N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq1 : 1 ≤ (N : ℝ) ^ (1 / 2 + ε) := Real.one_le_rpow hN1 (by linarith)
  rcases lt_or_ge N 4 with hlt | hge
  · have hs : |RHV6Fresh.psiRemainder N| ≤
        |RHV6Fresh.psiRemainder 1| + |RHV6Fresh.psiRemainder 2| + |RHV6Fresh.psiRemainder 3| := by
      have hcases : N = 1 ∨ N = 2 ∨ N = 3 := by omega
      rcases hcases with rfl | rfl | rfl <;> linarith
    calc |RHV6Fresh.psiRemainder N| ≤
          (4 * K + Jc0 + 2 * Jkt + 2) + |RHV6Fresh.psiRemainder 1| +
            |RHV6Fresh.psiRemainder 2| + |RHV6Fresh.psiRemainder 3| := by linarith
      _ ≤ ((4 * K + Jc0 + 2 * Jkt + 2) + |RHV6Fresh.psiRemainder 1| +
            |RHV6Fresh.psiRemainder 2| + |RHV6Fresh.psiRemainder 3|) * (N : ℝ) ^ (1 / 2 + ε) :=
          le_mul_of_one_le_right (by linarith) hq1
  · have h4 := Jraw_ge_four hK0 hε hε' hK hge
    calc |RHV6Fresh.psiRemainder N| ≤ (4 * K + Jc0 + 2 * Jkt + 2) * (N : ℝ) ^ (1 / 2 + ε) := h4
      _ ≤ ((4 * K + Jc0 + 2 * Jkt + 2) + |RHV6Fresh.psiRemainder 1| +
            |RHV6Fresh.psiRemainder 2| + |RHV6Fresh.psiRemainder 3|) * (N : ℝ) ^ (1 / 2 + ε) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end RHClosure

assert_avoids RHClosure.raw_ceiling_of_line : New.grh riemannHypothesis
#print axioms RHClosure.raw_ceiling_of_line
