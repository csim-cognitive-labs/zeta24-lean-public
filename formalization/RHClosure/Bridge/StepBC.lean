import Bridge.StepBA
import Bridge.StepBB
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Analysis.Fourier.ZMod

/-!
# E505 (BC) : sommation de Poisson et équation fonctionnelle de la série thêta gaussienne, par nos preuves

Les définitions `gaussianMonomial`, `gaussianTheta`, `thetaTailIntegral`, `gaussianMellin` sont de Levent Alpöge avec
Claude (paquet externe GRH, Apache 2.0) ; seules les 29 premières lignes de `MellinTheta.lean` (les définitions) ont été
lues. Les énoncés `own_*` ci-dessous sont ceux des lemmes de même nom (sans le préfixe) ; ces lemmes ne sont pas
appelés, et aucun corps de preuve du dossier `Lib/Analytic` n'a été lu.

Route. (1) `own_two_mul_gaussianTheta` : parité de la somme sur `ℤ`, `tsum_int_eq_zero_add_two_mul_tsum_pnat` de Mathlib.
(2) `own_poisson_summation_gaussianMonomial` : noyaux de Hurwitz de Mathlib (`evenKernel`/`cosKernel`, `oddKernel`/`sinKernel`)
avec leurs équations fonctionnelles, changement de variable `x = t²`. (3) `own_gaussianTheta_poisson_summation` : on découpe
la somme sur `ℤ` selon la classe modulo `q` (`Function.Injective.hasSum_iff`), Poisson avec décalage `a/q` et temps `q t`,
transformée de Fourier discrète inverse de Mathlib (`ZMod.invDFT_apply`), puis deux fois la parité. (4) équation
fonctionnelle : `𝓕 χ k = χ⁻¹(-k) τ(χ)` pour χ primitif, `|τ| = √q` (`own_norm_gaussSum_of_isPrimitive`), conjugaison.
-/

open Complex Filter MeasureTheory Real Set ZMod

namespace RHClosure

variable {j : Fin 2} {q : ℕ} {t : ℝ} {s : ℂ}

/-! ## Parité du monôme gaussien et somme sur `ℤ` -/

lemma bc_gm_neg (x : ℝ) : gaussianMonomial j (-x) = (-1) ^ j.1 * gaussianMonomial j x := by
  simp only [gaussianMonomial, neg_sq]
  rw [neg_pow x]
  ring

theorem own_two_mul_gaussianTheta (t : ℝ) {Φ : ZMod q → ℂ} {S : ℂ}
    (h : ∀ x, Φ (-x) = (-1) ^ j.1 * Φ x) (h0 : Φ 0 = 0)
    (H : HasSum (fun n : ℤ ↦ Φ n * gaussianMonomial j (n * t)) S) :
    2 * gaussianTheta j (Φ ·) t = S := by
  have hsq : ((-1 : ℂ) ^ j.1) * ((-1 : ℂ) ^ j.1) = 1 := by
    rw [← mul_pow]; norm_num
  obtain ⟨F, hF⟩ : ∃ F : ℤ → ℂ, ∀ n : ℤ,
      F n = Φ (n : ZMod q) * ((gaussianMonomial j ((n : ℝ) * t) : ℝ) : ℂ) :=
    ⟨fun n => Φ (n : ZMod q) * ((gaussianMonomial j ((n : ℝ) * t) : ℝ) : ℂ), fun n => rfl⟩
  have H' : HasSum F S := by
    have hfun : F = fun n : ℤ => Φ (n : ZMod q) * ((gaussianMonomial j ((n : ℝ) * t) : ℝ) : ℂ) :=
      funext hF
    rw [hfun]
    exact H
  have hEven : Function.Even F := by
    intro n
    rw [hF, hF]
    have e1 : Φ (((-n : ℤ)) : ZMod q) = (-1) ^ j.1 * Φ (n : ZMod q) := by
      rw [Int.cast_neg]
      exact h _
    have e2 : gaussianMonomial j (((-n : ℤ) : ℝ) * t) =
        (-1) ^ j.1 * gaussianMonomial j ((n : ℝ) * t) := by
      rw [Int.cast_neg, neg_mul, bc_gm_neg]
    rw [e1, e2]
    push_cast
    linear_combination (Φ (n : ZMod q) * ((gaussianMonomial j ((n : ℝ) * t) : ℝ) : ℂ)) * hsq
  have hsum : ∑' n : ℤ, F n = F 0 + (∑' n : ℕ+, F n + ∑' n : ℕ+, F n) := by
    have := tsum_int_eq_zero_add_two_mul_tsum_pnat hEven H'.summable
    first
    | (rw [two_nsmul] at this; exact this)
    | (rw [two_mul] at this; exact this)
  rw [H'.tsum_eq] at hsum
  have hF0 : F 0 = 0 := by
    rw [hF]
    simp [h0]
  have hθ : gaussianTheta j (Φ ·) t = ∑' n : ℕ+, F n := by
    unfold gaussianTheta
    refine tsum_congr fun n => ?_
    rw [hF]
    simp
  rw [hθ]
  rw [hF0] at hsum
  linear_combination (-1 : ℂ) * hsum

/-! ## Sommation de Poisson pour le monôme gaussien -/

theorem own_poisson_summation_gaussianMonomial (a : ℝ) (ht : 0 < t) : ∃ S : ℂ,
    HasSum (fun n : ℤ ↦ ((gaussianMonomial j ((n + a) * t) : ℝ) : ℂ)) S ∧
    HasSum (fun n : ℤ ↦ cexp (2 * π * I * a * n) * ((gaussianMonomial j (n * t⁻¹) : ℝ) : ℂ))
      (I ^ j.1 * t * S) := by
  have ht0 : t ≠ 0 := ht.ne'
  have hx : 0 < t ^ 2 := by positivity
  have hy : 0 < 1 / t ^ 2 := by positivity
  have hsq : (t ^ 2) ^ (1 / 2 : ℝ) = t := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq ht.le]
  have hsq3 : (t ^ 2) ^ (3 / 2 : ℝ) = t ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hx, Real.rpow_one, hsq]
    ring
  have hj : j.1 = 0 ∨ j.1 = 1 := by
    have := j.2
    omega
  rcases hj with h0 | h1
  · -- j = 0 : noyau pair
    have hE := HurwitzZeta.hasSum_int_evenKernel a hx
    have hC := HurwitzZeta.hasSum_int_cosKernel a hy
    have hfe := HurwitzZeta.evenKernel_functional_equation ((a : ℝ) : UnitAddCircle) (t ^ 2)
    rw [hsq] at hfe
    have hcos : HurwitzZeta.cosKernel ((a : ℝ) : UnitAddCircle) (1 / t ^ 2) =
        t * HurwitzZeta.evenKernel ((a : ℝ) : UnitAddCircle) (t ^ 2) := by
      rw [hfe]
      first
      | (field_simp; done)
      | (field_simp; ring)
    have e0 : ∀ n : ℤ, gaussianMonomial j ((n + a) * t) = rexp (-π * (n + a) ^ 2 * t ^ 2) := by
      intro n
      simp only [gaussianMonomial, h0, pow_zero, one_mul]
      congr 1
      ring
    have e1 : ∀ n : ℤ, gaussianMonomial j (n * t⁻¹) = rexp (-π * (n : ℝ) ^ 2 * (1 / t ^ 2)) := by
      intro n
      simp only [gaussianMonomial, h0, pow_zero, one_mul]
      congr 1
      ring
    refine ⟨((HurwitzZeta.evenKernel ((a : ℝ) : UnitAddCircle) (t ^ 2) : ℝ) : ℂ), ?_, ?_⟩
    · simp only [e0]
      exact Complex.hasSum_ofReal.2 hE
    · simp only [e1]
      have hcosC : ((HurwitzZeta.cosKernel ((a : ℝ) : UnitAddCircle) (1 / t ^ 2) : ℝ) : ℂ) =
          (t : ℂ) * ((HurwitzZeta.evenKernel ((a : ℝ) : UnitAddCircle) (t ^ 2) : ℝ) : ℂ) := by
        rw [hcos]
        exact Complex.ofReal_mul _ _
      rw [h0, pow_zero, one_mul, ← hcosC]
      exact hC
  · -- j = 1 : noyau impair
    have hE := HurwitzZeta.hasSum_int_oddKernel a hx
    have hS := HurwitzZeta.hasSum_int_sinKernel a hy
    have hfe := HurwitzZeta.oddKernel_functional_equation ((a : ℝ) : UnitAddCircle) (t ^ 2)
    rw [hsq3] at hfe
    have hK : HurwitzZeta.sinKernel ((a : ℝ) : UnitAddCircle) (1 / t ^ 2) =
        t ^ 3 * HurwitzZeta.oddKernel ((a : ℝ) : UnitAddCircle) (t ^ 2) := by
      rw [hfe]
      first
      | (field_simp; done)
      | (field_simp; ring)
    have e0 : ∀ n : ℤ, gaussianMonomial j ((n + a) * t) =
        t * ((n + a) * rexp (-π * (n + a) ^ 2 * t ^ 2)) := by
      intro n
      simp only [gaussianMonomial, h1, pow_one]
      have hh : -π * ((n + a) * t) ^ 2 = -π * (n + a) ^ 2 * t ^ 2 := by ring
      rw [hh]
      ring
    refine ⟨((t * HurwitzZeta.oddKernel ((a : ℝ) : UnitAddCircle) (t ^ 2) : ℝ) : ℂ), ?_, ?_⟩
    · simp only [e0]
      exact Complex.hasSum_ofReal.2 (hE.mul_left t)
    · have hg : ∀ n : ℤ, ((gaussianMonomial j ((n : ℝ) * t⁻¹) : ℝ) : ℂ) =
          (n : ℂ) * (t : ℂ)⁻¹ * ((rexp (-π * (n : ℝ) ^ 2 * (1 / t ^ 2)) : ℝ) : ℂ) := by
        intro n
        have hr : rexp (-π * ((n : ℝ) * t⁻¹) ^ 2) = rexp (-π * (n : ℝ) ^ 2 * (1 / t ^ 2)) := by
          congr 1
          ring
        simp only [gaussianMonomial, h1, pow_one, hr]
        first
        | (push_cast; ring)
        | push_cast
        | simp
      have alg : ∀ (C R nn u : ℂ), C * (nn * u * R) = (I * u) * (-I * nn * C * R) := by
        intro C R nn u
        linear_combination (u * nn * C * R) * Complex.I_sq
      have key : HasSum (fun n : ℤ => cexp (2 * π * I * a * n) *
            ((gaussianMonomial j (n * t⁻¹) : ℝ) : ℂ))
          (I * (t : ℂ)⁻¹ * ((HurwitzZeta.sinKernel ((a : ℝ) : UnitAddCircle) (1 / t ^ 2) : ℝ) : ℂ)) := by
        have h5 := hS.mul_left (I * (t : ℂ)⁻¹)
        convert h5 using 1
        funext n
        rw [hg n]
        exact alg _ _ _ _
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
      have hinv : (t : ℂ)⁻¹ * (t : ℂ) = 1 := inv_mul_cancel₀ ht'
      have hval : I * (t : ℂ)⁻¹ *
          ((HurwitzZeta.sinKernel ((a : ℝ) : UnitAddCircle) (1 / t ^ 2) : ℝ) : ℂ) =
          I ^ j.1 * (t : ℂ) *
            ((t * HurwitzZeta.oddKernel ((a : ℝ) : UnitAddCircle) (t ^ 2) : ℝ) : ℂ) := by
        rw [hK, h1, pow_one]
        push_cast
        linear_combination (I * (t : ℂ) ^ 2 *
          ((HurwitzZeta.oddKernel ((a : ℝ) : UnitAddCircle) (t ^ 2) : ℝ) : ℂ)) * hinv
      rw [← hval]
      exact key

/-! ## Le caractère de Dirichlet : parité, borne de la transformée de Fourier discrète inverse -/

lemma bc_chi_zero [NeZero q] {χ : DirichletCharacter ℂ q} (h1 : χ ≠ 1) : χ 0 = 0 := by
  have hq1 : q ≠ 1 := by
    rintro rfl
    apply h1
    refine MulChar.ext' fun x => ?_
    haveI : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.2 rfl
    have hx : x = 1 := Subsingleton.elim x 1
    subst hx
    first
    | (rw [MulChar.map_one, MulChar.map_one])
    | (rw [MulChar.map_one])
    | simp
  haveI : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 hq1
  exact MulChar.map_zero χ

lemma bc_chi_parity {χ : DirichletCharacter ℂ q} (hp : χ (-1) = (-1) ^ j.1) (x : ZMod q) :
    χ (-x) = (-1 : ℂ) ^ j.1 * χ x := by
  have e : (-x : ZMod q) = (-1) * x := by ring
  rw [e, map_mul, hp]

lemma bc_dft_parity [NeZero q] {χ : DirichletCharacter ℂ q} (hp : χ (-1) = (-1) ^ j.1) (k : ZMod q) :
    ZMod.dft (E := ℂ) (⇑χ) (-k) = (-1 : ℂ) ^ j.1 * ZMod.dft (E := ℂ) (⇑χ) k := by
  have h2 : (fun x : ZMod q => χ (-x)) = fun x => (-1 : ℂ) ^ j.1 * χ x :=
    funext (bc_chi_parity hp)
  have h3 := congrFun (ZMod.dft_comp_neg (E := ℂ) (⇑χ)) k
  rw [h2, ZMod.dft_const_mul] at h3
  exact h3.symm

lemma bc_invdft_parity [NeZero q] {χ : DirichletCharacter ℂ q} (hp : χ (-1) = (-1) ^ j.1) (k : ZMod q) :
    (𝓕⁻ ⇑χ) (-k) = (-1 : ℂ) ^ j.1 * (𝓕⁻ ⇑χ) k := by
  rw [ZMod.invDFT_apply', ZMod.invDFT_apply', neg_neg]
  have h := bc_dft_parity (j := j) hp (-k)
  rw [neg_neg] at h
  rw [h]
  simp only [smul_eq_mul]
  ring

lemma bc_invdft_zero [NeZero q] {χ : DirichletCharacter ℂ q} (h1 : χ ≠ 1) : (𝓕⁻ ⇑χ) 0 = 0 := by
  rw [ZMod.invDFT_apply', neg_zero, ZMod.dft_apply_zero, MulChar.sum_eq_zero_of_ne_one h1]
  simp

lemma bc_norm_invDFT_le [NeZero q] (χ : DirichletCharacter ℂ q) (k : ZMod q) :
    ‖(𝓕⁻ ⇑χ) k‖ ≤ 1 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  rw [ZMod.invDFT_apply, norm_smul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∑ i : ZMod q, ZMod.stdAddChar (i * k) • (χ i)‖ ≤ q := by
    calc ‖∑ i : ZMod q, ZMod.stdAddChar (i * k) • (χ i)‖
        ≤ ∑ i : ZMod q, ‖ZMod.stdAddChar (i * k) • (χ i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ZMod q, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul, AddChar.norm_apply, one_mul]
          exact DirichletCharacter.norm_le_one χ i
      _ = q := by simp
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hq.le)).trans
    (le_of_eq (inv_mul_cancel₀ hq.ne'))

/-! ## Sommation de Poisson pour un caractère (sans hypothèse sur χ) -/

lemma bc_char_poisson [NeZero q] {χ : DirichletCharacter ℂ q} (ht : 0 < t) :
    ∃ T : ℂ,
      HasSum (fun n : ℤ => χ (n : ZMod q) * ((gaussianMonomial j ((n : ℝ) * t) : ℝ) : ℂ)) T ∧
      HasSum (fun n : ℤ => (𝓕⁻ ⇑χ) (n : ZMod q) *
          ((gaussianMonomial j ((n : ℝ) * ((q : ℝ) * t)⁻¹) : ℝ) : ℂ))
        (I ^ j.1 * (t : ℂ) * T) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hq0Z : (q : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hu : 0 < (q : ℝ) * t := mul_pos hqpos ht
  choose S hS1 hS2 using fun a : ZMod q =>
    own_poisson_summation_gaussianMonomial (j := j) ((a.val : ℝ) / q) hu
  obtain ⟨T, hTd⟩ : ∃ T : ℂ, T = ∑ a : ZMod q, χ a * S a := ⟨_, rfl⟩
  -- première somme : découpage selon la classe modulo q
  have hFa : ∀ a : ZMod q, HasSum (fun n : ℤ =>
      if (n : ZMod q) = a then χ (n : ZMod q) * ((gaussianMonomial j ((n : ℝ) * t) : ℝ) : ℂ) else 0)
      (χ a * S a) := by
    intro a
    have hg : Function.Injective (fun m : ℤ => (a.val : ℤ) + (q : ℤ) * m) := by
      intro m1 m2 hm
      exact mul_left_cancel₀ hq0Z (add_left_cancel hm)
    have hf : ∀ x : ℤ, x ∉ Set.range (fun m : ℤ => (a.val : ℤ) + (q : ℤ) * m) →
        (if (x : ZMod q) = a then χ (x : ZMod q) * ((gaussianMonomial j ((x : ℝ) * t) : ℝ) : ℂ)
          else 0) = 0 := by
      intro x hx
      by_cases hxa : (x : ZMod q) = a
      · exfalso
        apply hx
        have hd : (q : ℤ) ∣ x - (a.val : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hxa,
            ZMod.natCast_zmod_val, sub_self]
        obtain ⟨m, hm⟩ := hd
        exact ⟨m, by show (a.val : ℤ) + (q : ℤ) * m = x; linarith⟩
      · rw [if_neg hxa]
    refine (hg.hasSum_iff (f := fun n : ℤ =>
      if (n : ZMod q) = a then χ (n : ZMod q) * ((gaussianMonomial j ((n : ℝ) * t) : ℝ) : ℂ)
        else 0) hf).1 ?_
    have h5 := (hS1 a).mul_left (χ a)
    convert h5 using 1
    funext m
    have hc : (((a.val : ℤ) + (q : ℤ) * m : ℤ) : ZMod q) = a := by
      first
      | (simp; done)
      | (rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val])
    have hx : (((a.val : ℤ) + (q : ℤ) * m : ℤ) : ℝ) * t =
        ((m : ℝ) + (a.val : ℝ) / q) * ((q : ℝ) * t) := by
      push_cast
      first
      | (field_simp; done)
      | (field_simp; ring)
      | ring
    simp only [Function.comp_apply]
    rw [if_pos hc, hc, hx]
  have hsum1 : HasSum (fun n : ℤ => ∑ a : ZMod q,
      (if (n : ZMod q) = a then χ (n : ZMod q) * ((gaussianMonomial j ((n : ℝ) * t) : ℝ) : ℂ)
        else 0)) (∑ a : ZMod q, χ a * S a) := hasSum_sum (fun a _ => hFa a)
  have hT : HasSum (fun n : ℤ => χ (n : ZMod q) * ((gaussianMonomial j ((n : ℝ) * t) : ℝ) : ℂ)) T := by
    rw [hTd]
    convert hsum1 using 1
    funext n
    simp
  refine ⟨T, hT, ?_⟩
  -- seconde somme : côté Fourier
  have hc : ∀ (a : ZMod q) (n : ℤ),
      cexp (2 * π * I * (((a.val : ℝ) / q : ℝ) : ℂ) * n) = ZMod.stdAddChar (a * (n : ZMod q)) := by
    intro a n
    have h := ZMod.stdAddChar_coe (N := q) ((a.val : ℤ) * n)
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at h
    rw [h]
    congr 1
    push_cast
    ring
  have h2 : HasSum (fun n : ℤ => ∑ a : ZMod q, χ a *
        (cexp (2 * π * I * (((a.val : ℝ) / q : ℝ) : ℂ) * n) *
          ((gaussianMonomial j ((n : ℝ) * ((q : ℝ) * t)⁻¹) : ℝ) : ℂ)))
      (∑ a : ZMod q, χ a * (I ^ j.1 * (((q : ℝ) * t : ℝ) : ℂ) * S a)) :=
    hasSum_sum (fun a _ => (hS2 a).mul_left (χ a))
  have h3 := h2.mul_left ((q : ℂ)⁻¹)
  convert h3 using 1
  · funext n
    try beta_reduce
    have hΨ : (𝓕⁻ ⇑χ) (n : ZMod q) = (q : ℂ)⁻¹ * ∑ a : ZMod q, χ a *
        cexp (2 * π * I * (((a.val : ℝ) / q : ℝ) : ℂ) * n) := by
      rw [ZMod.invDFT_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hc, smul_eq_mul]
      exact mul_comm _ _
    rw [hΨ, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  · rw [hTd, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    linear_combination (-(I ^ j.1 * (t : ℂ) * χ a * S a)) * (inv_mul_cancel₀ hqC)

/-! ## Énoncés pré-enregistrés -/

theorem own_gaussianTheta_poisson_summation [NeZero q] {χ : DirichletCharacter ℂ q}
    (h1 : χ ≠ 1) (hp : χ (-1) = (-1) ^ j.1) (ht : 0 < t) :
    t * ‖gaussianTheta j (χ ·) t‖ = ‖gaussianTheta j (𝓕⁻ χ ·) (q * t)⁻¹‖ := by
  obtain ⟨T, hT, hT2⟩ := bc_char_poisson (j := j) (χ := χ) ht
  have e1 := own_two_mul_gaussianTheta (j := j) t (Φ := ⇑χ) (S := T)
    (bc_chi_parity hp) (bc_chi_zero h1) hT
  have e2 := own_two_mul_gaussianTheta (j := j) ((q : ℝ) * t)⁻¹ (Φ := 𝓕⁻ ⇑χ)
    (S := I ^ j.1 * (t : ℂ) * T) (bc_invdft_parity hp) (bc_invdft_zero h1) hT2
  have hnI : ‖(I ^ j.1 * (t : ℂ) * T)‖ = t * ‖T‖ := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
  have h2n : ‖(2 : ℂ)‖ = 2 := by
    first
    | simp
    | norm_num
  have n1 : 2 * ‖gaussianTheta j (χ ·) t‖ = ‖T‖ := by
    have := congrArg (fun z : ℂ => ‖z‖) e1
    rw [norm_mul, h2n] at this
    exact this
  have n2 : 2 * ‖gaussianTheta j (𝓕⁻ χ ·) (q * t)⁻¹‖ = t * ‖T‖ := by
    have := congrArg (fun z : ℂ => ‖z‖) e2
    rw [norm_mul, h2n, hnI] at this
    exact this
  rw [← n1] at n2
  linarith

lemma bc_theta_FT_norm [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (s : ℝ) :
    ‖gaussianTheta j (𝓕⁻ χ ·) s‖ = (q : ℝ)⁻¹ * √q * ‖gaussianTheta j (χ ·) s‖ := by
  have hΨ : ∀ n : ℕ, (𝓕⁻ ⇑χ) (n : ZMod q) =
      ((q : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar) * (starRingEnd ℂ) (χ (n : ZMod q)) := by
    intro n
    have hs : (starRingEnd ℂ) (χ (n : ZMod q)) = χ⁻¹ (n : ZMod q) := MulChar.star_apply' χ _
    rw [ZMod.invDFT_apply', smul_eq_mul, hχ.fourierTransform_eq_inv_mul_gaussSum, neg_neg, hs]
    ring
  have hθ : gaussianTheta j (𝓕⁻ χ ·) s =
      ((q : ℂ)⁻¹ * gaussSum χ ZMod.stdAddChar) * (starRingEnd ℂ) (gaussianTheta j (χ ·) s) := by
    unfold gaussianTheta
    rw [Complex.conj_tsum, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    try dsimp only
    rw [hΨ, map_mul (starRingEnd ℂ), Complex.conj_ofReal]
    ring
  have hcj : ∀ z : ℂ, ‖(starRingEnd ℂ) z‖ = ‖z‖ := fun z => by
    first
    | exact RCLike.norm_conj z
    | exact Complex.norm_conj z
    | simp
  rw [hθ, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, own_norm_gaussSum_of_isPrimitive hχ,
    hcj]

theorem own_norm_gaussianTheta_functional_equation [NeZero q] {χ : DirichletCharacter ℂ q}
    (h1 : χ ≠ 1) (hp : χ (-1) = (-1) ^ j.1) (hχ : χ.IsPrimitive) (ht : 0 < t) :
    √q * t * ‖gaussianTheta j (χ ·) t‖ = ‖gaussianTheta j (χ ·) (q * t)⁻¹‖ := by
  have hP := own_gaussianTheta_poisson_summation (j := j) (χ := χ) h1 hp ht
  rw [bc_theta_FT_norm hχ] at hP
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hs : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq.le
  have hqne : (q : ℝ) ≠ 0 := hq.ne'
  calc √(q : ℝ) * t * ‖gaussianTheta j (χ ·) t‖
      = √(q : ℝ) * (t * ‖gaussianTheta j (χ ·) t‖) := by ring
    _ = √(q : ℝ) * ((q : ℝ)⁻¹ * √(q : ℝ) * ‖gaussianTheta j (χ ·) ((q * t)⁻¹)‖) := by rw [hP]
    _ = (√(q : ℝ) * √(q : ℝ)) * (q : ℝ)⁻¹ * ‖gaussianTheta j (χ ·) ((q * t)⁻¹)‖ := by ring
    _ = ‖gaussianTheta j (χ ·) ((q * t)⁻¹)‖ := by rw [hs, mul_inv_cancel₀ hqne, one_mul]

end RHClosure

assert_avoids RHClosure.own_two_mul_gaussianTheta : two_mul_gaussianTheta poisson_summation_gaussianMonomial gaussianTheta_poisson_summation norm_gaussianTheta_functional_equation norm_gaussianTheta_char_le mellin_gaussianTheta_char thetaTailIntegral_zero_le_two_mul norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_poisson_summation_gaussianMonomial : two_mul_gaussianTheta poisson_summation_gaussianMonomial gaussianTheta_poisson_summation norm_gaussianTheta_functional_equation norm_gaussianTheta_char_le mellin_gaussianTheta_char thetaTailIntegral_zero_le_two_mul norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_gaussianTheta_poisson_summation : two_mul_gaussianTheta poisson_summation_gaussianMonomial gaussianTheta_poisson_summation norm_gaussianTheta_functional_equation norm_gaussianTheta_char_le mellin_gaussianTheta_char thetaTailIntegral_zero_le_two_mul norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_norm_gaussianTheta_functional_equation : two_mul_gaussianTheta poisson_summation_gaussianMonomial gaussianTheta_poisson_summation norm_gaussianTheta_functional_equation norm_gaussianTheta_char_le mellin_gaussianTheta_char thetaTailIntegral_zero_le_two_mul norm_gaussSum_of_isPrimitive polya_vinogradov norm_gaussianMonomial_le summable_and_norm_gaussianTheta_le mellin_differentiableOn_and_bounded gaussianMellin_eq gaussianMellin_differentiableOn_and_bdd exists_pos_le_norm_gaussianMellin mellin_gaussianTheta New.grh riemannHypothesis eventually_primeError_le_rpow

#print axioms RHClosure.own_two_mul_gaussianTheta
#print axioms RHClosure.own_poisson_summation_gaussianMonomial
#print axioms RHClosure.own_gaussianTheta_poisson_summation
#print axioms RHClosure.own_norm_gaussianTheta_functional_equation
