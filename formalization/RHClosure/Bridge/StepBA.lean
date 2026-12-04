import Bridge.StepAM

/-!
# E505 (BA) : somme de Gauss primitive et Pólya--Vinogradov, par nos preuves

Les énoncés `own_norm_gaussSum_of_isPrimitive` (BA1) et `own_polya_vinogradov` (BA2) sont ceux des lemmes
`norm_gaussSum_of_isPrimitive` et `polya_vinogradov` du paquet externe GRH (Levent Alpöge avec Claude,
Apache 2.0) ; ces deux lemmes ne sont pas appelés, et le corps de leurs preuves n'a pas été lu.

Route. BA1 : transformée de Fourier discrète de Mathlib (`dft_dft` en `-1`) et formule
`𝓕 χ k = χ⁻¹(-k) τ(χ)` pour χ primitif : `q = τ · conj τ`.
BA2 : (i) cas primitif ψ modulo m ≥ 2 : inversion de Fourier `ψ(n) = m⁻¹ Σ_j 𝓕ψ(j) e(jn)`, `𝓕ψ(0) = 0`,
`|𝓕ψ(j)| ≤ √m`, somme géométrique `≤ 1/sin(πa/m)`, minoration de sin, somme harmonique `≤ 1 + log m` ;
(ii) cas général : χ de conducteur m, q = m r, `χ(n) = ψ(n)·1[(n,q)=1]`, inversion de Möbius
`Σ_{n ≤ X} χ(n) = Σ_{e | q} μ(e) ψ(e) Σ_{k ≤ X/e} ψ(k)`, seuls les e | r contribuent, et `d(r) ≤ 2 √r`.
-/

open Complex Finset DirichletCharacter Real ZMod

namespace RHClosure

/-- BA1. -/
theorem own_norm_gaussSum_of_isPrimitive {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ = √q := by
  have hF : ∀ k : ZMod q, ZMod.dft (E := ℂ) (⇑χ) k = χ⁻¹ (-k) * gaussSum χ ZMod.stdAddChar :=
    fun k => hχ.fourierTransform_eq_inv_mul_gaussSum k
  have h2 := congrFun (ZMod.dft_dft (E := ℂ) (⇑χ)) (-1)
  rw [ZMod.dft_apply] at h2
  simp only [smul_eq_mul, mul_neg, mul_one, neg_neg, MulChar.map_one, hF] at h2
  have h4 : ∑ j : ZMod q, ZMod.stdAddChar j * (χ⁻¹ (-j) * gaussSum χ ZMod.stdAddChar)
      = gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar⁻¹ := by
    calc ∑ j : ZMod q, ZMod.stdAddChar j * (χ⁻¹ (-j) * gaussSum χ ZMod.stdAddChar)
        = gaussSum χ ZMod.stdAddChar * ∑ j : ZMod q, χ⁻¹ (-j) * ZMod.stdAddChar j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = gaussSum χ ZMod.stdAddChar * ∑ x : ZMod q, χ⁻¹ x * ZMod.stdAddChar⁻¹ x := by
          congr 1
          refine Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ (fun j => ?_)
          simp [Equiv.neg_apply]
      _ = _ := rfl
  have h5 : (q : ℂ) = gaussSum χ ZMod.stdAddChar * star (gaussSum χ ZMod.stdAddChar) := by
    rw [star_gaussSum_eq]
    exact h2.symm.trans h4
  have h6 : (q : ℂ) = ((‖gaussSum χ ZMod.stdAddChar‖ ^ 2 : ℝ) : ℂ) := by
    rw [h5, show star (gaussSum χ ZMod.stdAddChar)
      = (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar) from rfl, Complex.mul_conj'] <;> norm_cast
  have h7 : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by exact_mod_cast h6.symm
  rw [← h7, Real.sqrt_sq (norm_nonneg _)]

/-- Möbius : somme sur les diviseurs. -/
lemma ba_moeb (g : ℕ) :
    ∑ e ∈ g.divisors, (ArithmeticFunction.moebius e : ℤ) = if g = 1 then 1 else 0 := by
  have h : (ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) g
      = (1 : ArithmeticFunction ℤ) g := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

/-- Bloc arithmétique. -/
lemma ba_block (e X : ℕ) (he : 0 < e) (f : ℕ → ℂ) :
    ∑ v ∈ Finset.Ioc 0 X, (if e ∣ v then f v else 0) = ∑ k ∈ Finset.Ioc 0 (X / e), f (e * k) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun v => v / e) (fun k => e * k) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hv ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    exact ⟨Nat.div_pos (Nat.le_of_dvd h1 h3) he, Nat.div_le_div_right h2⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hk ⊢
    obtain ⟨h1, h2⟩ := hk
    refine ⟨⟨Nat.mul_pos he h1, ?_⟩, dvd_mul_right e k⟩
    have := (Nat.le_div_iff_mul_le he).1 h2
    rw [mul_comm]
    exact this
  · intro v hv
    simp only [Finset.mem_filter] at hv
    exact Nat.mul_div_cancel' hv.2
  · intro k _
    exact Nat.mul_div_cancel_left k he
  · intro v hv
    simp only [Finset.mem_filter] at hv
    rw [Nat.mul_div_cancel' hv.2]

/-- Nombre de diviseurs. -/
lemma ba_card_divisors (r : ℕ) (hr : 0 < r) :
    ((r.divisors.card : ℕ) : ℝ) ≤ 2 * Real.sqrt r := by
  classical
  have hA : (r.divisors.filter (fun d => d * d ≤ r)).card ≤ Nat.sqrt r := by
    calc (r.divisors.filter (fun d => d * d ≤ r)).card ≤ (Finset.Icc 1 (Nat.sqrt r)).card := by
          apply Finset.card_le_card
          intro d hd
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hd ⊢
          exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 hr, Nat.le_sqrt.2 hd.2⟩
      _ = Nat.sqrt r := by simp
  have hB : (r.divisors.filter (fun d => ¬ d * d ≤ r)).card
      ≤ (r.divisors.filter (fun d => d * d ≤ r)).card := by
    apply Finset.card_le_card_of_injOn (fun d => r / d)
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdr, _⟩, hdd⟩ := hd
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdr hr
      obtain ⟨c, hc⟩ := hdr
      have hcd : r / d = c := by rw [hc]; exact Nat.mul_div_cancel_left c hd0
      rw [hcd]
      have hlt : c < d := by
        by_contra hcon
        push_neg at hcon
        nlinarith [Nat.mul_le_mul_left d hcon]
      refine ⟨⟨⟨d, by rw [hc]; ring⟩, hr.ne'⟩, ?_⟩
      nlinarith [Nat.mul_le_mul_left c hlt.le]
    · intro d1 hd1 d2 hd2 h
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd1 hd2
      have h' : r / d1 = r / d2 := h
      calc d1 = r / (r / d1) := (Nat.div_div_self hd1.1.1 hr.ne').symm
        _ = r / (r / d2) := by rw [h']
        _ = d2 := Nat.div_div_self hd2.1.1 hr.ne'
  have hsplit : (r.divisors.filter (fun d => d * d ≤ r)).card
      + (r.divisors.filter (fun d => ¬ d * d ≤ r)).card = r.divisors.card := by
    first
    | exact Finset.card_filter_add_card_filter_not _
    | exact Finset.filter_card_add_filter_neg_card_eq_card _
  have hnat : r.divisors.card ≤ 2 * Nat.sqrt r := by omega
  have h1 : ((r.divisors.card : ℕ) : ℝ) ≤ 2 * (Nat.sqrt r : ℝ) := by exact_mod_cast hnat
  have h2 : (Nat.sqrt r : ℝ) ≤ Real.sqrt r := Real.nat_sqrt_le_real_sqrt
  linarith

/-- Borne d'une somme à support contrôlé. -/
lemma ba_sum_bound {ι : Type*} (s u : Finset ι) (t : ι → ℂ) (B : ℝ) (hB : ∀ i, ‖t i‖ ≤ B)
    (hsupp : ∀ i ∈ s, t i ≠ 0 → i ∈ u) : ‖∑ i ∈ s, t i‖ ≤ u.card * B := by
  classical
  calc ‖∑ i ∈ s, t i‖ ≤ ∑ i ∈ s, ‖t i‖ := norm_sum_le _ _
    _ = ∑ i ∈ s.filter (fun i => ‖t i‖ ≠ 0), ‖t i‖ := by
        first
        | exact (Finset.sum_filter_ne_zero s).symm
        | rw [Finset.sum_filter_ne_zero]
    _ ≤ ∑ i ∈ u, ‖t i‖ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact hsupp i hi.1 (norm_ne_zero_iff.1 hi.2)
        · intro i _ _
          exact norm_nonneg _
    _ ≤ ∑ i ∈ u, B := Finset.sum_le_sum fun i _ => hB i
    _ = u.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Somme géométrique. -/
lemma ba_geom (z : ℂ) (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (Y : ℕ) :
    ‖∑ v ∈ Finset.Ioc 0 Y, z ^ v‖ ≤ 2 / ‖z - 1‖ := by
  have hk : ∀ Y : ℕ, (z - 1) * ∑ v ∈ Finset.Ioc 0 Y, z ^ v = z ^ (Y + 1) - z := by
    intro Y
    induction Y with
    | zero => simp only [Finset.Ioc_self, Finset.sum_empty, mul_zero, zero_add, pow_one, sub_self]
    | succ n ih =>
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), mul_add, ih]
      ring
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1)
  rw [le_div_iff₀ hpos, mul_comm, ← norm_mul, hk]
  calc ‖z ^ (Y + 1) - z‖ ≤ ‖z ^ (Y + 1)‖ + ‖z‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz]; norm_num

/-- Minoration du sinus. -/
lemma ba_inv_sin (a m : ℕ) (h0 : 0 < a) (h1 : a < m) :
    (Real.sin (Real.pi * a / m))⁻¹ ≤ (m : ℝ) / 2 * ((a : ℝ)⁻¹ + ((m : ℝ) - a)⁻¹) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast h0.trans h1
  have ha : (0 : ℝ) < a := by exact_mod_cast h0
  have ham : (a : ℝ) < m := by exact_mod_cast h1
  have hma : (0 : ℝ) < (m : ℝ) - a := by linarith
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hmne : (m : ℝ) ≠ 0 := hm.ne'
  have key : ∀ c : ℝ, 0 < c → c ≤ (m : ℝ) / 2 → 2 * c / m ≤ Real.sin (Real.pi * c / m) := by
    intro c hc hcm
    have h := Real.mul_le_sin (x := Real.pi * c / m) (div_pos (mul_pos Real.pi_pos hc) hm).le (by
      rw [div_le_iff₀ hm]
      nlinarith [mul_nonneg (sub_nonneg.2 hcm) Real.pi_pos.le])
    have e : 2 / Real.pi * (Real.pi * c / m) = 2 * c / m := by
      first
      | (field_simp; done)
      | (field_simp; ring)
    linarith
  have hnn1 : (0 : ℝ) ≤ (a : ℝ)⁻¹ := inv_nonneg.2 ha.le
  have hnn2 : (0 : ℝ) ≤ ((m : ℝ) - a)⁻¹ := inv_nonneg.2 hma.le
  by_cases hc : 2 * (a : ℝ) ≤ m
  · have hs := key a ha (by linarith)
    have hpos : 0 < 2 * (a : ℝ) / m := div_pos (mul_pos two_pos ha) hm
    have h3 : (Real.sin (Real.pi * a / m))⁻¹ ≤ (2 * (a : ℝ) / m)⁻¹ := by
      first
      | exact inv_anti₀ hpos hs
      | exact inv_le_inv_of_le hpos hs
    have e2 : (2 * (a : ℝ) / m)⁻¹ = (m : ℝ) / 2 * (a : ℝ)⁻¹ := by
      first
      | (field_simp; done)
      | (field_simp; ring)
    have h4 : (0 : ℝ) ≤ (m : ℝ) / 2 * ((m : ℝ) - a)⁻¹ := mul_nonneg (by positivity) hnn2
    rw [mul_add]
    linarith
  · push_neg at hc
    have hs := key ((m : ℝ) - a) hma (by linarith)
    have e3 : Real.pi * ((m : ℝ) - a) / m = Real.pi - Real.pi * a / m := by
      first
      | (field_simp; done)
      | (field_simp; ring)
    rw [e3, Real.sin_pi_sub] at hs
    have hpos : 0 < 2 * ((m : ℝ) - a) / m := div_pos (mul_pos two_pos hma) hm
    have h3 : (Real.sin (Real.pi * a / m))⁻¹ ≤ (2 * ((m : ℝ) - a) / m)⁻¹ := by
      first
      | exact inv_anti₀ hpos hs
      | exact inv_le_inv_of_le hpos hs
    have e2 : (2 * ((m : ℝ) - a) / m)⁻¹ = (m : ℝ) / 2 * ((m : ℝ) - a)⁻¹ := by
      first
      | (field_simp; done)
      | (field_simp; ring)
    have h4 : (0 : ℝ) ≤ (m : ℝ) / 2 * (a : ℝ)⁻¹ := mul_nonneg (by positivity) hnn1
    rw [mul_add]
    linarith

/-- Somme harmonique. -/
lemma ba_harm (n : ℕ) : ∑ d ∈ Finset.Icc 1 n, ((d : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  exact h

lemma ba_harm_sum (m : ℕ) (hm : 0 < m) :
    ∑ a ∈ Finset.range m, (((a : ℕ) : ℝ)⁻¹ + ((m : ℝ) - (a : ℝ))⁻¹) ≤ 2 * (1 + Real.log m) := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ a ∈ Finset.range m, ((a : ℕ) : ℝ)⁻¹ ≤ ∑ d ∈ Finset.Icc 1 m, ((d : ℕ) : ℝ)⁻¹ := by
    calc ∑ a ∈ Finset.range m, ((a : ℕ) : ℝ)⁻¹ = ∑ a ∈ Finset.Ico 1 m, ((a : ℕ) : ℝ)⁻¹ := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
          simp
      _ ≤ ∑ d ∈ Finset.Icc 1 m, ((d : ℕ) : ℝ)⁻¹ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha
            simp only [Finset.mem_Ico, Finset.mem_Icc] at ha ⊢
            omega
          · intro i _ _
            positivity
  have h2 : ∑ a ∈ Finset.range m, ((m : ℝ) - (a : ℝ))⁻¹ = ∑ d ∈ Finset.Icc 1 m, ((d : ℕ) : ℝ)⁻¹ := by
    refine Finset.sum_nbij' (fun a => m - a) (fun d => m - d) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_range, Finset.mem_Icc] at ha ⊢
      omega
    · intro d hd
      simp only [Finset.mem_range, Finset.mem_Icc] at hd ⊢
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      omega
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      omega
    · intro a ha
      simp only [Finset.mem_range] at ha
      show ((m : ℝ) - (a : ℝ))⁻¹ = (((m - a : ℕ) : ℝ))⁻¹
      rw [Nat.cast_sub ha.le]
  have h3 := ba_harm m
  linarith

lemma ba_sum_val {m : ℕ} [NeZero m] (h : ℕ → ℝ) :
    ∑ j : ZMod m, h j.val = ∑ a ∈ Finset.range m, h a := by
  refine Finset.sum_nbij' (fun j : ZMod m => j.val) (fun a : ℕ => (a : ZMod m)) ?_ ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_range.2 (ZMod.val_lt j)
  · intro a _
    exact Finset.mem_univ _
  · intro j _
    exact ZMod.natCast_zmod_val j
  · intro a ha
    exact ZMod.val_natCast_of_lt (Finset.mem_range.1 ha)
  · intro j _
    rfl

/-- Pólya--Vinogradov pour un caractère primitif de module `m ≥ 2`. -/
lemma ba_pv_prim {m : ℕ} [NeZero m] {ψ : DirichletCharacter ℂ m} (hψ : ψ.IsPrimitive)
    (hm : m ≠ 1) (Y : ℕ) :
    ‖∑ v ∈ Finset.Ioc 0 Y, ψ (v : ZMod m)‖ ≤ Real.sqrt m * (1 + Real.log m) := by
  have hm0' : 0 < m := NeZero.pos m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm0'
  have hmne : (m : ℝ) ≠ 0 := hm0.ne'
  have hψ1 : ψ ≠ 1 := by
    intro h
    have hc : ψ.conductor = m := hψ
    rw [h, DirichletCharacter.conductor_one] at hc
    exact hm hc.symm
  have hF : ∀ k : ZMod m, ‖ZMod.dft (E := ℂ) (⇑ψ) k‖ ≤ Real.sqrt m := by
    intro k
    rw [hψ.fourierTransform_eq_inv_mul_gaussSum k, norm_mul, own_norm_gaussSum_of_isPrimitive hψ]
    calc ‖(ψ⁻¹) (-k)‖ * Real.sqrt m ≤ 1 * Real.sqrt m :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (Real.sqrt_nonneg _)
      _ = Real.sqrt m := one_mul _
  have hinv : ∀ k : ZMod m, ψ k = (m : ℂ)⁻¹ *
      ∑ j : ZMod m, ZMod.stdAddChar (j * k) * ZMod.dft (E := ℂ) (⇑ψ) j := by
    intro k
    have h1 := congrFun (LinearEquiv.symm_apply_apply (ZMod.dft (N := m) (E := ℂ)) (⇑ψ)) k
    rw [ZMod.invDFT_apply] at h1
    simp only [smul_eq_mul] at h1
    exact h1.symm
  have hpow : ∀ (j : ZMod m) (v : ℕ), ZMod.stdAddChar (j * (v : ZMod m)) = ZMod.stdAddChar j ^ v := by
    intro j v
    have : j * (v : ZMod m) = v • j := by rw [nsmul_eq_mul, mul_comm]
    rw [this, AddChar.map_nsmul_eq_pow]
  have hS : ∑ v ∈ Finset.Ioc 0 Y, ψ (v : ZMod m) = (m : ℂ)⁻¹ *
      ∑ j : ZMod m, ZMod.dft (E := ℂ) (⇑ψ) j * ∑ v ∈ Finset.Ioc 0 Y, (ZMod.stdAddChar j) ^ v := by
    have e1 : ∑ v ∈ Finset.Ioc 0 Y, ψ (v : ZMod m) = ∑ v ∈ Finset.Ioc 0 Y, (m : ℂ)⁻¹ *
        ∑ j : ZMod m, ZMod.stdAddChar j ^ v * ZMod.dft (E := ℂ) (⇑ψ) j := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hinv (v : ZMod m)]
      simp only [hpow]
    rw [e1, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  have hvlt : ∀ j : ZMod m, (j.val : ℝ) < m := fun j => by exact_mod_cast ZMod.val_lt j
  have hnn : ∀ j : ZMod m, 0 ≤ Real.sqrt m *
      ((m : ℝ) / 2 * (((j.val : ℕ) : ℝ)⁻¹ + ((m : ℝ) - (j.val : ℝ))⁻¹)) := fun j =>
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
      (add_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (inv_nonneg.2 (by linarith [hvlt j]))))
  have hterm : ∀ j : ZMod m, ‖ZMod.dft (E := ℂ) (⇑ψ) j *
      ∑ v ∈ Finset.Ioc 0 Y, (ZMod.stdAddChar j) ^ v‖ ≤ Real.sqrt m *
      ((m : ℝ) / 2 * (((j.val : ℕ) : ℝ)⁻¹ + ((m : ℝ) - (j.val : ℝ))⁻¹)) := by
    intro j
    by_cases hj : j = 0
    · have h0 : ZMod.dft (E := ℂ) (⇑ψ) j = 0 := by
        rw [hj, ZMod.dft_apply_zero]
        exact MulChar.sum_eq_zero_of_ne_one hψ1
      rw [h0, zero_mul, norm_zero]
      exact hnn j
    · have hval0 : 0 < j.val :=
        Nat.pos_of_ne_zero (fun h0 => hj ((ZMod.val_eq_zero j).1 h0))
      have hvpos : (0 : ℝ) < j.val := by exact_mod_cast hval0
      have hz : ZMod.stdAddChar j
          = Complex.exp (Complex.I * ((2 * Real.pi * (j.val : ℝ) / m : ℝ) : ℂ)) := by
        have h := ZMod.stdAddChar_coe (N := m) ((j.val : ℕ) : ℤ)
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
        rw [h]
        congr 1
        push_cast
        ring
      have hsin : 0 < Real.sin (Real.pi * (j.val : ℝ) / m) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · exact div_pos (mul_pos Real.pi_pos hvpos) hm0
        · rw [div_lt_iff₀ hm0]
          exact mul_lt_mul_of_pos_left (hvlt j) Real.pi_pos
      have hnorm : ‖ZMod.stdAddChar j - 1‖ = 2 * Real.sin (Real.pi * (j.val : ℝ) / m) := by
        rw [hz, Complex.norm_exp_I_mul_ofReal_sub_one]
        have e : (2 * Real.pi * (j.val : ℝ) / m) / 2 = Real.pi * (j.val : ℝ) / m := by ring
        rw [e, Real.norm_of_nonneg (mul_nonneg (by norm_num) hsin.le)]
      have hz1 : ‖ZMod.stdAddChar j‖ = 1 := by
        rw [hz, Complex.norm_exp_I_mul_ofReal]
      have hzne : ZMod.stdAddChar j ≠ 1 := by
        intro h
        have h' := hnorm
        rw [h, sub_self, norm_zero] at h'
        linarith
      have hsne : Real.sin (Real.pi * (j.val : ℝ) / m) ≠ 0 := hsin.ne'
      have hG : ‖∑ v ∈ Finset.Ioc 0 Y, (ZMod.stdAddChar j) ^ v‖
          ≤ (Real.sin (Real.pi * (j.val : ℝ) / m))⁻¹ := by
        refine (ba_geom _ hz1 hzne Y).trans ?_
        rw [hnorm]
        apply le_of_eq
        first
        | (field_simp; done)
        | (field_simp; ring)
      have hinvs := ba_inv_sin j.val m hval0 (ZMod.val_lt j)
      rw [norm_mul]
      exact mul_le_mul (hF j) (hG.trans hinvs) (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [hS, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum1 : ‖∑ j : ZMod m, ZMod.dft (E := ℂ) (⇑ψ) j *
      ∑ v ∈ Finset.Ioc 0 Y, (ZMod.stdAddChar j) ^ v‖ ≤ ∑ j : ZMod m, Real.sqrt m *
      ((m : ℝ) / 2 * (((j.val : ℕ) : ℝ)⁻¹ + ((m : ℝ) - (j.val : ℝ))⁻¹)) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
  have hsum2 : ∑ j : ZMod m, Real.sqrt m *
      ((m : ℝ) / 2 * (((j.val : ℕ) : ℝ)⁻¹ + ((m : ℝ) - (j.val : ℝ))⁻¹))
      = Real.sqrt m * ((m : ℝ) / 2 *
        ∑ a ∈ Finset.range m, (((a : ℕ) : ℝ)⁻¹ + ((m : ℝ) - (a : ℝ))⁻¹)) := by
    refine (ba_sum_val (m := m) (fun a : ℕ => Real.sqrt m *
      ((m : ℝ) / 2 * (((a : ℕ) : ℝ)⁻¹ + ((m : ℝ) - (a : ℝ))⁻¹)))).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hT := ba_harm_sum m hm0'
  calc (m : ℝ)⁻¹ * ‖∑ j : ZMod m, ZMod.dft (E := ℂ) (⇑ψ) j *
        ∑ v ∈ Finset.Ioc 0 Y, (ZMod.stdAddChar j) ^ v‖
      ≤ (m : ℝ)⁻¹ * (Real.sqrt m * ((m : ℝ) / 2 *
        ∑ a ∈ Finset.range m, (((a : ℕ) : ℝ)⁻¹ + ((m : ℝ) - (a : ℝ))⁻¹))) :=
        mul_le_mul_of_nonneg_left (hsum1.trans hsum2.le) (inv_nonneg.2 hm0.le)
    _ ≤ (m : ℝ)⁻¹ * (Real.sqrt m * ((m : ℝ) / 2 * (2 * (1 + Real.log m)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hT (by positivity)) (Real.sqrt_nonneg _))
          (inv_nonneg.2 hm0.le)
    _ = Real.sqrt m * (1 + Real.log m) := by
        first
        | (field_simp; done)
        | (field_simp; ring)

/-- Coeur de BA2 : caractère induit par un primitif de module `m`, `q = m r`. -/
lemma ba_pv_core {q m r : ℕ} [NeZero q] [NeZero m] (hqr : q = m * r) (hr : 0 < r) (hm1 : m ≠ 1)
    {χ : DirichletCharacter ℂ q} {ψ : DirichletCharacter ℂ m} (hψ : ψ.IsPrimitive)
    (hχψ : ∀ n : ℕ, χ (n : ZMod q) = if Nat.Coprime n q then ψ (n : ZMod m) else 0) (X : ℕ) :
    ‖∑ v ∈ Finset.Ioc 0 X, χ (v : ZMod q)‖ ≤ 2 * Real.sqrt q * (1 + Real.log q) := by
  classical
  have hq : 0 < q := NeZero.pos q
  have hm0 : 0 < m := NeZero.pos m
  have hμ : ∀ v : ℕ, (∑ e ∈ (Nat.gcd v q).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ))
      = if Nat.Coprime v q then 1 else 0 := by
    intro v
    rw [← Int.cast_sum, ba_moeb]
    by_cases hc : Nat.gcd v q = 1
    · have hc' : Nat.Coprime v q := hc
      simp [hc, hc']
    · have hc' : ¬ Nat.Coprime v q := hc
      simp [hc, hc']
  have hdiv : ∀ v : ℕ, (Nat.gcd v q).divisors = Finset.filter (fun e => e ∣ v) q.divisors := by
    intro v
    ext e
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨⟨h2, hq.ne'⟩, h1⟩
    · rintro ⟨⟨h2, _⟩, h1⟩
      exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_right v hq).ne'⟩
  have hv : ∀ v : ℕ, χ (v : ZMod q) = ∑ e ∈ q.divisors,
      (if e ∣ v then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ψ (v : ZMod m) else 0) := by
    intro v
    have h1 := hμ v
    rw [hdiv v, Finset.sum_filter] at h1
    rw [hχψ v]
    calc (if Nat.Coprime v q then ψ (v : ZMod m) else 0)
        = ψ (v : ZMod m) * (if Nat.Coprime v q then 1 else 0) := by split_ifs <;> simp
      _ = ψ (v : ZMod m) * ∑ e ∈ q.divisors,
            (if e ∣ v then ((ArithmeticFunction.moebius e : ℤ) : ℂ) else 0) := by rw [h1]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hd : e ∣ v
        · simp only [if_pos hd]
          ring
        · simp only [if_neg hd]
          ring
  have hmain : ∑ v ∈ Finset.Ioc 0 X, χ (v : ZMod q) = ∑ e ∈ q.divisors,
      ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ψ (e : ZMod m) *
        ∑ k ∈ Finset.Ioc 0 (X / e), ψ (k : ZMod m) := by
    calc ∑ v ∈ Finset.Ioc 0 X, χ (v : ZMod q)
        = ∑ v ∈ Finset.Ioc 0 X, ∑ e ∈ q.divisors,
            (if e ∣ v then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ψ (v : ZMod m) else 0) :=
          Finset.sum_congr rfl fun v _ => hv v
      _ = ∑ e ∈ q.divisors, ∑ v ∈ Finset.Ioc 0 X,
            (if e ∣ v then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ψ (v : ZMod m) else 0) :=
          Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun e he => ?_
        have he0 : 0 < e := Nat.pos_of_mem_divisors he
        refine (ba_block e X he0
          (fun v => ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ψ (v : ZMod m))).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        try dsimp only
        rw [Nat.cast_mul, map_mul]
        ring
  have hBnn : 0 ≤ Real.sqrt m * (1 + Real.log m) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (by have := Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm0); linarith)
  have hterm : ∀ e : ℕ, ‖((ArithmeticFunction.moebius e : ℤ) : ℂ) * ψ (e : ZMod m) *
      ∑ k ∈ Finset.Ioc 0 (X / e), ψ (k : ZMod m)‖ ≤ Real.sqrt m * (1 + Real.log m) := by
    intro e
    have h1 : ‖((ArithmeticFunction.moebius e : ℤ) : ℂ)‖ ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or e with h | h | h <;> simp [h]
    have h2 : ‖ψ (e : ZMod m)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
    have h3 := ba_pv_prim hψ hm1 (X / e)
    rw [norm_mul, norm_mul]
    calc ‖((ArithmeticFunction.moebius e : ℤ) : ℂ)‖ * ‖ψ (e : ZMod m)‖ *
          ‖∑ k ∈ Finset.Ioc 0 (X / e), ψ (k : ZMod m)‖
        ≤ 1 * 1 * (Real.sqrt m * (1 + Real.log m)) :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _)
            (by norm_num)
      _ = Real.sqrt m * (1 + Real.log m) := by ring
  have hsupp : ∀ e ∈ q.divisors, (((ArithmeticFunction.moebius e : ℤ) : ℂ) * ψ (e : ZMod m) *
      ∑ k ∈ Finset.Ioc 0 (X / e), ψ (k : ZMod m)) ≠ 0 → e ∈ r.divisors := by
    intro e he hne
    have hψe : ψ (e : ZMod m) ≠ 0 := by
      intro h0
      apply hne
      rw [h0]
      simp
    have hu : IsUnit (e : ZMod m) := by
      by_contra hnu
      exact hψe (MulChar.map_nonunit ψ hnu)
    have hcop : Nat.Coprime e m := (ZMod.isUnit_iff_coprime e m).1 hu
    have hdq : e ∣ m * r := by
      have h0 := (Nat.mem_divisors.1 he).1
      rwa [hqr] at h0
    have her : e ∣ r := by
      first
      | exact hcop.dvd_of_dvd_mul_left hdq
      | exact hcop.dvd_of_dvd_mul_right (by rwa [mul_comm] at hdq)
    exact Nat.mem_divisors.2 ⟨her, hr.ne'⟩
  have hbound := ba_sum_bound q.divisors r.divisors
    (fun e => ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ψ (e : ZMod m) *
      ∑ k ∈ Finset.Ioc 0 (X / e), ψ (k : ZMod m)) _ hterm hsupp
  have hcard := ba_card_divisors r hr
  have hqR : (q : ℝ) = (m : ℝ) * (r : ℝ) := by exact_mod_cast hqr
  have hs : Real.sqrt q = Real.sqrt m * Real.sqrt r := by
    rw [hqR, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hmq : m ≤ q := Nat.le_of_dvd hq ⟨r, hqr⟩
  have hlog : Real.log m ≤ Real.log q :=
    Real.log_le_log (by exact_mod_cast hm0) (by exact_mod_cast hmq)
  rw [hmain]
  calc _ ≤ (r.divisors.card : ℝ) * (Real.sqrt m * (1 + Real.log m)) := hbound
    _ ≤ (2 * Real.sqrt r) * (Real.sqrt m * (1 + Real.log m)) :=
        mul_le_mul_of_nonneg_right hcard hBnn
    _ = 2 * (Real.sqrt m * Real.sqrt r) * (1 + Real.log m) := by ring
    _ = 2 * Real.sqrt q * (1 + Real.log m) := by rw [hs]
    _ ≤ 2 * Real.sqrt q * (1 + Real.log q) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- BA2 : Pólya--Vinogradov pour tout caractère non principal, intervalles initiaux. -/
theorem own_polya_vinogradov {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (h : χ ≠ 1) (X : ℕ) : ‖∑ v ∈ Finset.Ioc 0 X, χ v‖ ≤ 2 * √q * (1 + Real.log q) := by
  classical
  have hq : 0 < q := NeZero.pos q
  haveI hnz : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero (χ := χ)⟩
  obtain ⟨r, hr⟩ := DirichletCharacter.conductor_dvd_level (χ := χ)
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hr
    omega
  have hm1 : χ.conductor ≠ 1 := fun h1 =>
    h ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).2 h1)
  refine ba_pv_core (m := χ.conductor) (r := r) hr hr0 hm1 (ψ := χ.primitiveCharacter)
    (DirichletCharacter.primitiveCharacter_isPrimitive (χ := χ)) ?_ X
  intro n
  by_cases hc : Nat.Coprime n q
  · rw [if_pos hc]
    have := DirichletCharacter.primitiveCharacter_apply_of_isCoprime (χ := χ) (a := (n : ℤ))
      (Nat.isCoprime_iff_coprime.2 hc)
    simp only [Int.cast_natCast] at this
    exact this.symm
  · rw [if_neg hc]
    exact MulChar.map_nonunit χ (fun hu => hc ((ZMod.isUnit_iff_coprime n q).1 hu))

#print axioms RHClosure.own_norm_gaussSum_of_isPrimitive
#print axioms RHClosure.own_polya_vinogradov
assert_avoids RHClosure.own_norm_gaussSum_of_isPrimitive : norm_gaussSum_of_isPrimitive polya_vinogradov New.grh riemannHypothesis eventually_primeError_le_rpow
assert_avoids RHClosure.own_polya_vinogradov : norm_gaussSum_of_isPrimitive polya_vinogradov New.grh riemannHypothesis eventually_primeError_le_rpow

end RHClosure
