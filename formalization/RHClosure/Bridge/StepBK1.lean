import Bridge.StepAK
import New.Heights.Heights

/-!
# E511 (BK1) : les hauteurs de familles indexées par les plongements ℓ-adiques, par nos preuves

Sept énoncés `own_…` ont l'énoncé des lemmes `log_product_formula`, `HeightLe.mono`, `HeightLe.of_le`,
`HeightLe.mul`, `HeightLe.prod`, `HeightLe.pow`, `HeightLe.nonneg` de `New/Heights/Heights.lean` du paquet externe
GRH (Levent Alpöge avec Claude, Apache 2.0). Les définitions externes `PrimePadicIso` et `HeightLe` sont gardées ;
les lemmes externes de ce fichier ne sont pas appelés. Les six premiers énoncés sont prouvés sur Mathlib et sur
les lemmes `own_` précédents seulement. Pour `own_HeightLe_nonneg` : le corps de la preuve (norme du générateur de
ℚ(H), bornes archimédienne et ℓ-adiques, formule du produit) est le nôtre ; trois lemmes externes sont appelés
(`isAlgebraic_of_padic`, `exists_ringEquiv_extend`, `mk_complex_eq_mk_padicAlgCl`).
-/

section E511BK1

open Filter Finset IntermediateField Module Real AdjoinSimple

namespace RHClosure

/-- Énoncé de `log_product_formula` : formule du produit pour ℚ, en logarithmes. -/
theorem own_log_product_formula {M : ℕ} {q : ℚ} (h : q.num.natAbs ⊔ q.den < M) :
    log q + ∑ p ∈ range M with p.Prime, log (padicNorm p q) = 0 := by
  by_cases hq : q = 0
  · subst hq
    simp only [padicNorm.zero, Rat.cast_zero, Real.log_zero, Finset.sum_const_zero, add_zero]
  · have hn0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hq)
    have hd0 : q.den ≠ 0 := Rat.den_ne_zero q
    have hnM : q.num.natAbs < M := lt_of_le_of_lt le_sup_left h
    have hdM : q.den < M := lt_of_le_of_lt le_sup_right h
    have e1 := Nat.prod_pow_prime_padicValNat _ hn0 M hnM
    have e2 := Nat.prod_pow_prime_padicValNat _ hd0 M hdM
    have l1 : Real.log (q.num.natAbs : ℝ) =
        ∑ p ∈ range M with p.Prime, (padicValNat p q.num.natAbs : ℝ) * Real.log p := by
      have h0 := congrArg (fun n : ℕ => Real.log (n : ℝ)) e1
      simp only [Nat.cast_prod, Nat.cast_pow] at h0
      rw [← h0, Real.log_prod]
      · exact Finset.sum_congr rfl fun p _ => Real.log_pow _ _
      · intro p hp
        exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.Prime.ne_zero (Finset.mem_filter.1 hp).2))
    have l2 : Real.log (q.den : ℝ) =
        ∑ p ∈ range M with p.Prime, (padicValNat p q.den : ℝ) * Real.log p := by
      have h0 := congrArg (fun n : ℕ => Real.log (n : ℝ)) e2
      simp only [Nat.cast_prod, Nat.cast_pow] at h0
      rw [← h0, Real.log_prod]
      · exact Finset.sum_congr rfl fun p _ => Real.log_pow _ _
      · intro p hp
        exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.Prime.ne_zero (Finset.mem_filter.1 hp).2))
    have lp : ∀ p ∈ Finset.filter (fun p => p.Prime) (range M),
        Real.log ((padicNorm p q : ℚ) : ℝ) =
          -((padicValNat p q.num.natAbs : ℝ) * Real.log p) + (padicValNat p q.den : ℝ) * Real.log p := by
      intro p _
      have hv : padicValRat p q = (padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ) := rfl
      have h1 : ((padicNorm p q : ℚ) : ℝ) = (p : ℝ) ^ (-padicValRat p q) := by
        rw [padicNorm.eq_zpow_of_nonzero hq, Rat.cast_zpow, Rat.cast_natCast]
      rw [h1, Real.log_zpow, hv]
      simp only [Int.cast_neg, Int.cast_sub, Int.cast_natCast]
      ring
    have hsum : ∑ p ∈ range M with p.Prime, Real.log ((padicNorm p q : ℚ) : ℝ) =
        -Real.log (q.num.natAbs : ℝ) + Real.log (q.den : ℝ) := by
      rw [Finset.sum_congr rfl lp, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← l1, ← l2]
    have habs : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def, abs_div, Nat.abs_cast]
      congr 1
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have lq : Real.log (q : ℝ) = Real.log (q.num.natAbs : ℝ) - Real.log (q.den : ℝ) := by
      rw [← Real.log_abs, habs, Real.log_div (Nat.cast_ne_zero.2 hn0) (Nat.cast_ne_zero.2 hd0)]
    rw [lq, hsum]
    ring

variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

/-- Énoncé de `HeightLe.mono`. -/
theorem own_HeightLe_mono (h : HeightLe c y) (hc : c ≤ c')
    (hy : ∀ ι : PrimePadicIso, ‖ι.2 (y' ι)‖ ≤ ‖ι.2 (y ι)‖) : HeightLe c' y' := by
  obtain ⟨H, α, e, hH, h1, h2, h3⟩ := h
  refine ⟨H, α, e, hH, h1, fun ι => ?_, h3.mono fun M hM => hM.trans hc⟩
  calc ‖ι.2 (H * y' ι)‖ = ‖ι.2 H‖ * ‖ι.2 (y' ι)‖ := by rw [map_mul, norm_mul]
    _ ≤ ‖ι.2 H‖ * ‖ι.2 (y ι)‖ := mul_le_mul_of_nonneg_left (hy ι) (norm_nonneg _)
    _ = ‖ι.2 (H * y ι)‖ := by rw [map_mul, norm_mul]
    _ ≤ Real.exp (e ι.1) := h2 ι

/-- Énoncé de `HeightLe.of_le`. -/
theorem own_HeightLe_of_le {e : ℕ → ℝ} (he : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, e l ≤ c)
    (h : ∀ ι : PrimePadicIso, ‖ι.2 (y ι)‖ ≤ exp (e ι.1)) : HeightLe c y := by
  refine ⟨1, 0, e, one_ne_zero, ?_, ?_, ?_⟩
  · intro σ
    rw [map_one, norm_one, Real.exp_zero]
  · intro ι
    rw [one_mul]
    exact h ι
  · refine Filter.Eventually.of_forall fun M => ?_
    rw [zero_add]
    exact he _ fun l hl => (Finset.mem_filter.1 hl).2

/-- Énoncé de `HeightLe.mul`. -/
theorem own_HeightLe_mul : HeightLe c y → HeightLe c' y' → HeightLe (c + c') (y * y') := by
  rintro ⟨H, α, e, hH, a1, a2, a3⟩ ⟨K, β, f, hK, b1, b2, b3⟩
  refine ⟨H * K, α + β, e + f, mul_ne_zero hH hK, ?_, ?_, ?_⟩
  · intro σ
    rw [map_mul, norm_mul, Real.exp_add]
    exact mul_le_mul (a1 σ) (b1 σ) (norm_nonneg _) (Real.exp_nonneg _)
  · intro ι
    have hyy : H * K * (y * y') ι = (H * y ι) * (K * y' ι) := by
      rw [Pi.mul_apply]
      exact mul_mul_mul_comm H K (y ι) (y' ι)
    rw [hyy, map_mul, norm_mul, Pi.add_apply, Real.exp_add]
    exact mul_le_mul (a2 ι) (b2 ι) (norm_nonneg _) (Real.exp_nonneg _)
  · filter_upwards [a3, b3] with M h1 h2
    have hs : ∑ l ∈ range M with l.Prime, (e + f) l =
        ∑ l ∈ range M with l.Prime, e l + ∑ l ∈ range M with l.Prime, f l := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [hs]
    linarith

/-- La famille constante 1 a une hauteur au plus 0 (auxiliaire de `prod` et `pow`). -/
theorem own_HeightLe_one_zero : HeightLe 0 (1 : PrimePadicIso → ℂ) :=
  own_HeightLe_of_le (e := fun _ => 0)
    (fun T _ => by simp only [Finset.sum_const_zero, le_refl])
    (fun ι => by simp only [Pi.one_apply, map_one, norm_one, Real.exp_zero, le_refl])

/-- Énoncé de `HeightLe.prod`. -/
theorem own_HeightLe_prod {ι : Type*} {s : Finset ι} {c : ι → ℝ} {y : ι → PrimePadicIso → ℂ}
    (h : ∀ i ∈ s, HeightLe (c i) (y i)) : HeightLe (∑ i ∈ s, c i) (∏ i ∈ s, y i) := by
  revert h
  induction s using Finset.cons_induction with
  | empty =>
    intro _
    rw [Finset.sum_empty, Finset.prod_empty]
    exact own_HeightLe_one_zero
  | cons a s ha ih =>
    intro h
    rw [Finset.sum_cons, Finset.prod_cons]
    exact own_HeightLe_mul (h a (Finset.mem_cons.2 (Or.inl rfl)))
      (ih fun i hi => h i (Finset.mem_cons.2 (Or.inr hi)))

/-- Énoncé de `HeightLe.pow`. -/
theorem own_HeightLe_pow (h : HeightLe c y) (n : ℕ) : HeightLe (n * c) (y ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact own_HeightLe_one_zero
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact own_HeightLe_mul ih h

/-- Auxiliaire : si ‖σ H‖ ≤ exp a pour tout isomorphisme σ de ℂ sur F (corps algébriquement clos de même
cardinal), la norme dans F de la norme absolue du générateur de ℚ(H) est au plus exp (deg · a). -/
theorem own_norm_gen_le {F : Type} [NormedField F] [CharZero F] [IsAlgClosed F]
    (hcard : Cardinal.mk ℂ = Cardinal.mk F) {H : ℂ} (hH : IsIntegral ℚ H) {a : ℝ}
    (h : ∀ ι : ℂ ≃+* F, ‖ι H‖ ≤ Real.exp a) :
    ‖((Algebra.norm ℚ (AdjoinSimple.gen ℚ H) : ℚ) : F)‖ ≤ Real.exp ((finrank ℚ ℚ⟮H⟯ : ℝ) * a) := by
  haveI : FiniteDimensional ℚ ℚ⟮H⟯ := adjoin.finiteDimensional hH
  haveI : Countable ℚ⟮H⟯ := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := ℚ⟮H⟯)
  have hN0 : algebraMap ℚ F (Algebra.norm ℚ (AdjoinSimple.gen ℚ H)) =
      ∏ σ : ℚ⟮H⟯ →ₐ[ℚ] F, σ (AdjoinSimple.gen ℚ H) := by
    first
      | exact Algebra.norm_eq_prod_embeddings ..
      | exact Algebra.norm_eq_prod_embeddings ℚ F (AdjoinSimple.gen ℚ H)
      | exact Algebra.norm_eq_prod_embeddings F (AdjoinSimple.gen ℚ H)
  have hN : ((Algebra.norm ℚ (AdjoinSimple.gen ℚ H) : ℚ) : F) =
      ∏ σ : ℚ⟮H⟯ →ₐ[ℚ] F, σ (AdjoinSimple.gen ℚ H) :=
    (eq_ratCast (algebraMap ℚ F) _).symm.trans hN0
  have hσ : ∀ σ : ℚ⟮H⟯ →ₐ[ℚ] F, ‖σ (AdjoinSimple.gen ℚ H)‖ ≤ Real.exp a := by
    intro σ
    obtain ⟨ι, hι⟩ := exists_ringEquiv_extend hcard (IntermediateField.val ℚ⟮H⟯).toRingHom σ.toRingHom
    have h1 : ι H = σ (AdjoinSimple.gen ℚ H) := hι (AdjoinSimple.gen ℚ H)
    rw [← h1]
    exact h ι
  rw [hN, norm_prod]
  calc ∏ σ : ℚ⟮H⟯ →ₐ[ℚ] F, ‖σ (AdjoinSimple.gen ℚ H)‖
      ≤ ∏ σ : ℚ⟮H⟯ →ₐ[ℚ] F, Real.exp a :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => hσ σ)
    _ = Real.exp ((finrank ℚ ℚ⟮H⟯ : ℝ) * a) := by
        rw [Finset.prod_const, Finset.card_univ]
        first
          | rw [AlgHom.card ℚ ℚ⟮H⟯ F]
          | simp only [AlgHom.card]
        rw [← Real.exp_nat_mul]

/-- Énoncé de `HeightLe.nonneg` : formule du produit. -/
theorem own_HeightLe_nonneg (h : HeightLe c 1) : 0 ≤ c := by
  obtain ⟨H, α, e, hH, hσ, hι, hM⟩ := h
  have hι' : ∀ ι : PrimePadicIso, ‖ι.2 H‖ ≤ Real.exp (e ι.1) := by
    intro ι
    have h0 := hι ι
    rwa [Pi.one_apply, mul_one] at h0
  have halg : IsAlgebraic ℚ H := by
    refine isAlgebraic_of_padic (c := Real.exp (e 2)) fun ι => ?_
    have h2 : ‖ι H‖ ≤ Real.exp (e 2) := hι' ⟨⟨2, Nat.prime_two⟩, ι⟩
    have h3 : ‖complexToCp (p := 2) ι H‖ = ‖ι H‖ := by
      first
        | exact PadicComplex.norm_extends 2 (ι H)
        | (simp only [complexToCp, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
           exact PadicComplex.norm_extends 2 (ι H))
    rw [h3]
    exact h2
  have hint : IsIntegral ℚ H := halg.isIntegral
  haveI : FiniteDimensional ℚ ℚ⟮H⟯ := adjoin.finiteDimensional hint
  have hgen : (AdjoinSimple.gen ℚ H : ℚ⟮H⟯) ≠ 0 := by
    intro h0
    apply hH
    have h1 : ((AdjoinSimple.gen ℚ H : ℚ⟮H⟯) : ℂ) = H := rfl
    rw [h0] at h1
    first
      | exact h1.symm
      | simpa using h1.symm
  have hNne : Algebra.norm ℚ (AdjoinSimple.gen ℚ H) ≠ 0 := Algebra.norm_ne_zero_iff.2 hgen
  have hn : 0 < finrank ℚ ℚ⟮H⟯ := Module.finrank_pos
  set N : ℚ := Algebra.norm ℚ (AdjoinSimple.gen ℚ H) with hNdef
  set n : ℕ := finrank ℚ ℚ⟮H⟯ with hndef
  have hA : ‖((N : ℚ) : ℂ)‖ ≤ Real.exp ((n : ℝ) * α) :=
    own_norm_gen_le (F := ℂ) rfl hint hσ
  have hL : ∀ l : ℕ, l.Prime → Real.log ((padicNorm l N : ℚ) : ℝ) ≤ (n : ℝ) * e l := by
    intro l hl
    haveI : Fact l.Prime := ⟨hl⟩
    have hb : ‖((N : ℚ) : PadicAlgCl l)‖ ≤ Real.exp ((n : ℝ) * e l) :=
      own_norm_gen_le (F := PadicAlgCl l) mk_complex_eq_mk_padicAlgCl hint
        (fun ι => hι' ⟨⟨l, hl⟩, ι⟩)
    have hnorm : ‖((N : ℚ) : PadicAlgCl l)‖ = ((padicNorm l N : ℚ) : ℝ) := by
      have h1 : ((N : ℚ) : PadicAlgCl l) =
          algebraMap ℚ_[l] (PadicAlgCl l) ((N : ℚ) : ℚ_[l]) :=
        (map_ratCast (algebraMap ℚ_[l] (PadicAlgCl l)) N).symm
      rw [h1, PadicAlgCl.norm_extends l, Padic.eq_padicNorm]
    rw [hnorm] at hb
    have hp0 : 0 < ((padicNorm l N : ℚ) : ℝ) := by
      have h0 : padicNorm l N ≠ 0 := padicNorm.nonzero hNne
      have h1 : 0 < padicNorm l N := lt_of_le_of_ne (padicNorm.nonneg N) (Ne.symm h0)
      exact_mod_cast h1
    exact (Real.log_le_iff_le_exp hp0).2 hb
  have hA' : Real.log (N : ℝ) ≤ (n : ℝ) * α := by
    have h0 : ‖((N : ℚ) : ℂ)‖ = |(N : ℝ)| := Complex.norm_ratCast N
    rw [h0] at hA
    have hpos : 0 < |(N : ℝ)| := abs_pos.2 (by exact_mod_cast hNne)
    rw [← Real.log_abs]
    exact (Real.log_le_iff_le_exp hpos).2 hA
  obtain ⟨M, hM1, hM2⟩ := (hM.and (Filter.eventually_gt_atTop (N.num.natAbs ⊔ N.den))).exists
  have hpf := own_log_product_formula hM2
  have hsum : ∑ p ∈ range M with p.Prime, Real.log ((padicNorm p N : ℚ) : ℝ) ≤
      ∑ p ∈ range M with p.Prime, (n : ℝ) * e p :=
    Finset.sum_le_sum fun p hp => hL p (Finset.mem_filter.1 hp).2
  rw [← Finset.mul_sum] at hsum
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hcneg
  have hc0 : c < 0 := not_le.1 hcneg
  have h4 : (n : ℝ) * (α + ∑ l ∈ range M with l.Prime, e l) ≤ (n : ℝ) * c :=
    mul_le_mul_of_nonneg_left hM1 hnpos.le
  have h5 : (n : ℝ) * c < 0 := mul_neg_of_pos_of_neg hnpos hc0
  nlinarith

end RHClosure

end E511BK1

#print axioms RHClosure.own_log_product_formula
#print axioms RHClosure.own_HeightLe_mono
#print axioms RHClosure.own_HeightLe_of_le
#print axioms RHClosure.own_HeightLe_mul
#print axioms RHClosure.own_HeightLe_prod
#print axioms RHClosure.own_HeightLe_pow
#print axioms RHClosure.own_HeightLe_nonneg

assert_avoids RHClosure.own_log_product_formula : log_product_formula
assert_avoids RHClosure.own_HeightLe_mono : HeightLe.mono
assert_avoids RHClosure.own_HeightLe_of_le : HeightLe.of_le
assert_avoids RHClosure.own_HeightLe_mul : HeightLe.mul
assert_avoids RHClosure.own_HeightLe_prod : HeightLe.prod
assert_avoids RHClosure.own_HeightLe_pow : HeightLe.pow
assert_avoids RHClosure.own_HeightLe_nonneg : HeightLe.nonneg

audit_external RHClosure.own_log_product_formula
audit_external RHClosure.own_HeightLe_mono
audit_external RHClosure.own_HeightLe_of_le
audit_external RHClosure.own_HeightLe_mul
audit_external RHClosure.own_HeightLe_prod
audit_external RHClosure.own_HeightLe_pow
audit_external RHClosure.own_HeightLe_nonneg
