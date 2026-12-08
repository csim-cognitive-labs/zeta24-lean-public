import Bridge.StepAY
import Bridge.StepBJ1
import New.Heights.Heights

/-!
# E515 (BP6) : branchement de `own_integral_forms_long` et versions propres des lemmes de hauteur

(1) `own_integral_forms_long_plugged` : énoncé de `Data.integral_forms_long` ; preuve de `StepBJ3` où le calcul
de hauteurs externe (`HeightLe.pow/mul/mono/nonneg`) et `Data.le_of_hasLogBound` sont remplacés par nos lemmes.
(3) Versions « propres » : mêmes preuves que `StepBK1`/`StepBM1`, copiées après retrait des instances externes
sur ℂ (voir `StepBA`), pour que leurs clôtures ne portent plus ces constantes.
-/

section E515BP6

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

attribute [-instance] complexPlace instSecondCountableTopologyComplex_lib instContinuousAddComplex_lib
  instValuativeArcComplex
attribute [-instance] IsAICLocal.toIsDomain instIsAICLocal instIsAICOfIsAlgClosed
/- Essai 2 : instances externes restantes vues par `audit_external`. -/
attribute [-instance] instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_lib instFactPrimeValNat_lib

open Filter Finset IntermediateField Module Real AdjoinSimple Polynomial

namespace RHClosure

/-- Énoncé de `log_product_formula` : formule du produit pour ℚ, en logarithmes. -/
theorem own_log_product_formula_clean {M : ℕ} {q : ℚ} (h : q.num.natAbs ⊔ q.den < M) :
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
theorem own_HeightLe_mono_clean (h : HeightLe c y) (hc : c ≤ c')
    (hy : ∀ ι : PrimePadicIso, ‖ι.2 (y' ι)‖ ≤ ‖ι.2 (y ι)‖) : HeightLe c' y' := by
  obtain ⟨H, α, e, hH, h1, h2, h3⟩ := h
  refine ⟨H, α, e, hH, h1, fun ι => ?_, h3.mono fun M hM => hM.trans hc⟩
  calc ‖ι.2 (H * y' ι)‖ = ‖ι.2 H‖ * ‖ι.2 (y' ι)‖ := by rw [map_mul, norm_mul]
    _ ≤ ‖ι.2 H‖ * ‖ι.2 (y ι)‖ := mul_le_mul_of_nonneg_left (hy ι) (norm_nonneg _)
    _ = ‖ι.2 (H * y ι)‖ := by rw [map_mul, norm_mul]
    _ ≤ Real.exp (e ι.1) := h2 ι


/-- Énoncé de `HeightLe.of_le`. -/
theorem own_HeightLe_of_le_clean {e : ℕ → ℝ} (he : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, e l ≤ c)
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
theorem own_HeightLe_mul_clean : HeightLe c y → HeightLe c' y' → HeightLe (c + c') (y * y') := by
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
theorem own_HeightLe_one_zero_clean : HeightLe 0 (1 : PrimePadicIso → ℂ) :=
  own_HeightLe_of_le_clean (e := fun _ => 0)
    (fun T _ => by simp only [Finset.sum_const_zero, le_refl])
    (fun ι => by simp only [Pi.one_apply, map_one, norm_one, Real.exp_zero, le_refl])


/-- Énoncé de `HeightLe.pow`. -/
theorem own_HeightLe_pow_clean (h : HeightLe c y) (n : ℕ) : HeightLe (n * c) (y ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact own_HeightLe_one_zero_clean
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact own_HeightLe_mul_clean ih h


/-- Énoncé de `mk_complex_eq_mk_padicAlgCl` : `#ℂ = #(PadicAlgCl p)`. -/
theorem own_mk_complex_eq_mk_padicAlgCl_clean {p : ℕ} [Fact p.Prime] :
    Cardinal.mk ℂ = Cardinal.mk (PadicAlgCl p) := by
  rw [Cardinal.mk_complex]
  refine le_antisymm (continuum_le_cardinal_of_module ℚ_[p] (PadicAlgCl p)) ?_
  have h1 : Cardinal.mk (PadicAlgCl p) ≤ max (Cardinal.mk ℚ_[p]) Cardinal.aleph0 :=
    Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)
  have h3 : Cardinal.mk (ℕ → ℚ) = Cardinal.continuum := by
    first
      | simp [Cardinal.mk_arrow, Cardinal.mkRat, Cardinal.aleph0_power_aleph0]
      | (rw [Cardinal.mk_arrow]; simp [Cardinal.mkRat, Cardinal.aleph0_power_aleph0])
  have h2 : Cardinal.mk ℚ_[p] ≤ Cardinal.continuum := by
    have h4 : Cardinal.mk ℚ_[p] ≤ Cardinal.mk (ℕ → ℚ) :=
      (Cardinal.mk_quotient_le).trans (Cardinal.mk_subtype_le _)
    exact h4.trans h3.le
  exact h1.trans (max_le h2 Cardinal.aleph0_le_continuum)


/-- Énoncé de `exists_ringEquiv_extend` : prolongement d'un plongement en isomorphisme. -/
theorem own_exists_ringEquiv_extend_clean {L : Type} {K : Type*} [Field L] [IsAlgClosed L] [CommRing K]
    [Countable K] (e : Cardinal.mk ℂ = Cardinal.mk L) (f : K →+* ℂ) (g : K →+* L)
    (hf : (⇑f).Injective := by apply RingHom.injective)
    (hg : (⇑g).Injective := by apply RingHom.injective) :
    ∃ σ : ℂ ≃+* L, ∀ a, σ (f a) = g a := by
  letI : Algebra K ℂ := f.toAlgebra
  letI : Algebra K L := g.toAlgebra
  haveI : Nontrivial K := f.domain_nontrivial
  haveI : FaithfulSMul K ℂ := (faithfulSMul_iff_algebraMap_injective K ℂ).2 hf
  haveI : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).2 hg
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K L
  have hR : Cardinal.mk K ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hC : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  have hL : Cardinal.aleph0 < Cardinal.mk L := by
    rw [← e]
    exact hC
  have hs_card : Cardinal.mk ℂ = Cardinal.mk s := by
    simpa using IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ hs hR hC
  have ht_card : Cardinal.mk L = Cardinal.mk t := by
    simpa using IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ ht hR hL
  obtain ⟨u⟩ : Nonempty (s ≃ t) := Cardinal.eq.1 (hs_card.symm.trans (e.trans ht_card))
  haveI hacs : IsAlgClosure (Algebra.adjoin K (Set.range ((↑) : s → ℂ))) ℂ :=
    IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  haveI hact : IsAlgClosure (Algebra.adjoin K (Set.range ((↑) : t → L))) L :=
    IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let E : Algebra.adjoin K (Set.range ((↑) : s → ℂ)) ≃ₐ[K]
      Algebra.adjoin K (Set.range ((↑) : t → L)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv K u).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ L E.toRingEquiv, fun a => ?_⟩
  have h1 : f a = algebraMap (Algebra.adjoin K (Set.range ((↑) : s → ℂ))) ℂ
      (algebraMap K (Algebra.adjoin K (Set.range ((↑) : s → ℂ))) a) := by
    first
      | rfl
      | exact IsScalarTower.algebraMap_apply K (Algebra.adjoin K (Set.range ((↑) : s → ℂ))) ℂ a
  have h2 : E.toRingEquiv (algebraMap K (Algebra.adjoin K (Set.range ((↑) : s → ℂ))) a) =
      algebraMap K (Algebra.adjoin K (Set.range ((↑) : t → L))) a := E.commutes a
  have h3 : algebraMap (Algebra.adjoin K (Set.range ((↑) : t → L))) L
      (algebraMap K (Algebra.adjoin K (Set.range ((↑) : t → L))) a) = g a := by
    first
      | rfl
      | exact (IsScalarTower.algebraMap_apply K (Algebra.adjoin K (Set.range ((↑) : t → L))) L a).symm
  have h4 := IsAlgClosure.equivOfEquiv_algebraMap ℂ L E.toRingEquiv
    (algebraMap K (Algebra.adjoin K (Set.range ((↑) : s → ℂ))) a)
  rw [h1, h4, h2, h3]


/-- Énoncé de `isAlgebraic_of_padic` : un complexe borné sous tous les isomorphismes avec `ℚ̄₂` est algébrique. -/
theorem own_isAlgebraic_of_padic_clean {x : ℂ} {c : ℝ}
    (h : ∀ ι : ℂ ≃+* PadicAlgCl 2, ‖complexToCp (p := 2) ι x‖ ≤ c) : IsAlgebraic ℚ x := by
  by_contra hx
  have hU : IsOpen {z : PadicAlgCl 2 | c < ‖z‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨y, hyalg, hyc⟩ := ((Algebraic.countable ℚ (PadicAlgCl 2)).dense_compl ℚ_[2]).exists_mem_open
    hU (NormedField.exists_lt_norm (PadicAlgCl 2) c)
  have hy : Transcendental ℚ y := hyalg
  have hyc' : c < ‖y‖ := hyc
  haveI : Countable ℚ[X] := by
    have h0 := Polynomial.cardinalMk_le_max (R := ℚ)
    exact Cardinal.mk_le_aleph0_iff.1 (h0.trans (max_le Cardinal.mkRat.le le_rfl))
  have hf : Function.Injective ⇑(aeval x : ℚ[X] →ₐ[ℚ] ℂ).toRingHom :=
    transcendental_iff_injective.1 hx
  have hg : Function.Injective ⇑(aeval y : ℚ[X] →ₐ[ℚ] PadicAlgCl 2).toRingHom :=
    transcendental_iff_injective.1 hy
  obtain ⟨ι, hι⟩ := own_exists_ringEquiv_extend_clean (own_mk_complex_eq_mk_padicAlgCl_clean (p := 2))
    (aeval x : ℚ[X] →ₐ[ℚ] ℂ).toRingHom (aeval y : ℚ[X] →ₐ[ℚ] PadicAlgCl 2).toRingHom hf hg
  have e1 : (aeval x : ℚ[X] →ₐ[ℚ] ℂ).toRingHom Polynomial.X = x := Polynomial.aeval_X x
  have e2 : (aeval y : ℚ[X] →ₐ[ℚ] PadicAlgCl 2).toRingHom Polynomial.X = y := Polynomial.aeval_X y
  have hιx : ι x = y := by
    have h0 := hι Polynomial.X
    rw [e1, e2] at h0
    exact h0
  have h3 : ‖complexToCp (p := 2) ι x‖ = ‖ι x‖ := PadicComplex.norm_extends 2 (ι x)
  have h4 := h ι
  rw [h3, hιx] at h4
  exact absurd h4 (not_le.2 hyc')


/-- Auxiliaire : si ‖σ H‖ ≤ exp a pour tout isomorphisme σ de ℂ sur F (corps algébriquement clos de même
cardinal), la norme dans F de la norme absolue du générateur de ℚ(H) est au plus exp (deg · a). -/
theorem own_norm_gen_le_clean {F : Type} [NormedField F] [CharZero F] [IsAlgClosed F]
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
    obtain ⟨ι, hι⟩ := own_exists_ringEquiv_extend_clean hcard (IntermediateField.val ℚ⟮H⟯).toRingHom σ.toRingHom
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
theorem own_HeightLe_nonneg_clean {c : ℝ} (h : HeightLe c 1) : 0 ≤ c := by
  obtain ⟨H, α, e, hH, hσ, hι, hM⟩ := h
  have hι' : ∀ ι : PrimePadicIso, ‖ι.2 H‖ ≤ Real.exp (e ι.1) := by
    intro ι
    have h0 := hι ι
    rwa [Pi.one_apply, mul_one] at h0
  have halg : IsAlgebraic ℚ H := by
    refine own_isAlgebraic_of_padic_clean (c := Real.exp (e 2)) fun ι => ?_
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
    own_norm_gen_le_clean (F := ℂ) rfl hint hσ
  have hL : ∀ l : ℕ, l.Prime → Real.log ((padicNorm l N : ℚ) : ℝ) ≤ (n : ℝ) * e l := by
    intro l hl
    haveI : Fact l.Prime := ⟨hl⟩
    have hb : ‖((N : ℚ) : PadicAlgCl l)‖ ≤ Real.exp ((n : ℝ) * e l) :=
      own_norm_gen_le_clean (F := PadicAlgCl l) own_mk_complex_eq_mk_padicAlgCl_clean hint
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
  have hpf := own_log_product_formula_clean hM2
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

end E515BP6

section E515BP6plugged

open Finset LinearMap Real Submodule LevelPlaces.LevelForm

namespace RHClosure

/-- **BP6.** Énoncé de `Data.integral_forms_long`, par la chaîne de `own_integral_forms_long` (BJ3) où le calcul
de hauteurs et la comparaison d'échelles sont les nôtres (versions propres). -/
theorem own_integral_forms_long_plugged {P} {D : Data P} {n : ℕ} {y : Fin n → D.rows} {δ V : ℝ}
    (i : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.rowDim ≤ n) (I : D.IndexLe y δ)
    (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V) :
    D.rowDim * (D.mainHeight - 3 * (D.logB * D.budget)) ≤ V + 2 * δ := by
  -- entrées externes lourdes : une famille de twists ajustée, volumes non nuls, deux bornes de hauteur
  obtain ⟨θ, o⟩ := exists_isFitFamily D
  obtain ⟨c, _, Z⟩ := D.volume_iota_eq_prod_liftVolume
  have h1 := Data.heightLe_volume_rows i hn I hV o
  have h2 := Data.heightLe_volume_ratio_sq o
  have e1 : ∀ ι, (D.𝔷 (θ ι) / D.𝔷 (1 : D.MFoldTwist)) ^ 2 *
      (D.𝔷 (1 : D.MFoldTwist) ^ 2 / D.𝔷 (θ ι) ^ 2) = 1 := by
    intro ι
    have a := (Z (θ ι)).1
    have b := (Z (1 : D.MFoldTwist)).1
    field_simp
  -- calcul de hauteurs : nos lemmes
  have h3 := own_HeightLe_mul_clean (own_HeightLe_pow_clean h1 2) h2
  have h4 : HeightLe ((2 : ℕ) * (V + 2 * δ + D.rowDim * D.b) +
      2 * D.rowDim * (2 * (D.logB * D.budget) - D.mainHeight)) (1 : PrimePadicIso → ℂ) := by
    refine own_HeightLe_mono_clean h3 le_rfl (fun ι => le_of_eq ?_)
    first
      | (simp only [Pi.mul_apply, Pi.pow_apply, Pi.one_apply]; rw [e1 ι]; simp)
      | (simp [Pi.mul_apply, Pi.pow_apply, e1 ι])
  have h5 : 0 ≤ ((2 : ℕ) : ℝ) * (V + 2 * δ + D.rowDim * D.b) +
      2 * D.rowDim * (2 * (D.logB * D.budget) - D.mainHeight) := own_HeightLe_nonneg_clean h4
  have h6 : 0 ≤ 2 * (V + 2 * δ + D.rowDim * D.b) +
      2 * D.rowDim * (2 * (D.logB * D.budget) - D.mainHeight) := by
    first | exact_mod_cast h5 | (push_cast at h5; linarith)
  have hb : D.b ≤ D.logB * D.budget := own_le_of_hasLogBound D
  have hd : (D.rowDim : ℝ) * D.b ≤ D.rowDim * (D.logB * D.budget) :=
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
  linarith

end RHClosure

end E515BP6plugged

assert_avoids RHClosure.own_mk_complex_eq_mk_padicAlgCl_clean : mk_complex_eq_mk_padicAlgCl
assert_avoids RHClosure.own_exists_ringEquiv_extend_clean : exists_ringEquiv_extend
assert_avoids RHClosure.own_isAlgebraic_of_padic_clean : isAlgebraic_of_padic
assert_avoids RHClosure.own_HeightLe_nonneg_clean : HeightLe.nonneg isAlgebraic_of_padic exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl
audit_external RHClosure.own_mk_complex_eq_mk_padicAlgCl_clean
audit_external RHClosure.own_exists_ringEquiv_extend_clean
audit_external RHClosure.own_isAlgebraic_of_padic_clean
audit_external RHClosure.own_HeightLe_nonneg_clean

example : (type_of% @RHClosure.own_integral_forms_long_plugged) = (type_of% @Data.integral_forms_long) := rfl

#print axioms RHClosure.own_integral_forms_long_plugged
/- Noms NON évitables, vus par `trace_external` (fichier scratch, supprimé) : `HeightLe.pow`, `HeightLe.mul`,
`HeightLe.prod` entrent par `Data.heightLe_volume_ratio_sq` ; `HeightLe.mono` par `Data.heightLe_volume_rows` ;
`HeightLe.of_le` par `exists_isFitFamily` ; `exists_ringEquiv_extend` et `mk_complex_eq_mk_padicAlgCl` par
`exists_isFitFamily` -> `Data.hasRigidLabels_spaceW` -> `Data.occurringLabels_subsingleton` ;
`isAlgebraic_of_padic` par `Parameters.c` -> `Parameters.exists_isJetConjugate_generator`. Seuls tiennent
`Data.integral_forms_long` et `HeightLe.nonneg`. -/
assert_avoids RHClosure.own_integral_forms_long_plugged : Data.integral_forms_long HeightLe.nonneg
audit_external RHClosure.own_integral_forms_long_plugged
