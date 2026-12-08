import Bridge.StepBK1

/-!
# E514 (BM1) : les trois lemmes classiques de `own_HeightLe_nonneg` par nos preuves

`own_isAlgebraic_of_padic`, `own_exists_ringEquiv_extend`, `own_mk_complex_eq_mk_padicAlgCl` ont les énoncés de
`isAlgebraic_of_padic`, `exists_ringEquiv_extend`, `mk_complex_eq_mk_padicAlgCl` du paquet externe GRH (Levent
Alpöge avec Claude, Apache 2.0), sur Mathlib seul. Puis `own_HeightLe_nonneg'` : énoncé de `HeightLe.nonneg`, par la
preuve de `StepBK1` avec ces trois lemmes.
-/

section E514BM1

open Filter Finset IntermediateField Module Real AdjoinSimple Polynomial

namespace RHClosure

/-- Énoncé de `mk_complex_eq_mk_padicAlgCl` : `#ℂ = #(PadicAlgCl p)`. -/
theorem own_mk_complex_eq_mk_padicAlgCl {p : ℕ} [Fact p.Prime] :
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
theorem own_exists_ringEquiv_extend {L : Type} {K : Type*} [Field L] [IsAlgClosed L] [CommRing K]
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
theorem own_isAlgebraic_of_padic {x : ℂ} {c : ℝ}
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
  obtain ⟨ι, hι⟩ := own_exists_ringEquiv_extend (own_mk_complex_eq_mk_padicAlgCl (p := 2))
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
theorem own_norm_gen_le' {F : Type} [NormedField F] [CharZero F] [IsAlgClosed F]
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
    obtain ⟨ι, hι⟩ := own_exists_ringEquiv_extend hcard (IntermediateField.val ℚ⟮H⟯).toRingHom σ.toRingHom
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
theorem own_HeightLe_nonneg' {c : ℝ} (h : HeightLe c 1) : 0 ≤ c := by
  obtain ⟨H, α, e, hH, hσ, hι, hM⟩ := h
  have hι' : ∀ ι : PrimePadicIso, ‖ι.2 H‖ ≤ Real.exp (e ι.1) := by
    intro ι
    have h0 := hι ι
    rwa [Pi.one_apply, mul_one] at h0
  have halg : IsAlgebraic ℚ H := by
    refine own_isAlgebraic_of_padic (c := Real.exp (e 2)) fun ι => ?_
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
    own_norm_gen_le' (F := ℂ) rfl hint hσ
  have hL : ∀ l : ℕ, l.Prime → Real.log ((padicNorm l N : ℚ) : ℝ) ≤ (n : ℝ) * e l := by
    intro l hl
    haveI : Fact l.Prime := ⟨hl⟩
    have hb : ‖((N : ℚ) : PadicAlgCl l)‖ ≤ Real.exp ((n : ℝ) * e l) :=
      own_norm_gen_le' (F := PadicAlgCl l) own_mk_complex_eq_mk_padicAlgCl hint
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

end E514BM1

#print axioms RHClosure.own_mk_complex_eq_mk_padicAlgCl
#print axioms RHClosure.own_exists_ringEquiv_extend
#print axioms RHClosure.own_isAlgebraic_of_padic
#print axioms RHClosure.own_HeightLe_nonneg'

assert_avoids RHClosure.own_mk_complex_eq_mk_padicAlgCl : mk_complex_eq_mk_padicAlgCl
assert_avoids RHClosure.own_exists_ringEquiv_extend : exists_ringEquiv_extend
assert_avoids RHClosure.own_isAlgebraic_of_padic : isAlgebraic_of_padic
assert_avoids RHClosure.own_HeightLe_nonneg' : HeightLe.nonneg isAlgebraic_of_padic exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl

audit_external RHClosure.own_mk_complex_eq_mk_padicAlgCl
audit_external RHClosure.own_exists_ringEquiv_extend
audit_external RHClosure.own_isAlgebraic_of_padic
audit_external RHClosure.own_HeightLe_nonneg'
