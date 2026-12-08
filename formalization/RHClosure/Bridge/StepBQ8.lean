import Bridge.StepBP3
import Bridge.StepAK
import New.Columns.LocalStatement
import New.Columns.ChainValuation
import New.Filling.RowDimension

/-!
# E516 (BQ8) : les entrées côté colonnes encore appelées par le Théorème A et le lemme de remplissage

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E516_LA_LIMITE_LOCALE_COUCHE_4_ET_ASSEMBLAGE_20261205.md`.
Les définitions du paquet externe (GRH, Levent Alpöge avec Claude, Apache 2.0) sont gardées ; les théorèmes
listés ci-dessous sont redémontrés ici avec nos propres décompositions.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option linter.deprecated false

attribute [-instance] complexPlace instSecondCountableTopologyComplex_lib instContinuousAddComplex_lib
  instValuativeArcComplex
attribute [-instance] IsAICLocal.toIsDomain instIsAICLocal instIsAICOfIsAlgClosed

open Finset Module Submodule Data Real

namespace RHClosure

section ShortSection
open Matrix

theorem bq8_weylNormSq_sub_le {T n : Type} [Fintype T] [Fintype n] {κ : T → ℕ → ℕ} (x y : WeylIndex n κ → ℂ) :
    weylNormSq (x - y) ≤ 2 * weylNormSq x + 2 * weylNormSq y := by
  have hnn : 0 ≤ weylNormSq (x + y) := weylNormSq_nonneg _
  have key : weylNormSq (x - y) + weylNormSq (x + y) = 2 * weylNormSq x + 2 * weylNormSq y := by
    unfold weylNormSq
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, star_sub, star_add, sub_dotProduct, add_dotProduct,
      dotProduct_sub, dotProduct_add, Complex.add_re, Complex.sub_re]
    ring
  linarith

theorem own_IsShort_sub_translate {E n : Type} [Field E] [CMType E] [Fintype n]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ} {B : ℝ} {k : Gf E n}
    {φ : SubmoduleElem (AlgForm n κ e)} (h : IsShort B φ) (hk : k ∈ Kf E n) :
    IsShort (4 * B) (φ - (algFormRep κ e k) φ) := by
  have hval : ∀ g, ((algFormRep κ e k) φ).1 g = φ.1 (g * k) := fun g => rfl
  refine ⟨fun p _ _ => ?_, fun σ g => ?_⟩
  · have hφ : φ ∈ integralFormsAt (⊤ : Submodule ℂ (SubmoduleElem (AlgForm n κ e))) (1 : Gf E n) :=
      ⟨trivial, h.1 p⟩
    have hk' : (algFormRep κ e k) φ ∈ integralFormsAt (⊤ : Submodule ℂ (SubmoduleElem (AlgForm n κ e))) (1 : Gf E n) := by
      refine ⟨trivial, fun g => ?_⟩
      have h1 := h.1 p (g * k)
      have hk2 : k ∈ integralAbove n p := Kf_le_localLevel hk
      have h2 := weylGauge_mul (κ := κ) (e := e) (p := p) (g * 1) (ξ := φ.1 (g * k)) hk2
      rw [hval, ← h2]
      simpa only [mul_one] using h1
    exact ((integralFormsAt (⊤ : Submodule ℂ (SubmoduleElem (AlgForm n κ e))) (1 : Gf E n)).sub_mem hφ hk').2
  · have hs := bq8_weylNormSq_sub_le (σ ∘ φ.1 g) (σ ∘ φ.1 (g * k))
    have h1 := h.2 σ g
    have h2 := h.2 σ (g * k)
    have e1 : σ ∘ (φ - (algFormRep κ e k) φ).1 g = σ ∘ φ.1 g - σ ∘ φ.1 (g * k) := by
      funext i; simp [hval]
    rw [e1]
    linarith

end ShortSection

section ColumnsSection
variable {P} (D : Data P)

theorem bq8_finrank_comap_le {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] V) (p : Submodule ℂ V) :
    finrank ℂ (comap f p) ≤ finrank ℂ p + finrank ℂ (LinearMap.ker f) := by
  let f' : comap f p →ₗ[ℂ] p := f.restrict (fun x hx => hx)
  have h1 : finrank ℂ (LinearMap.ker f') ≤ finrank ℂ (LinearMap.ker f) := by
    have hinj : Function.Injective (Submodule.subtype (comap f p)) := Submodule.injective_subtype _
    have : (LinearMap.ker f').map (Submodule.subtype (comap f p)) ≤ LinearMap.ker f := by
      rintro _ ⟨x, hx, rfl⟩
      have : f' x = 0 := hx
      have h2 : f x = 0 := congrArg Subtype.val this
      exact h2
    calc finrank ℂ (LinearMap.ker f') = finrank ℂ ((LinearMap.ker f').map (Submodule.subtype (comap f p))) :=
          (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _))
      _ ≤ _ := Submodule.finrank_mono this
  have h2 : finrank ℂ (LinearMap.range f') ≤ finrank ℂ p := Submodule.finrank_le _
  have h3 : finrank ℂ (LinearMap.range f') + finrank ℂ (LinearMap.ker f') = finrank ℂ (comap f p) :=
    LinearMap.finrank_range_add_finrank_ker f'
  exact h3.symm.le.trans (Nat.add_le_add h2 h1)

theorem own_ramifyingOp_finrank_comap_and_short (s : Finset D.piPlaces)
    (p : Submodule ℂ (SubmoduleElem D.Column)) :
    (finrank ℂ (Submodule.comap (D.ramifyingOp s) p) : ℝ) ≤
      finrank ℂ p + #s * (D.N - 1 : ℝ)⁻¹ * finrank ℂ D.Column ∧
    ∀ B φ, IsShort B φ.1 → IsShort (4 ^ #s * B) (D.ramifyingOp s φ).1 := by
  classical
  -- the one-step operator
  have hstep : ∀ (s : Finset D.piPlaces) (w : D.piPlaces), w ∉ s →
      D.ramifyingOp (insert w s) = (1 - D.centralRep (D.centralGen w)) * D.ramifyingOp s := by
    intro s w hw
    unfold Data.ramifyingOp
    rw [Finset.prod_insert hw, map_mul, map_sub, map_one, Representation.asAlgebraHom_of]
  induction s using Finset.induction_on generalizing p with
  | empty =>
    have h1 : D.ramifyingOp ∅ = 1 := by simp [Data.ramifyingOp]
    refine ⟨?_, ?_⟩
    · have : Submodule.comap (1 : Module.End ℂ (SubmoduleElem D.Column)) p = p := by
        ext x; exact Iff.rfl
      rw [h1, this]; simp
    · intro B φ hφ
      rw [h1]; simpa using hφ
  | insert w s hw ih =>
    rw [hstep s w hw, Finset.card_insert_of_notMem hw]
    have hker := D.finrank_ker_one_sub_centralGen_le w
    have hcomp : Submodule.comap ((1 - D.centralRep (D.centralGen w)) * D.ramifyingOp s) p =
        Submodule.comap (D.ramifyingOp s) (Submodule.comap (1 - D.centralRep (D.centralGen w)) p) :=
      by ext x; exact Iff.rfl
    refine ⟨?_, ?_⟩
    · rw [hcomp]
      have h1 := (ih (Submodule.comap (1 - D.centralRep (D.centralGen w)) p)).1
      have h2 := bq8_finrank_comap_le (1 - D.centralRep (D.centralGen w)) p
      have h2' : (finrank ℂ (Submodule.comap (1 - D.centralRep (D.centralGen w)) p) : ℝ) ≤
          finrank ℂ p + (finrank ℂ (LinearMap.ker (1 - D.centralRep (D.centralGen w))) : ℝ) := by
        exact_mod_cast h2
      push_cast
      linarith [h1, h2', hker]
    · intro B φ hφ
      have h := (ih ⊥).2 B φ hφ
      have h3 := own_IsShort_sub_translate h (D.scalarFin_centralGen_mem w _).1
      have e : (4 : ℝ) ^ (#s + 1) * B = 4 * (4 ^ #s * B) := by ring
      rw [e]
      exact h3

theorem bq8_span_short_all : span ℂ {φ : SubmoduleElem D.Column | IsShort (D.budget.exp / 4 ^ D.f) φ.1} = ⊤ := by
  refine span_isShort_eq_top D.classAut_columnLevel_eq_bot P.cycloConductor_mem_different (M := Fintype.card (D.X 0) * Fintype.card (NumberField.InfinitePlace D.E) + Fintype.card (NumberField.InfinitePlace D.E) * D.a) ?h1 ?h2
  case h1 => 
    have hkpos : 0 < D.k := own_nat_le_of_hasLogBound D (A := 1) (B := D.k)
    have hk : Fintype.card (D.X 0) = D.k := by
      have : D.n 0 = D.k := by simp [Data.n]
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
      simp [this]
      omega
    have hτ : ∀ τ : NumberField.InfinitePlace D.E, ∑ h ∈ range (Fintype.card (D.X 0)), h * D.κ τ h ≤ D.a := by
      intro τ
      rw [hk]
      have hz : ∀ h ∈ range D.k, h ≠ 1 → h * D.κ τ h = 0 := by
        intro h hh h1
        have hlt : h < D.k := Finset.mem_range.1 hh
        have : D.κ τ h = 0 := by
          unfold Data.κ
          rw [if_neg h1, if_neg (by omega), if_neg (by omega)]
        rw [this, mul_zero]
      by_cases h1 : 1 ∈ range D.k
      · rw [Finset.sum_eq_single 1 hz (fun h => absurd h1 h)]
        unfold Data.κ
        by_cases ht : τ ∈ D.tops <;> simp [ht]
      · rw [Finset.sum_eq_zero (fun h hh => hz h hh (by rintro rfl; exact h1 hh))]
        exact Nat.zero_le _
    unfold boxes
    calc _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_card_nsmul _ _ _ (fun τ _ => hτ τ)) _
      _ = _ := by simp [mul_comm]
  have := D.card_X 0
  simp [le_div_iff₀', ↓Data.card_X, Data.n]
  exact Real.le_exp_of_log_le (own_le_of_hasLogBound D)


theorem own_card_piPlaces : #D.piPlaces = D.f := by
  classical
  -- every place containing π contains N = π π̄
  have hN : ∀ w : FinPlace D.E, D.π ∈ w.asIdeal → (D.N : NumberField.RingOfIntegers D.E) ∈ w.asIdeal := by
    intro w hw
    rw [← D.π_mul_star]
    exact Ideal.mul_mem_right _ _ hw
  have e := (P.nonempty_infinitePlace_equiv_finPlace D.N_modEq_one (a := D.π) ⟨1, by simp [π_mul_star]⟩).some
  have e2 : { w : FinPlace D.E // D.π ∈ w.asIdeal ∧ (D.N : NumberField.RingOfIntegers D.E) ∈ w.asIdeal } ≃ { w : FinPlace D.E // w ∈ D.piPlaces } :=
    Equiv.subtypeEquivRight (fun w => by rw [D.mem_piPlaces]; exact ⟨fun h => h.1, fun h => ⟨h, hN w h⟩⟩)
  have h1 : Nat.card (P.Φ D.s) = Nat.card { w : FinPlace D.E // w ∈ D.piPlaces } :=
    Nat.card_congr (e.trans e2)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe] at h1
  rw [← h1]



theorem own_span_short_ramifiedColumns :
    span ℂ {φ : D.ramifiedColumns | IsShort (Real.exp D.budget) φ.1.1} = ⊤ := by
  set T := D.ramifyingOp Finset.univ with hT
  have hall := bq8_span_short_all D
  -- a short column maps to a short ramified column
  have hmap : ∀ φ : SubmoduleElem D.Column, IsShort (Real.exp D.budget / 4 ^ D.f) φ.1 →
      IsShort (Real.exp D.budget) (T φ).1 := by
    intro φ hφ
    have h := (own_ramifyingOp_finrank_comap_and_short D Finset.univ ⊥).2 _ φ hφ
    have hc : (#(Finset.univ : Finset D.piPlaces)) = D.f := by
      rw [Finset.card_univ, Fintype.card_coe]; exact own_card_piPlaces D
    rw [hc] at h
    have e : (4 : ℝ) ^ D.f * (Real.exp D.budget / 4 ^ D.f) = Real.exp D.budget := by
      field_simp
    rwa [e] at h
  rw [eq_top_iff]
  rintro ⟨x, v, rfl⟩ -
  -- x = T v ; write v as a combination of short columns
  have hv : v ∈ span ℂ {φ : SubmoduleElem D.Column | IsShort (Real.exp D.budget / 4 ^ D.f) φ.1} := by
    rw [hall]; trivial
  have key : ∀ y ∈ span ℂ {φ : SubmoduleElem D.Column | IsShort (Real.exp D.budget / 4 ^ D.f) φ.1},
      (⟨T y, y, rfl⟩ : D.ramifiedColumns) ∈
        span ℂ {φ : D.ramifiedColumns | IsShort (Real.exp D.budget) φ.1.1} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (hmap y hy)
    | zero => 
      have : (⟨T 0, 0, rfl⟩ : D.ramifiedColumns) = 0 := Subtype.ext (map_zero T)
      rw [this]; exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      have : (⟨T (y + z), y + z, rfl⟩ : D.ramifiedColumns) = ⟨T y, y, rfl⟩ + ⟨T z, z, rfl⟩ :=
        Subtype.ext (map_add T y z)
      rw [this]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      have : (⟨T (c • y), c • y, rfl⟩ : D.ramifiedColumns) = c • ⟨T y, y, rfl⟩ :=
        Subtype.ext (map_smul T c y)
      rw [this]; exact Submodule.smul_mem _ _ hy
  exact key v hv

end ColumnsSection

section TriSection
open scoped ComplexOrder
open Matrix

theorem own_sqrt_weylNormSq_sum_le {T n : Type} [Fintype T] [Fintype n] {κ : T → ℕ → ℕ} (σ : ℂ ≃+* ℂ)
    {α : Type*} (s : Finset α) (f : α → WeylIndex n κ → ℂ) :
    √(weylNormSq (σ ∘ ∑ a ∈ s, f a)) ≤ ∑ a ∈ s, √(weylNormSq (σ ∘ f a)) := by
  classical
  let M : Matrix (WeylIndex n κ) (WeylIndex n κ) ℂ := weylGramOver
  have hM : M.PosDef := weylGram_posDef
  let inst1 : SeminormedAddCommGroup (WeylIndex n κ → ℂ) := M.toSeminormedAddCommGroup hM.posSemidef
  have hnorm : ∀ x : WeylIndex n κ → ℂ, @Norm.norm _ inst1.toNorm x = √(weylNormSq x) := by
    intro x
    show √(RCLike.re ((M *ᵥ x) ⬝ᵥ star x)) = _
    unfold weylNormSq
    rw [dotProduct_comm]
    rfl
  have hsum : σ ∘ ∑ a ∈ s, f a = ∑ a ∈ s, σ ∘ f a := by
    funext i; simp [Finset.sum_apply, map_sum]
  rw [hsum, ← hnorm]
  simp only [← hnorm]
  exact @norm_sum_le _ _ inst1 _ _

end TriSection

section NormSection
open Nat Fint Fintype Function PolyRep Ideal LValueData Matrix MvPolynomial AuxPair LevelPlaces HasFiniteType

theorem bq8_classSum_le {G : Type*} [Group G] {Γ K : Subgroup G} [TopologicalSpace G]
    [HasFiniteType Γ K] {f : G → ℝ} {M : ℝ} (h : ∀ g, √(f g) ≤ M) :
    classSum Γ K f ≤ Nat.card (DoubleCosets Γ K) * M ^ 2 := by
  have hM : 0 ≤ M := (Real.sqrt_nonneg _).trans (h 1)
  have hf : ∀ g, f g ≤ M ^ 2 := fun g => (Real.sqrt_le_iff.1 (h g)).2
  have : Finite (DoubleCosets Γ K) := HasFiniteType.finite_classes
  have : Fintype (DoubleCosets Γ K) := Fintype.ofFinite _
  unfold classSum
  rw [finsum_eq_sum_of_fintype]
  have hterm : ∀ c : DoubleCosets Γ K,
      ((Nat.card (classAut Γ K c.out) : ℚ)⁻¹ • f c.out) ≤ M ^ 2 := by
    intro c
    have h1 : ((Nat.card (classAut Γ K c.out) : ℚ)⁻¹) ≤ 1 := by
      have : (1 : ℚ) ≤ Nat.card (classAut Γ K c.out) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 Nat.card_pos.ne'
      exact inv_le_one_of_one_le₀ this
    rw [Rat.smul_def]
    have h2 : (((Nat.card (classAut Γ K c.out) : ℚ)⁻¹ : ℚ) : ℝ) ≤ 1 := by exact_mod_cast h1
    have h3 : 0 ≤ (((Nat.card (classAut Γ K c.out) : ℚ)⁻¹ : ℚ) : ℝ) := by positivity
    calc _ ≤ (((Nat.card (classAut Γ K c.out) : ℚ)⁻¹ : ℚ) : ℝ) * M ^ 2 :=
          mul_le_mul_of_nonneg_left (hf _) h3
      _ ≤ 1 * M ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg M)
      _ = M ^ 2 := one_mul _
  calc _ ≤ ∑ _c : DoubleCosets Γ K, M ^ 2 := Finset.sum_le_sum (fun c _ => hterm c)
    _ = _ := by simp [Nat.card_eq_fintype_card]

theorem bq8_coeff_le_one {G : Type*} [Group G] [Fintype G] [DecidableEq G] {e : MonoidAlgebra ℂ G} (he : IsCentralProj e) (t : G) :
    ‖e.coeff t‖ ≤ 1 := by
  have h := he.sum_norm_conv_le (MonoidHom.id G) (Pi.single 1 (1 : ℂ) : G → ℂ)
  have hin : ∀ s : G, ∑ t' : G, e.coeff t' • (Pi.single 1 (1 : ℂ) : G → ℂ) ((MonoidHom.id G t')⁻¹ * s) = e.coeff s := by
    intro s
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb
      have : ((MonoidHom.id G b)⁻¹ * s) ≠ 1 := by
        intro h1
        apply hb
        simpa using (inv_mul_eq_one.1 h1)
      rw [Pi.single_eq_of_ne this, smul_zero]
    · intro h; exact absurd (Finset.mem_univ s) h
  simp only [hin] at h
  have hone : ∑ s : G, ‖(Pi.single 1 (1 : ℂ) : G → ℂ) s‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (1 : G)]
    · simp
    · intro b _ hb; rw [Pi.single_eq_of_ne hb]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hone] at h
  have := (Finset.single_le_sum (f := fun s => ‖e.coeff s‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ t)).trans h
  by_contra hc
  rw [not_le] at hc
  nlinarith [norm_nonneg (e.coeff t)]

theorem own_card_GL_dvd_chosenGroupOrder {P} {D : Data P} {n : Type} [Fintype n]
    (h : Fintype.card n ≤ D.r * D.t) :
    Nat.card (∀ x, GL n (ResField (D.chosen x))) ∣ D.chosenGroupOrder := by
  classical
  -- an embedding of n into Fin (r t)
  have hemb : Nonempty (n ↪ Fin (D.r * D.t)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let u : n ↪ Fin (D.r * D.t) := hemb.some
  let F : (∀ x, GL n (ResField (D.chosen x))) →* (∀ x, GL (Fin (D.r * D.t)) (ResField (D.chosen x))) :=
    MonoidHom.piMap (fun x => (extendGL u : GL n (ResField (D.chosen x)) →* _))
  have hinj : Function.Injective F := by
    intro a b hab
    funext x
    have hx : extendGL u (a x) = extendGL u (b x) := congrFun hab x
    apply Units.ext
    have h1 := (extendGL_spec u (a x)).1
    have h2 := (extendGL_spec u (b x)).1
    rw [← h1, ← h2, hx]
  exact Subgroup.card_dvd_of_injective F hinj

theorem own_normSqAt_goodProjTranslate_le {P} {D : Data P} {σ : ℂ ≃+* ℂ} {z s B} (h : ∀ g,
  weylNormSq (σ ∘ (D.ι .one z).1 g)
  ≤ exp B) : (D.iotaAtLevel .one (D.goodProjTranslate s z).1).normSqAt σ ≤ exp (D.x ^ 99 + B) := by
  classical
  have hk : ∀ t, ‖σ (D.e₀.coeff t)‖ ≤ 1 := fun t => by
    have := bq8_coeff_le_one (D.isCentralProj_e₀.map σ) t
    simpa using this
  have hGpos : (0 : ℝ) < Nat.card D.G := by exact_mod_cast Nat.card_pos
  have hpt : ∀ g, √(weylNormSq (σ ∘ ((D.ι .one (D.goodProjTranslate s z).1).1 g))) ≤
      (Nat.card D.G : ℝ) ^ 2 * exp (B / 2) := by
    intro g
    erw [iota_goodProjTranslate_apply]
    have hterm : ∀ t : D.G, √(weylNormSq (σ ∘ ((↑(Nat.card D.G) * D.e₀.coeff t : ℂ) •
        ((D.ι .one z).1 (g * ↑(groupLift TameChar.one (t * s))))))) ≤ (Nat.card D.G : ℝ) * exp (B / 2) := by
      intro t
      rw [own_weylNormSq_comp_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      have hc : ‖σ (↑(Nat.card D.G) * D.e₀.coeff t : ℂ)‖ ≤ (Nat.card D.G : ℝ) := by
        rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
        calc (Nat.card D.G : ℝ) * ‖σ (D.e₀.coeff t)‖ ≤ (Nat.card D.G : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (hk t) hGpos.le
          _ = _ := mul_one _
      have hv : √(weylNormSq (σ ∘ ((D.ι .one z).1 (g * ↑(groupLift TameChar.one (t * s)))))) ≤ exp (B / 2) := by
        rw [← Real.sqrt_sq (Real.exp_pos (B / 2)).le, ← Real.exp_nat_mul]
        apply Real.sqrt_le_sqrt
        convert h _ using 2
        push_cast; ring_nf
      exact mul_le_mul hc hv (Real.sqrt_nonneg _) hGpos.le
    calc _ ≤ ∑ t : D.G, √(weylNormSq (σ ∘ ((↑(Nat.card D.G) * D.e₀.coeff t : ℂ) •
          ((D.ι .one z).1 (g * ↑(groupLift TameChar.one (t * s))))))) :=
          own_sqrt_weylNormSq_sum_le σ Finset.univ _
      _ ≤ ∑ _t : D.G, (Nat.card D.G : ℝ) * exp (B / 2) := Finset.sum_le_sum (fun t _ => hterm t)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]; ring
  unfold LevelPlaces.LevelForm.normSqAt
  refine (bq8_classSum_le (M := (Nat.card D.G : ℝ) ^ 2 * exp (B / 2)) hpt).trans ?_
  have hcls : (Nat.card (DoubleCosets stdRatPoints (levelOf (D.levelPlaces TameChar.one).placeAt
      (lastResLevel TameChar.one))) : ℝ) ≤ exp (D.x ^ 30) :=
    D.card_stdClasses_le_exp (principalLevel_le_levelOf (·.rec (mul_mem_right _ _ ·.2.2.1) nofun)) (D.card_Y_le .refl)
  have hGle : (Nat.card D.G : ℝ) ≤ (D.chosenGroupOrder : ℝ) := by
    exact_mod_cast Nat.le_of_dvd Fin.pos' (own_card_GL_dvd_chosenGroupOrder (own_nat_le_of_hasLogBound D))
  trace_state
  have hX : 4 ≤ D.logX := by grind [D.scale]
  have hx3 : (4 : ℝ) ≤ D.x := by
    have := Real.add_one_le_exp D.logX
    show (4 : ℝ) ≤ Real.exp D.logX
    linarith
  have hlogcgo : Real.log (D.chosenGroupOrder : ℝ) ≤ D.x ^ 32 := by
    have h1 : |Real.log (D.chosenGroupOrder : ℝ)| ≤ Real.exp (32 * D.logX) := own_out_upper (D := D)
    have h2 : Real.exp (32 * D.logX) = D.x ^ 32 := by
      show Real.exp (32 * D.logX) = (Real.exp D.logX) ^ 32
      rw [← Real.exp_nat_mul]; norm_num
    exact (le_abs_self _).trans (h1.trans h2.le)
  have hcgo : (0 : ℝ) < D.chosenGroupOrder := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hnum : exp (D.x ^ 30) * (D.chosenGroupOrder : ℝ) ^ 4 ≤ exp (D.x ^ 99) := by
    have h1 : (D.chosenGroupOrder : ℝ) ^ 4 ≤ exp (4 * D.x ^ 32) := by
      calc (D.chosenGroupOrder : ℝ) ^ 4 = exp (Real.log (D.chosenGroupOrder : ℝ)) ^ 4 := by
            rw [Real.exp_log hcgo]
        _ = exp (4 * Real.log (D.chosenGroupOrder : ℝ)) := by
            rw [← Real.exp_nat_mul]; norm_num
        _ ≤ exp (4 * D.x ^ 32) := Real.exp_le_exp.2 (by linarith)
    have h2 : D.x ^ 30 + 4 * D.x ^ 32 ≤ D.x ^ 99 := by
      have hx0 : (0 : ℝ) < D.x := by linarith
      have a1 : D.x ^ 30 ≤ D.x ^ 32 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have a2 : D.x ^ 34 ≤ D.x ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have a3 : D.x ^ 34 = D.x ^ 32 * D.x ^ 2 := by ring
      have a4 : (16 : ℝ) ≤ D.x ^ 2 := by nlinarith
      have a5 : 0 ≤ D.x ^ 32 := by positivity
      nlinarith
    calc exp (D.x ^ 30) * (D.chosenGroupOrder : ℝ) ^ 4 ≤ exp (D.x ^ 30) * exp (4 * D.x ^ 32) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = exp (D.x ^ 30 + 4 * D.x ^ 32) := (Real.exp_add _ _).symm
      _ ≤ exp (D.x ^ 99) := Real.exp_le_exp.2 h2
  have hG4 : (Nat.card D.G : ℝ) ^ 4 ≤ (D.chosenGroupOrder : ℝ) ^ 4 := pow_le_pow_left₀ hGpos.le hGle 4
  calc _ ≤ exp (D.x ^ 30) * (((Nat.card D.G : ℝ) ^ 2 * exp (B / 2)) ^ 2) :=
        mul_le_mul_of_nonneg_right hcls (sq_nonneg _)
    _ = (exp (D.x ^ 30) * (Nat.card D.G : ℝ) ^ 4) * exp B := by
        have : exp (B / 2) ^ 2 = exp B := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        calc exp (D.x ^ 30) * (((Nat.card D.G : ℝ) ^ 2 * exp (B / 2)) ^ 2)
            = exp (D.x ^ 30) * ((Nat.card D.G : ℝ) ^ 4 * exp (B / 2) ^ 2) := by ring
          _ = _ := by rw [this]; ring
    _ ≤ (exp (D.x ^ 30) * (D.chosenGroupOrder : ℝ) ^ 4) * exp B := by
        gcongr
    _ ≤ exp (D.x ^ 99) * exp B := mul_le_mul_of_nonneg_right hnum (Real.exp_pos _).le
    _ = exp (D.x ^ 99 + B) := (Real.exp_add _ _).symm

end NormSection

section DivSection
open Fint Fintype Function PolyRep Ideal LValueData Matrix MvPolynomial AuxPair LevelPlaces HasFiniteType

theorem bq8_IndexDvd_comap {O U V : Type*} [CommRing O] [AddCommGroup U] [Module O U]
    [AddCommGroup V] [Module O V] {M N : Submodule O V} {z : O} {M' N' : Submodule O U}
    (h : IndexDvd M N z) (f : U →ₗ[O] V) (a : M' ≤ M.comap f)
    (b : ∀ x ∈ M', f x ∈ N → x ∈ N') : IndexDvd M' N' z := by
  intro n Φ hΦ
  obtain ⟨m, hm, hmN⟩ := h n (fun k => f (Φ k)) (fun k => a (hΦ k))
  refine ⟨m, hm, fun i => b _ (M'.sum_mem fun k _ => M'.smul_mem _ (hΦ k)) ?_⟩
  simpa only [map_sum, map_smul] using hmN i
theorem bq8_lt_of_hasLogBound {P : Parameters} (D : Data P) {F G l l' : ℝ}
    [D.HasLogUpper F l] [D.HasLogLower G l']
    (e : l < l' := by clear_aux_decl; clear * - D; (repeat clear ‹_›); grind (splits := 99) [D.scale]) :
    F < G := by
  have h1 : |F| ≤ Real.exp l := own_out_upper (D := D)
  have h2 : Real.exp l' ≤ G := own_out_lower (D := D)
  have h3 : Real.exp l < Real.exp l' := Real.exp_lt_exp.2 e
  exact lt_of_le_of_lt (le_abs_self F) (lt_of_le_of_lt h1 (lt_of_lt_of_le h3 h2))

set_option linter.unusedVariables false in
theorem own_exists_indexDvd_Bmu_divisible {P} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {β : ℤ} (hc : β < ite (p ∈ D.nonsplitPrimes) (D.gain p) 0 -
  D.allowedLoss p + 1) : ∃ l : ℕ, l ≤ D.allowedLoss p * finrank ℂ D.Column ∧ ∃ S,
  IndexDvd integralColumns S (p ^ l) ∧ ∀ ϑ Ψ, IsGoodDatum ϑ Ψ → p.Coprime ϑ.levelNorm → ∀ φ
  ∈ S, φ ∈ D.ramifiedColumns → (p : ℂ) ^ (-β) • Bμ ϑ Ψ φ ∈ integralFormsAt ⊤ 1 := by
  have k {ϑ Ψ φ} {c : ℝ} (h : GaugeLe 1 (p ^ c) (D.Bμ ϑ Ψ φ)) (e : c ≤ -β := by linarith) :
      (p : ℂ) ^ (-β) • Bμ ϑ Ψ φ ∈ integralFormsAt ⊤ 1 := ⟨⟨⟩, fun g ↦ by
    erw [weylGauge_smul]; grw [h g, e] <;> simp [norm_p_eq_inv, rpow_neg, NeZero.one_le, NeZero.ne]⟩
  unfold allowedLoss at *; split_ifs at * with h hN <;> simp [Nat.lt_ceil, hp.1] at h
  · -- case p in nonsplit, small
    have hpx : (p : ℝ) < D.x₁ := h.1
    have h' : D.IsSmallNonsplit p := h
    have hpup : D.HasLogUpper (p : ℝ) _ := D.hasLogUpper_of_le_of_nonneg hpx.le
    have hloss1 : 1 ≤ D.loss p := by
      have h1 : (1 : ℝ) ≤ D.f * D.logB ^ 2 * (D.a / p) := own_le_of_hasLogBound D (F := 1)
      have h2 : (1 : ℝ) ≤ D.m := by exact_mod_cast (own_nat_le_of_hasLogBound D (A := 1) (B := D.m))
      have h3 : (1 : ℝ) ≤ ite (D.IsShortPrime p) (D.m : ℝ) 1 := by split_ifs <;> linarith
      have h4 : 0 ≤ (D.f : ℝ) * D.logB ^ 2 * (D.a / p) := by linarith
      have e1 : D.loss p = (D.f : ℝ) * D.logB ^ 2 * (D.a / p) * ite (D.IsShortPrime p) (D.m : ℝ) 1 := by
        unfold Data.loss
        by_cases hsp : D.IsShortPrime p <;> simp [hsp] <;> ring
      rw [e1]
      calc (1 : ℝ) ≤ D.f * D.logB ^ 2 * (D.a / p) := h1
        _ = D.f * D.logB ^ 2 * (D.a / p) * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 h4
    by_cases hs : D.IsServed p
    · obtain ⟨Λ, hΛ⟩ := D.exists_isMarked hpx hs
      obtain ⟨-, l, hl, hIdx⟩ := hΛ.hasType_prod_markOperator_pow
      refine ⟨l, hl, _, hIdx, fun ϑ Ψ G Q φ e _ => ?_⟩
      obtain ⟨_, ⟨u, U, rfl⟩, _, ⟨v, V, rfl⟩, rfl⟩ := Submodule.mem_sup.1 e
      have hA := k (c := 2 * D.loss p - D.gain p) (G.gaugeLe_Bmu_of_isMarked Q U hΛ) (by linarith)
      have hB := k (c := D.loss p - D.gain p) (G.gaugeLe_pow_jetCeil_smul Q V h') (by linarith)
      have hsum := add_mem hA hB
      rw [← smul_add, ← map_add] at hsum
      exact hsum
    · have hcol := mul_collisionSum_le_loss h' hs
      refine ⟨0, by simpa using (by positivity : (0 : ℝ) ≤ 3 * D.loss p * finrank ℂ D.Column), integralColumns,
        own_IndexDvd_of_le le_rfl, fun ϑ Ψ G Q φ c _ => ?_⟩
      exact k (c := D.m * D.collisionSum p ∅ + D.loss p - D.gain p) (G.gaugeLe_collisionSum Q c h') (by linarith)
  · -- case p = N
    subst hN
    have hmfb : (1 : ℝ) ≤ D.m * D.f * D.b := own_le_of_hasLogBound D (F := 1)
    have hl : IsSplitLevel D.nonInducedPlaces D.N := D.isSplitLevel_nonInducedPlaces
    obtain ⟨e, he, hI⟩ := D.exists_indexDvd_fourierOp_pow
    have hf : (3 * (D.m : ℝ) * D.f * D.b : ℝ) ≤ -β := by
      linarith
    refine ⟨e, he, Submodule.comap (D.Column.subtype.restrictScalars embValRing)
      ((integralFormsAt D.Column (D.diagPointN 0)).comap
        ((IsSplitLevel.fourierOp (D.nonInducedRep 0) ^ (D.ϱ + 1)).restrictScalars _)), ?_, ?_⟩
    · exact bq8_IndexDvd_comap hI _ le_rfl (fun x _ hx => hx)
    · intro ϑ Ψ G Q φ hφ hr
      exact k (c := 3 * (D.m : ℝ) * D.f * D.b) (D.gaugeLe_Bmu_at_N _ G hr hφ) hf
  · -- case: allowedLoss = 0
    have hβ : β ≤ 0 := by
      have : (β : ℝ) < 1 := by linarith
      have : β < 1 := by exact_mod_cast this
      omega
    refine ⟨0, by simp, integralColumns, own_IndexDvd_of_le le_rfl, fun ϑ Ψ G Q φ c _ => ?_⟩
    have hpd : p ≠ P.d := by
      rintro rfl
      have := h (bq8_lt_of_hasLogBound D (F := (P.d : ℝ)) (G := D.x₁))
      simp [chiK] at this
    have hc0 : (0 : ℝ) ≤ -β := by exact_mod_cast (by omega : 0 ≤ -β)
    refine k (c := 0) ?_ hc0
    rw [Real.rpow_zero]
    exact G.gaugeLe_one Q c hN hpd

end DivSection

end RHClosure

example : (type_of% @RHClosure.own_exists_indexDvd_Bmu_divisible) = (type_of% @Data.exists_indexDvd_Bmu_divisible) := rfl
example : (type_of% @RHClosure.own_normSqAt_goodProjTranslate_le) = (type_of% @Data.normSqAt_goodProjTranslate_le) := rfl
example : (type_of% @RHClosure.own_card_GL_dvd_chosenGroupOrder) = (type_of% @Data.card_GL_dvd_chosenGroupOrder) := rfl
example : (type_of% @RHClosure.own_sqrt_weylNormSq_sum_le.{0}) = (type_of% @sqrt_weylNormSq_sum_le.{0}) := rfl
example : (type_of% @RHClosure.own_card_piPlaces) = (type_of% @Data.card_piPlaces) := rfl
example : (type_of% @RHClosure.own_IsShort_sub_translate) = (type_of% @IsShort.sub_translate) := rfl
example : (type_of% @RHClosure.own_span_short_ramifiedColumns) = (type_of% @Data.span_short_ramifiedColumns) := rfl
example : (type_of% @RHClosure.own_ramifyingOp_finrank_comap_and_short) = (type_of% @Data.ramifyingOp_finrank_comap_and_short) := rfl

assert_avoids RHClosure.own_IsShort_sub_translate : IsShort.sub_translate
assert_avoids RHClosure.own_sqrt_weylNormSq_sum_le : sqrt_weylNormSq_sum_le
assert_avoids RHClosure.own_card_GL_dvd_chosenGroupOrder : Data.card_GL_dvd_chosenGroupOrder
assert_avoids RHClosure.own_card_piPlaces : Data.card_piPlaces
assert_avoids RHClosure.own_ramifyingOp_finrank_comap_and_short : Data.ramifyingOp_finrank_comap_and_short IsShort.sub_translate Data.card_piPlaces
assert_avoids RHClosure.own_span_short_ramifiedColumns : Data.span_short_ramifiedColumns Data.ramifyingOp_finrank_comap_and_short IsShort.sub_translate Data.card_piPlaces Data.sum_height_mul_kappa_le
assert_avoids RHClosure.own_normSqAt_goodProjTranslate_le : Data.normSqAt_goodProjTranslate_le classSum_le_card_mul_sq Data.card_GL_dvd_chosenGroupOrder sqrt_weylNormSq_sum_le
assert_avoids RHClosure.own_exists_indexDvd_Bmu_divisible : Data.exists_indexDvd_Bmu_divisible

audit_external RHClosure.own_IsShort_sub_translate
audit_external RHClosure.own_sqrt_weylNormSq_sum_le
audit_external RHClosure.own_card_GL_dvd_chosenGroupOrder
audit_external RHClosure.own_card_piPlaces
audit_external RHClosure.own_ramifyingOp_finrank_comap_and_short
audit_external RHClosure.own_span_short_ramifiedColumns
audit_external RHClosure.own_normSqAt_goodProjTranslate_le
audit_external RHClosure.own_exists_indexDvd_Bmu_divisible

#print axioms RHClosure.own_IsShort_sub_translate
#print axioms RHClosure.own_sqrt_weylNormSq_sum_le
#print axioms RHClosure.own_card_GL_dvd_chosenGroupOrder
#print axioms RHClosure.own_card_piPlaces
#print axioms RHClosure.own_ramifyingOp_finrank_comap_and_short
#print axioms RHClosure.own_span_short_ramifiedColumns
#print axioms RHClosure.own_normSqAt_goodProjTranslate_le
#print axioms RHClosure.own_exists_indexDvd_Bmu_divisible
