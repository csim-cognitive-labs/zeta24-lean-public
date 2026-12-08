import Bridge.StepAK
import New.Heights.OneDeterminant
import New.Endgame.ShortAndEnough

/-!
# E515 (BP1) : `enough_forms` (Théorème B) et ses entrées élémentaires, par notre propre dérivation

Définitions externes utilisées : `IsSpread`, `Data` et ses champs (`rows`, `Column`, `projectedPoincare`, ...).
Aucun théorème de `exists_few_translates`, `exists_extend_basis_of_span_eq_top`, `inner_sum_sum_eq_card_mul`
n'est appelé. Pour `enough_forms`, restent externes : `Data.ramifiedColumns_fill_rows`, `Data.finrank_rows_ne_zero`,
`Data.lt_of_hasLogBound`, `Data.columnCoords` (nontrivialité).

Route de `exists_few_translates` : potentiel ψ(F) = 5 dim W log(1 + dim(W/F)/(dim W · η)) ; invariant
`#t dim V + ψ(T t) ≤ C` ; récurrence forte sur la codimension de `T t` ; si `T t` est trop petit, l'espace est
« étalé » : un `s` fait croître `T t` d'au moins `dim V (a/(2d) − η)` dimensions (formule du quotient
`bp1_quot_sup_range`), `log x ≤ log y + (x−y)/y` donne la baisse de ψ d'au moins `dim V`.
-/

attribute [-instance] complexPlace instSecondCountableTopologyComplex_lib instContinuousAddComplex_lib
  instValuativeArcComplex
attribute [-instance] IsAICLocal.toIsDomain instIsAICLocal instIsAICOfIsAlgClosed
attribute [-instance] instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_lib

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm

namespace RHClosure

theorem bp1_quot_sup_range {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ V] [Module.Finite ℂ W] (B : V →ₗ[ℂ] W) (F : Submodule ℂ W) :
    finrank ℂ (W ⧸ (F ⊔ LinearMap.range B)) + finrank ℂ V
      = finrank ℂ (W ⧸ F) + finrank ℂ ↥(Submodule.comap B F) := by
  have h1 : finrank ℂ ((W ⧸ F) ⧸ (LinearMap.range B).map F.mkQ) = finrank ℂ (W ⧸ (F ⊔ LinearMap.range B)) :=
    (Submodule.quotientQuotientEquivQuotientSup F (LinearMap.range B)).finrank_eq
  have h2 := Submodule.finrank_quotient_add_finrank ((LinearMap.range B).map F.mkQ)
  have h3 : (LinearMap.range B).map F.mkQ = LinearMap.range (F.mkQ ∘ₗ B) := (LinearMap.range_comp _ _).symm
  have h4 := LinearMap.finrank_range_add_finrank_ker (F.mkQ ∘ₗ B)
  have h5 : LinearMap.ker (F.mkQ ∘ₗ B) = Submodule.comap B F := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have h6 : finrank ℂ ↥(LinearMap.ker (F.mkQ ∘ₗ B)) = finrank ℂ ↥(Submodule.comap B F) :=
    (LinearEquiv.ofEq _ _ h5).finrank_eq
  rw [h3] at h1 h2
  simp only [SubmoduleElem] at *
  omega

/-- log inequality in the form used for the potential decrease. -/
theorem bp1_log_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log x ≤ Real.log y + (x - y) / y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have : x / y - 1 = (x - y) / y := by field_simp
  linarith


variable {Θ V W : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [Module.Finite ℂ V] [Module.Finite ℂ W] in
theorem own_exists_few_translates {B : Θ → V →ₗ[ℂ] W} {η} (hη : 0 < η) (h : IsSpread B η) [Nontrivial V] :
    ∃ t, #t * finrank ℂ V ≤ 5 * finrank ℂ W * Real.log (1 + η⁻¹) ∧
    (1 - 4 * η) * finrank ℂ W ≤ finrank ℂ ↥(⨆ s ∈ t, (B s).range) := by
  classical
  -- notation
  set d : ℝ := (finrank ℂ W : ℝ) with hd
  set v : ℝ := (finrank ℂ V : ℝ) with hv
  have hvpos : 0 < v := by
    have : 0 < finrank ℂ V := Module.finrank_pos
    simp only [hv]; exact_mod_cast this
  let T (t : Finset Θ) : Submodule ℂ W := ⨆ s ∈ t, (B s).range
  let ψ (F : Submodule ℂ W) : ℝ := 5 * d * Real.log (1 + (finrank ℂ (W ⧸ F) : ℝ) / d / η)
  let C : ℝ := 5 * d * Real.log (1 + η⁻¹)
  have hlogpos : 0 < Real.log (1 + η⁻¹) := Real.log_pos (by have := inv_pos.2 hη; linarith)
  by_cases hd0 : finrank ℂ W = 0
  · have hd' : d = 0 := by simp only [hd, hd0]; simp
    refine ⟨∅, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
      rw [hd']; simp
    · rw [hd', mul_zero]; positivity
  have hdpos : 0 < d := by
    have : 0 < finrank ℂ W := Nat.pos_of_ne_zero hd0
    simp only [hd]; exact_mod_cast this
  -- potential is nonnegative
  have hψ0 : ∀ F, 0 ≤ ψ F := fun F => by
    have : (0:ℝ) ≤ (finrank ℂ (W ⧸ F) : ℝ) / d / η := by positivity
    have := Real.log_nonneg (show (1:ℝ) ≤ 1 + (finrank ℂ (W ⧸ F) : ℝ) / d / η by linarith)
    positivity
  -- the invariant
  let P (t : Finset Θ) : Prop := (#t : ℝ) * v + ψ (T t) ≤ C
  have hP0 : P ∅ := by
    have hT : T ∅ = ⊥ := by simp [T]
    have hq : finrank ℂ (W ⧸ (⊥ : Submodule ℂ W)) = finrank ℂ W := by
      have := Submodule.finrank_quotient_add_finrank (⊥ : Submodule ℂ W)
      simp at this; exact this
    have hψ : ψ ⊥ = C := by
      simp only [ψ, C, hq, ← hd]
      rw [div_self hdpos.ne', one_div]
    show ((#(∅ : Finset Θ) : ℕ) : ℝ) * v + ψ (T ∅) ≤ C
    rw [hT, hψ]; simp
  -- main step by strong induction on the codimension of T t
  have key : ∀ k : ℕ, ∀ t : Finset Θ, P t → finrank ℂ W - finrank ℂ (T t) = k →
      ∃ t, #t * finrank ℂ V ≤ 5 * finrank ℂ W * Real.log (1 + η⁻¹) ∧
      (1 - 4 * η) * finrank ℂ W ≤ finrank ℂ ↥(⨆ s ∈ t, (B s).range) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro t ht hk
      have hfinal : (#t : ℝ) * v ≤ C := by have := hψ0 (T t); unfold P at ht; linarith
      by_cases hdone : (1 - 4 * η) * d ≤ (finrank ℂ ↥(T t) : ℝ)
      · exact ⟨t, by simpa [hv, hd, C] using hfinal, by simpa [hd] using hdone⟩
      · rw [not_le] at hdone
        set F := T t with hF
        obtain ⟨s, hs⟩ := h F
        -- bookkeeping in ℝ
        have hq : (finrank ℂ (W ⧸ F) : ℝ) + (finrank ℂ F : ℝ) = d := by
          have := Submodule.finrank_quotient_add_finrank F
          simp only [hd]; exact_mod_cast this
        set a : ℝ := (finrank ℂ (W ⧸ F) : ℝ) with ha
        set f : ℝ := (finrank ℂ ↥F : ℝ) with hf
        have hφ : (finrank ℂ ↥F : ℝ) / (finrank ℂ W : ℝ) = f / d := rfl
        have hbig : 4 * η * d < a := by nlinarith
        have hgain := bp1_quot_sup_range (B s) F
        set a' : ℝ := (finrank ℂ (W ⧸ (F ⊔ LinearMap.range (B s))) : ℝ) with ha'
        set m : ℝ := (finrank ℂ ↥(Submodule.comap (B s) F) : ℝ) with hm
        have hgainR : a' + v = a + m := by
          simp only [ha', ha, hm, hv]; exact_mod_cast hgain
        have hs' : m ≤ ((1 + f / d) / 2 + η) * v := hs
        -- a' ≤ a - v (a/(2d) - η)
        have hfd : f / d = 1 - a / d := by
          field_simp; linarith
        have ha'le : a' ≤ a - v * (a - 2 * d * η) / (2 * d) := by
          have : m ≤ ((1 + (1 - a / d)) / 2 + η) * v := by rw [hfd] at hs'; exact hs'
          have e : ((1 + (1 - a / d)) / 2 + η) * v = v - v * (a - 2 * d * η) / (2 * d) := by
            field_simp; ring
          linarith
        have hdec : v * (a - 2 * d * η) / (2 * d) > 0 := by
          apply div_pos (mul_pos hvpos (by nlinarith)) (by positivity)
        -- new set
        have ha'nonneg : 0 ≤ a' := by simp only [ha']; positivity
        have hψdec : ψ (F ⊔ LinearMap.range (B s)) ≤ ψ F - v := by
          simp only [ψ, ← ha, ← ha']
          have hx : 0 < 1 + a' / d / η := by positivity
          have hy : 0 < 1 + a / d / η := by have : 0 ≤ a := by simp only [ha]; positivity
                                            positivity
          have hl := bp1_log_step hx hy
          have e1 : (1 + a' / d / η) - (1 + a / d / η) = (a' - a) / (d * η) := by
            field_simp; ring
          have e2 : 1 + a / d / η = (d * η + a) / (d * η) := by field_simp
          have hden : 0 < d * η + a := by have : 0 ≤ a := by simp only [ha]; positivity
                                          positivity
          have e3 : ((1 + a' / d / η) - (1 + a / d / η)) / (1 + a / d / η) = (a' - a) / (d * η + a) := by
            rw [e1, e2]; field_simp
          rw [e3] at hl
          have hle : (a' - a) / (d * η + a) ≤ - (v * (a - 2 * d * η) / (2 * d)) / (d * η + a) := by
            apply div_le_div_of_nonneg_right _ hden.le; linarith
          have hneed : v ≤ 5 * d * ((v * (a - 2 * d * η) / (2 * d)) / (d * η + a)) := by
            rw [← mul_div_assoc, le_div_iff₀ hden]
            have : 5 * d * (v * (a - 2 * d * η) / (2 * d)) = 5 / 2 * v * (a - 2 * d * η) := by
              field_simp
            rw [this]; nlinarith [mul_pos hvpos (sub_pos.2 hbig)]
          have hneg : - (v * (a - 2 * d * η) / (2 * d)) / (d * η + a)
              = - ((v * (a - 2 * d * η) / (2 * d)) / (d * η + a)) := by ring
          rw [hneg] at hle
          have h5 := mul_le_mul_of_nonneg_left (hl.trans (add_le_add_right hle (Real.log (1 + a / d / η)))) (by positivity : (0:ℝ) ≤ 5 * d)
          linarith
        have hcardle : (#(insert s t) : ℝ) ≤ #t + 1 := by exact_mod_cast card_insert_le s t
        have hTins : T (insert s t) = F ⊔ LinearMap.range (B s) := by
          simp only [T, Finset.iSup_insert, hF]; exact sup_comm _ _
        have hP' : P (insert s t) := by
          simp only [P]; rw [hTins]
          unfold P at ht
          have := mul_le_mul_of_nonneg_right hcardle hvpos.le
          linarith
        have hlt : finrank ℂ W - finrank ℂ (T (insert s t)) < k := by
          rw [hTins]
          have e := Submodule.finrank_quotient_add_finrank (F ⊔ LinearMap.range (B s))
          have e0 := Submodule.finrank_quotient_add_finrank F
          have hlt' : finrank ℂ (W ⧸ (F ⊔ LinearMap.range (B s))) < finrank ℂ (W ⧸ F) := by
            have : a' < a := by linarith
            simp only [ha, ha'] at this; exact_mod_cast this
          simp only [SubmoduleElem] at *
          omega
        exact ih _ hlt (insert s t) hP' rfl
  exact key _ ∅ hP0 rfl


theorem own_exists_extend_basis_of_span_eq_top {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {n : ℕ} {S : Set V} {y : Fin n → V} (i : LinearIndependent ℂ y) (h : span ℂ S = ⊤) :
    ∃ k z, (∀ a : Fin k, z a ∈ S) ∧ LinearIndependent ℂ (Sum.elim y z) ∧ finrank ℂ V = n + k := by
  classical
  have hy : Function.Injective y := i.injective
  -- a maximal independent set between range y and range y ∪ S
  obtain ⟨b, hbt, hyb, htb, hbi⟩ := exists_linearIndepOn_id_extension (K := ℂ) (s := Set.range y)
    (t := Set.range y ∪ S) i.linearIndepOn_id Set.subset_union_left
  have hspan : span ℂ b = ⊤ := by
    rw [eq_top_iff, ← h, span_le]
    exact fun x hx => htb (Or.inr hx)
  have hbi' : LinearIndependent ℂ (fun x : b => (x : V)) := hbi
  have : Finite b := hbi'.finite_of_isNoetherian
  -- the new vectors
  let D : Set V := b \ Set.range y
  have : Finite D := Finite.Set.subset b Set.sdiff_subset
  let e : Fin (Nat.card D) ≃ D := (Finite.equivFin D).symm
  let z : Fin (Nat.card D) → V := fun a => (e a : V)
  have hzD : ∀ a, z a ∈ D := fun a => (e a).2
  have hzS : ∀ a, z a ∈ S := fun a => by
    have := hbt (hzD a).1
    rcases this with h1 | h1
    · exact absurd h1 (hzD a).2
    · exact h1
  let g : Fin n ⊕ Fin (Nat.card D) → b := Sum.elim (fun a => ⟨y a, hyb ⟨a, rfl⟩⟩)
    (fun a => ⟨z a, (hzD a).1⟩)
  have hg : Function.Injective g := by
    rintro (a | a) (a' | a') hh
    · exact congrArg Sum.inl (hy (congrArg Subtype.val hh))
    · exact absurd ⟨a, congrArg Subtype.val hh⟩ (hzD a').2
    · exact absurd ⟨a', (congrArg Subtype.val hh).symm⟩ (hzD a).2
    · exact congrArg Sum.inr (e.injective (Subtype.ext (show z a = z a' from congrArg (fun x : b => (x : V)) hh)))
  have hw : (Sum.elim y z) = (fun x : b => (x : V)) ∘ g := by
    ext (a | a) <;> rfl
  have hind : LinearIndependent ℂ (Sum.elim y z) := by
    rw [hw]; exact hbi'.comp g hg
  have hrange : Set.range (Sum.elim y z) = b := by
    ext x
    constructor
    · rintro ⟨(a | a), rfl⟩
      · exact hyb ⟨a, rfl⟩
      · exact (hzD a).1
    · intro hx
      by_cases hxy : x ∈ Set.range y
      · obtain ⟨a, rfl⟩ := hxy; exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr (e.symm ⟨x, hx, hxy⟩), by show (e (e.symm ⟨x, hx, hxy⟩) : V) = x; rw [Equiv.apply_symm_apply]⟩
  refine ⟨Nat.card D, z, hzS, hind, ?_⟩
  have hsp : span ℂ (Set.range (Sum.elim y z)) = ⊤ := by rw [hrange]; exact hspan
  have := finrank_eq_card_basis (Basis.mk hind hsp.ge)
  simpa only [Fintype.card_sum, Fintype.card_fin] using this


/-- Énoncé de `inner_sum_sum_eq_card_mul`. -/
theorem own_inner_sum_sum_eq_card_mul {G H : Type _} [Group G] [Fintype G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : G → H} (f : G → ℂ)
    (h : ∀ a b, inner ℂ (u a) (v b) = f (a⁻¹ * b)) :
    inner ℂ (∑ a, u a) (∑ a, v a) = (Fintype.card G : ℂ) * Finset.univ.sum f := by
  have h1 : inner ℂ (∑ a, u a) (∑ a, v a) = ∑ a, ∑ b, inner ℂ (u a) (v b) := by
    rw [_root_.sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [_root_.inner_sum]
  have h2 : ∀ a : G, ∑ b, inner ℂ (u a) (v b) = ∑ c, f c := fun a => by
    simp only [h]
    exact (Equiv.sum_comp (Equiv.mulLeft a⁻¹) f)
  rw [h1, Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem own_enough_forms {P} (D : Data P) : 0 < finrank ℂ D.Column ∧ 0 < D.rowDim ∧
  ∃ t, #t * finrank ℂ D.Column ≤ 5 * D.rowDim * log (1 + D.b ^ 2) ∧ (1 - 4 / D.b ^ 2) * D.rowDim ≤
  finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) := by
  have hnt : Nontrivial D.Column := D.columnCoords.nontrivial
  have hcol : 0 < finrank ℂ D.Column := (Module.finrank_pos_iff (R := ℂ)).2 hnt
  have hrow : 0 < D.rowDim := Nat.pos_of_ne_zero D.finrank_rows_ne_zero
  refine ⟨hcol, hrow, ?_⟩
  have hb2 : (2 : ℝ) < D.b ^ 2 := D.lt_of_hasLogBound
  have hb : (0 : ℝ) < D.b ^ 2 := by linarith
  obtain ⟨t, h1, h2⟩ := own_exists_few_translates (W := D.rows) (inv_pos.2 hb)
    (D.ramifiedColumns_fill_rows D.seesaw.choose)
  -- range of each translate lies in range of the projected Poincare map
  have hrange : ∀ s : D.G, ((D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ
      ((D.seesaw.choose : ℂˣ).1 • D.ramifyingOp .univ)).range) ≤ (D.projectedPoincare s).range := by
    intro s y hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨⟨D.ramifyingOp .univ x, LinearMap.mem_range_self _ x⟩, rfl⟩
  have hmono : finrank ℂ ↥(⨆ s ∈ t, (D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ
      ((D.seesaw.choose : ℂˣ).1 • D.ramifyingOp .univ)).range) ≤
      finrank ℂ ↥(⨆ s ∈ t, (D.projectedPoincare s).range) := by
    set T2 : Submodule ℂ D.rows := ⨆ s ∈ t, (D.projectedPoincare s).range with hT2
    have hle : (⨆ s ∈ t, (D.goodProjTranslate s ∘ₗ D.poincare ∘ₗ
      ((D.seesaw.choose : ℂˣ).1 • D.ramifyingOp .univ)).range : Submodule ℂ D.rows) ≤ T2 :=
      iSup₂_mono fun s _ => hrange s
    have hfin : Module.Finite ℂ ↥T2 := inferInstance
    exact @Submodule.finrank_mono ℂ D.rows _ _ _ _ _ _ hfin hle
  refine ⟨t, ?_, ?_⟩
  · rw [inv_inv] at h1; exact h1
  · have e : (4 : ℝ) / D.b ^ 2 = 4 * (D.b ^ 2)⁻¹ := div_eq_mul_inv _ _
    rw [e]
    exact h2.trans (by exact_mod_cast hmono)

end RHClosure

example : (type_of% @RHClosure.own_exists_few_translates) = (type_of% @exists_few_translates) := rfl
example : (type_of% @RHClosure.own_exists_extend_basis_of_span_eq_top) = (type_of% @exists_extend_basis_of_span_eq_top) := rfl
example : (type_of% @RHClosure.own_inner_sum_sum_eq_card_mul.{0, 0}) = (type_of% @inner_sum_sum_eq_card_mul.{0, 0}) := rfl
example : (type_of% @RHClosure.own_enough_forms) = (type_of% @Data.enough_forms) := rfl

assert_avoids RHClosure.own_exists_few_translates : exists_few_translates
audit_external RHClosure.own_exists_few_translates
#print axioms RHClosure.own_exists_few_translates

assert_avoids RHClosure.own_exists_extend_basis_of_span_eq_top : exists_extend_basis_of_span_eq_top
audit_external RHClosure.own_exists_extend_basis_of_span_eq_top
#print axioms RHClosure.own_exists_extend_basis_of_span_eq_top

assert_avoids RHClosure.own_inner_sum_sum_eq_card_mul : inner_sum_sum_eq_card_mul
audit_external RHClosure.own_inner_sum_sum_eq_card_mul
#print axioms RHClosure.own_inner_sum_sum_eq_card_mul

assert_avoids RHClosure.own_enough_forms : Data.enough_forms exists_few_translates exists_extend_basis_of_span_eq_top
audit_external RHClosure.own_enough_forms
#print axioms RHClosure.own_enough_forms
