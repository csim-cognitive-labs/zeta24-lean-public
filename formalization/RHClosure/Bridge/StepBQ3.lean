import Bridge.StepAK
import New.Seesaw.SeesawTheorem

/-!
# E516 (BQ3) : l'identité de balançoire (seesaw) de Théorème A, par notre dérivation

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E516_LA_LIMITE_LOCALE_COUCHE_4_ET_ASSEMBLAGE_20261205.md`.
`own_seesaw` a l'énoncé de `Data.seesaw` (New/Seesaw/SeesawTheorem.lean:135, paquet externe GRH de Levent Alpöge avec
Claude, Apache 2.0). Entrées redémontrées ici : `own_normUnit_smul`, `own_bind` (calcul des combinaisons admissibles),
`own_lift_pure`, `own_pure_congr` (chaînes tensorielles), `bq3_evaluatedDatum_translate` (équivariance des données
évaluées, par cas de la paire milieu / dernière paire). Les définitions du paquet sont gardées. Les entrées lourdes
restantes sont listées dans le rapport.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option linter.deprecated false
attribute [-instance] complexPlace instSecondCountableTopologyComplex_lib instContinuousAddComplex_lib
  instValuativeArcComplex
attribute [-instance] IsAICLocal.toIsDomain instIsAICLocal instIsAICOfIsAlgClosed

open Finset Function Gf IsTopologicalGroup MeasureTheory MulAction ProbabilityTheory TensorChain

namespace RHClosure
open Data

/-! ### Combinaisons admissibles : multiplication par une unité de normalisation et composition -/

section Comb
open Finsupp

theorem own_normUnit_smul {α : Type*} {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    {v : α → Z} {A : Set α} {n d : ℕ} {p : Prop} {B : ℝ} {z : Z} {C : ℂ} (a : ℂ)
    (hd : d ≠ 0) : IsAdmissibleComb (fun x => C • v x) A n d p B z →
      IsAdmissibleComb v A n 1 p (↑d * B) ((normUnit (a * C / (d : ℂ)) : ℂˣ).1 • a • z) := by
  rintro ⟨r, hr, rfl⟩
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  -- the scalar ε = u·a·C is either d (when a·C ≠ 0) or 0
  obtain ⟨ε, hεd, hε'⟩ : ∃ ε : ℂ, (ε = d ∨ ε = 0) ∧
      ε = ((normUnit (a * C / (d : ℂ)) : ℂˣ) : ℂ) * a * C := by
    by_cases hx : a * C / (d : ℂ) = 0
    · refine ⟨0, Or.inr rfl, ?_⟩
      have h1 : a * C = 0 := by
        rcases div_eq_zero_iff.1 hx with h | h
        · exact h
        · exact absurd h hd0
      have hu : (normUnit (a * C / (d : ℂ)) : ℂˣ) = 1 := by
        rw [hx]; exact normUnit_zero
      rw [mul_assoc, h1, mul_zero]
    · refine ⟨d, Or.inl rfl, ?_⟩
      have hu : ((normUnit (a * C / (d : ℂ)) : ℂˣ) : ℂ) = (a * C / (d : ℂ))⁻¹ := by
        show ((if h : a * C / (d : ℂ) = 0 then 1 else (Units.mk0 _ h)⁻¹ : ℂˣ) : ℂ) = _
        rw [dif_neg hx]; rfl
      rw [hu, mul_assoc]
      have h2 : a * C ≠ 0 := fun h => by rw [h, zero_div] at hx; exact hx rfl
      field_simp
      exact (div_self h2).symm
  refine ⟨ε • r, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact hr.support_subset x (Finsupp.support_smul hx)
  · intro x
    rw [Nat.cast_one, one_mul, Finsupp.smul_apply, smul_eq_mul]
    rcases hεd with h | h
    · rw [h]; exact hr.integral x
    · rw [h, zero_mul]; exact zero_mem _
  · intro hp σ
    have hB : 0 ≤ B := by
      refine le_trans ?_ (hr.size_le hp (RingEquiv.refl ℂ))
      exact Finsupp.sum_nonneg (fun _ _ => norm_nonneg _)
    rcases hεd with h | h
    · rw [h, Finsupp.sum_smul_index (fun _ => by simp only [map_zero, norm_zero])]
      have := hr.size_le hp σ
      calc (r.sum fun _ c => ‖σ ((d : ℂ) * c)‖)
          = (d : ℝ) * r.sum fun _ c => ‖σ c‖ := by
            rw [Finsupp.mul_sum]
            refine Finsupp.sum_congr (fun x _ => ?_)
            rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
        _ ≤ d * B := by
            exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg d)
    · rw [h, zero_smul]
      simp only [Finsupp.sum_zero_index]
      exact mul_nonneg (Nat.cast_nonneg d) hB
  · rw [Finsupp.sum_smul_index' (fun i => zero_smul ℂ (v i))]
    simp only [Finsupp.sum, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    rw [hε']; ring

theorem own_bind {α α' Z : Type*} [AddCommGroup Z] [Module ℂ Z] {v : α → Z} {v' : α' → Z}
    {A : Set α} {A' : Set α'} {n d d' e : ℕ} {p : Prop} {B B' C : ℝ} {z : Z}
    (h : IsAdmissibleComb v A n d p B z) 
    (H : ∀ x ∈ A, IsAdmissibleComb v' A' n d' p B' (v x))
    (hd : d * d' ∣ e) (hB : p → B * |B'| ≤ C) : IsAdmissibleComb v' A' n e p C z := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨k, hk⟩ := hd
  choose! r hr hrv using H
  -- the new coefficient family
  let rr : α' →₀ ℂ := ∑ x ∈ c.support, c x • r x
  have hrr_apply : ∀ y, rr y = ∑ x ∈ c.support, c x * r x y := by
    intro y
    simp only [rr, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine ⟨rr, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hy)
    exact (hr x (hc.support_subset x hx)).support_subset y (Finsupp.support_smul hyx)
  · intro y
    rw [hrr_apply, Finset.mul_sum]
    refine Subring.sum_mem _ (fun x hx => ?_)
    have h1 := hc.integral x
    have h2 := (hr x (hc.support_subset x hx)).integral y
    have : (e : ℂ) * (c x * r x y) = (k : ℂ) * ((d : ℂ) * c x) * ((d' : ℂ) * r x y) := by
      rw [hk]; push_cast; ring
    rw [this]
    exact Subring.mul_mem _ (Subring.mul_mem _ (natCast_mem _ k) h1) h2
  · intro hp σ
    classical
    set U : Finset α' := c.support.biUnion (fun x => (r x).support) with hU
    have hsupp : rr.support ⊆ U := fun y hy => by
      obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hy)
      exact Finset.mem_biUnion.2 ⟨x, hx, Finsupp.support_smul hyx⟩
    have hsum : (rr.sum fun _ b => ‖σ b‖) = ∑ y ∈ U, ‖σ (rr y)‖ :=
      Finsupp.sum_of_support_subset rr hsupp _ (fun _ _ => by simp only [map_zero, norm_zero])
    have hrx : ∀ x ∈ c.support, ∑ y ∈ U, ‖σ (r x y)‖ ≤ |B'| := by
      intro x hx
      have hsub : (r x).support ⊆ U := fun y hy => Finset.mem_biUnion.2 ⟨x, hx, hy⟩
      have := (hr x (hc.support_subset x hx)).size_le hp σ
      rw [← Finsupp.sum_of_support_subset (r x) hsub (fun _ b => ‖σ b‖)
        (fun _ _ => by simp only [map_zero, norm_zero])] at *
      exact this.trans (le_abs_self B')
    calc (rr.sum fun _ b => ‖σ b‖) = ∑ y ∈ U, ‖σ (rr y)‖ := hsum
      _ ≤ ∑ y ∈ U, ∑ x ∈ c.support, ‖σ (c x)‖ * ‖σ (r x y)‖ := by
          refine Finset.sum_le_sum (fun y _ => ?_)
          rw [hrr_apply, map_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
          rw [map_mul, norm_mul]
      _ = ∑ x ∈ c.support, ‖σ (c x)‖ * ∑ y ∈ U, ‖σ (r x y)‖ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ ∑ x ∈ c.support, ‖σ (c x)‖ * |B'| :=
          Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hrx x hx) (norm_nonneg _))
      _ = (c.sum fun _ b => ‖σ b‖) * |B'| := by
          rw [Finsupp.sum, Finset.sum_mul]
      _ ≤ B * |B'| := mul_le_mul_of_nonneg_right (hc.size_le hp σ) (abs_nonneg _)
      _ ≤ C := hB hp
  · have h1 : (rr.sum fun y b => b • v' y) =
        ∑ x ∈ c.support, (c x • (r x).sum fun y b => b • v' y) := by
      simp only [rr]
      rw [← Finsupp.sum_finset_sum_index (fun y => zero_smul ℂ (v' y))
        (fun y b₁ b₂ => add_smul b₁ b₂ (v' y))]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finsupp.sum_smul_index' (fun y => zero_smul ℂ (v' y)), Finsupp.smul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      exact smul_assoc (c x) ((r x) y) (v' y)
    rw [h1, Finsupp.sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [← hrv x (hc.support_subset x hx)]

end Comb

/-! ### Chaînes tensorielles -/

section Chain
variable {S : ℕ → Type} {M : ℕ → Type*} [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
  [∀ j, AddCommGroup (M j)] [∀ j, Module ℂ (M j)] (b : ∀ j, S j →ₗ[ℂ] M j →ₗ[ℂ] M (j + 1))
  (f : ∀ j, S j) {g h : ∀ j, S j}

theorem own_lift_pure (x : M 0) (j : ℕ) :
    TensorChain.lift b x j (TensorChain.pure f j) = compUpTo (b · (f _)) j x := by
  induction j with
  | zero =>
    show (LinearMap.toSpanSingleton ℂ (M 0) x) (1 : ℂ) = x
    simp only [LinearMap.toSpanSingleton_apply, one_smul]
  | succ m ih =>
    show TensorProduct.lift ((b m).compl₂ (TensorChain.lift b x m)) (f m ⊗ₜ TensorChain.pure f m) =
      b m (f m) (compUpTo (b · (f _)) m x)
    rw [TensorProduct.lift.tmul]
    exact congrArg (b m (f m)) ih

theorem own_pure_congr {m : ℕ} (hgh : ∀ j < m, g j = h j) :
    TensorChain.pure g m = TensorChain.pure h m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (g m ⊗ₜ[ℂ] TensorChain.pure g m) = (h m ⊗ₜ[ℂ] TensorChain.pure h m)
    rw [hgh m (Nat.lt_succ_self m), ih (fun j hj => hgh j (Nat.lt_succ_of_lt hj))]
end Chain

/-! ### Équivariance des données évaluées et identité de balançoire -/

section Seesaw
variable {P} (D : Data P)

/-- Les opérateurs de deux noyaux consécutifs (aux niveaux b) transportent la donnée évaluée en y sur celle
évaluée en (b·y), pour la paire milieu comme pour la dernière paire (où b (2ϱ+2) = 1). -/
theorem bq3_evaluatedDatum_translate (ϑ : D.TameChar) (b : ∀ k, D.columnLevel k) (hb : b (2 * D.ϱ + 2) = 1) (y : ∀ i, Gf D.E (D.Y i)) :
   ∀ i < D.ϱ + 1,
    (TensorProduct.map ((liftKernel ϑ (2 * i)).ω (↑(b (2 * i)), ↑(b (2 * i + 1))))
            ((liftKernel ϑ (2 * i + 1)).ω (↑(b (2 * i + 1)), ↑(b (2 * i + 1 + 1)))))
          (evaluatedDatum ϑ y i) =
    evaluatedDatum ϑ (fun k => (if h : k < 2 * D.ϱ + 2 then (D.gradingY k (by omega)).inclXFin (b k) else 1) • y k) i := by
  intro i hi
  rcases Nat.lt_or_ge i D.ϱ with h | h
  · have h1 : 2 * i < 2 * D.ϱ + 2 := by omega
    have h2 : 2 * i + 1 < 2 * D.ϱ + 2 := by omega
    have h3 : 2 * i + 1 + 1 < 2 * D.ϱ + 2 := by omega
    simp (disch := omega) only [evaluatedDatum, translatedUpsilon, dif_pos h1, dif_pos h2, dif_pos h3, smul_eq_mul, ← Prod.mk_mul_mk, map_mul, pairEvalY, Module.End.mul_apply, dite_true, dite_eq_right, h]
    refine (ArrowPair.finEval_inclXFin _ _ _ rfl ?_ _ _).symm
    rfl
  · have h1 : i = D.ϱ := by omega
    subst h1
    have h1 : 2 * D.ϱ < 2 * D.ϱ + 2 := by omega
    have h2 : 2 * D.ϱ + 1 < 2 * D.ϱ + 2 := by omega
    simp (disch := omega) only [evaluatedDatum, translatedUpsilon, dif_pos h1, dif_pos h2, smul_eq_mul, ← Prod.mk_mul_mk, map_mul, pairEvalY, Module.End.mul_apply, dite_true, dite_false, lt_irrefl]
    refine (ArrowPair.finEval_inclXFin _ _ _ (map_one _) ?_ _ _).symm
    rw [hb]
    exact map_one _


theorem own_seesaw : ∃ c : ℂˣ, ∀ ϑ : D.Twist, ∃ Ψ, IsGoodDatum ϑ Ψ ∧ ∀ φ, ι ϑ (D.poincare ((c.1 • D.ramifiedColumns.subtype) φ)) = Bμ ϑ Ψ φ := by
  obtain ⟨C, hC⟩ := D.exists_isAdmissibleComb_reducedVacuum
  obtain ⟨R, hRB, hRc⟩ := D.exists_last_stage_map D.m_eq_two_mul_varrho_add_two
  choose cc hcc using hRc
  have hT := fun ξ => D.unfoldStage_even ξ D.ϱ (Nat.lt_succ_self _) _ (by simp only [pairEvalY, lt_self_iff_false, ↓reduceDIte, Nat.succ_eq_add_one]; rfl) 1
  choose T hT using hT
  choose κ w s₁ s₂ G using D.exists_isAdmissibleComb_unfolding.{0} (2 * D.ϱ + 2) le_rfl
    (D.lastGrading D.m_eq_two_mul_varrho_add_two) (by omega) (cc ∘ T)
  have hd : ((D.cutBound ^ (2 * D.m) : ℕ) : ℂ) ≠ 0 := by
    have := (NeZero.out : D.cutBound ^ (2 * D.m) ≠ 0)
    exact_mod_cast this
  have hd' : (D.cutBound ^ (2 * D.m) : ℕ) ≠ 0 := NeZero.out
  refine ⟨normUnit (κ * C / ((D.cutBound ^ (2 * D.m) : ℕ) : ℂ)), fun ϑ => ?_⟩
  let S0 : (∀ i, Gf D.E (D.Y i) ⧸ levelY ϑ.toTameChar i) → _ :=
    fun q => TensorChain.pure (evaluatedDatum ϑ.toTameChar (fun i => (q i).out)) (D.ϱ + 1)
  have hS0 : ∀ y : ∀ i, Gf D.E (D.Y i), S0 (fun i => ⟦y i⟧) =
      TensorChain.pure (evaluatedDatum ϑ.toTameChar y) (D.ϱ + 1) := by
    intro y
    show TensorChain.pure (evaluatedDatum ϑ.toTameChar (fun i => (⟦y i⟧ : _ ⧸ levelY ϑ.toTameChar i).out)) _ = _
    rw [evaluatedDatum_out]
  have hadm : IsAdmissibleComb D.reducedVacuum (admissibleTranslations ϑ.levelNorm) ϑ.levelNorm 1
      (ϑ.Q = ∅) (↑(D.cutBound ^ (2 * D.m)) * ↑D.cutBound ^ (2 * D.ϱ + 2))
      ((normUnit (κ * C / ((D.cutBound ^ (2 * D.m) : ℕ) : ℂ))).1 • κ • w S0) := by
    refine own_normUnit_smul κ hd' ?_
    refine own_bind (s₁ S0) (d' := D.cutBound ^ (2 * D.m)) (B' := 1) (fun y _ => ?_) ?_ ?_
    · rw [hS0 (fun i => (y i).1)]
      exact hC ϑ.toTameChar _ (fun k => (y k).2)
    · simp
    · intro _
      simp
  have hinv : ∀ b : ∀ k, D.columnLevel k, b (2 * D.ϱ + 2) = 1 →
      TensorChain.map (twoKernelAction (liftKernel ϑ.toTameChar) (b ·)) (D.ϱ + 1)
        ((normUnit (κ * C / ((D.cutBound ^ (2 * D.m) : ℕ) : ℂ))).1 • κ • w S0) =
      (normUnit (κ * C / ((D.cutBound ^ (2 * D.m) : ℕ) : ℂ))).1 • κ • w S0 := by
    intro b hb
    have hω : ∀ q : (∀ i, Gf D.E (D.Y i) ⧸ levelY ϑ.toTameChar i),
        TensorChain.map (twoKernelAction (liftKernel ϑ.toTameChar) (b ·)) (D.ϱ + 1) (S0 q) =
        S0 (fun i => (if h : i < 2 * D.ϱ + 2 then (D.gradingY i (by omega)).inclXFin (b i) else 1) • q i) := by
      intro q
      simp only [S0, ← Quotient.mk_smul_out, evaluatedDatum_out, twoKernelAction, TensorChain.map_pure]
      exact own_pure_congr (fun i hi => bq3_evaluatedDatum_translate D ϑ.toTameChar b hb _ i hi)
    have := s₂ S0 b (TensorChain.map (twoKernelAction (liftKernel ϑ.toTameChar) (b ·)) (D.ϱ + 1)) hω
    simp only [map_smul, this]
  obtain ⟨Ψ, hΨ, hΨe⟩ := D.exists_isGoodDatum_of_invariant ϑ hadm hinv
  refine ⟨Ψ, hΨ, fun φ => hRB ((ext_inner_left ℂ fun Ξ => ?_).trans (congrArg R (hΨe _)))⟩
  let L := innerₛₗ ℂ Ξ ∘ₗ R ∘ₗ TensorChain.lift (TensorChain.liftInPairs (liftKernel ϑ.toTameChar · |>.lift)) (↑↑φ) (D.ϱ + 1)
  have hLy : ∀ y : ∀ i, Gf D.E (D.Y i), L (S0 (fun i => ⟦y i⟧)) =
      inner ℂ Ξ (R (chain₂ (liftKernel ϑ.toTameChar) (evaluatedDatum ϑ.toTameChar y) (D.ϱ + 1) ↑φ)) := by
    intro y
    rw [hS0 y]
    show inner ℂ Ξ (R (TensorChain.lift (TensorChain.liftInPairs (liftKernel ϑ.toTameChar · |>.lift)) (↑↑φ) (D.ϱ + 1) (TensorChain.pure (evaluatedDatum ϑ.toTameChar y) (D.ϱ + 1)))) = _
    rw [own_lift_pure]
    rfl
  have hyp : ∀ (ξ : (k : ℕ) → GInf D.E (D.signsY k)) (y : (k : ℕ) → Gf D.E (D.Y k)),
      y (2 * D.ϱ + 2) = 1 → y 0 ∈ chosenLevel →
      let F := unfoldStage ϑ.toTameChar (↑φ) ξ y (2 * D.ϱ + 2) le_rfl (lastGrading D.m_eq_two_mul_varrho_add_two) * ↑(⟨_, Ξ.2.conj⟩ : (D.spaceY (2 * D.ϱ + 2)).Form (star (typeKernel (D.paramY (2 * D.ϱ + 2)) (D.signsY (2 * D.ϱ + 2)))));
      Integrable F ((lastGrading D.m_eq_two_mul_varrho_add_two).ratBessel.qms ℙ) →
        ∫ (x : _root_.G D.E (D.signsY (2 * D.ϱ + 2))), F x ∂(lastGrading D.m_eq_two_mul_varrho_add_two).ratBessel.qms ℙ =
        (cc ∘ T) ξ * L (S0 fun x => ↑(y x)) := by
    intro ξ y hy1 hy0 F _
    have hA := hcc (T ξ) Ξ (ψ := chain₂ (liftKernel ϑ.toTameChar) (evaluatedDatum ϑ.toTameChar y) (D.ϱ + 1) ↑φ)
      (F := unfoldStage ϑ.toTameChar (↑φ) ξ y (2 * D.ϱ + 2) le_rfl (lastGrading D.m_eq_two_mul_varrho_add_two))
      (fun k => by
        have h := hT ξ ϑ.toTameChar φ y hy0 k
        rw [hy1, Prod.mk_one_one, mul_one] at h
        exact h)
    exact hA.trans (congrArg _ (hLy y).symm)
    
  have hG := G S0 ⟨_, Ξ.2.conj⟩ φ L hyp
  -- left side : the pairing of Ξ with the lift of the Poincaré series is the integral of conj Ξ times it
  have hLHS : inner ℂ Ξ (liftChainY ϑ.toTameChar (2 * D.ϱ + 2)
      (D.poincare ((((normUnit (κ * C / ((D.cutBound ^ (2 * D.m) : ℕ) : ℂ))).1 : ℂ) • D.ramifiedColumns.subtype) φ))) =
      (normUnit (κ * C / ((D.cutBound ^ (2 * D.m) : ℕ) : ℂ))).1 *
        ∫ (x : _root_.G D.E (D.signsY (2 * D.ϱ + 2))),
          ((⟨_, Ξ.2.conj⟩ : (D.spaceY (2 * D.ϱ + 2)).Form (star (typeKernel (D.paramY (2 * D.ϱ + 2)) (D.signsY (2 * D.ϱ + 2))))).1 *
            ↑((liftChainY ϑ.toTameChar (2 * D.ϱ + 2)) (D.poincare ↑φ))) x ∂(D.spaceY (2 * D.ϱ + 2)).quotMeasure := by
    rw [LinearMap.smul_apply, Submodule.subtype_apply, map_smul, map_smul, inner_smul_right]
    congr 1
  have hRHS : inner ℂ Ξ (R ((TensorChain.lift (TensorChain.liftInPairs (liftKernel ϑ.toTameChar · |>.lift)) (↑↑φ) (D.ϱ + 1))
      (((normUnit (κ * C / ((D.cutBound ^ (2 * D.m) : ℕ) : ℂ))).1 : ℂ) • κ • w S0))) =
      (normUnit (κ * C / ((D.cutBound ^ (2 * D.m) : ℕ) : ℂ))).1 * (κ * L (w S0)) := by
    simp only [map_smul, inner_smul_right]
    rfl
  rw [hLHS, hRHS, hG]

end Seesaw

end RHClosure

/-! ### Contrôles -/

assert_avoids RHClosure.own_normUnit_smul : IsAdmissibleComb.normUnit_smul
assert_avoids RHClosure.own_bind : IsAdmissibleComb.bind
assert_avoids RHClosure.own_lift_pure : TensorChain.lift_pure
assert_avoids RHClosure.own_pure_congr : TensorChain.pure_congr
assert_avoids RHClosure.own_seesaw : Data.seesaw

#print axioms RHClosure.own_normUnit_smul
#print axioms RHClosure.own_bind
#print axioms RHClosure.own_lift_pure
#print axioms RHClosure.own_pure_congr
#print axioms RHClosure.bq3_evaluatedDatum_translate
#print axioms RHClosure.own_seesaw

audit_external RHClosure.own_normUnit_smul
audit_external RHClosure.own_bind
audit_external RHClosure.own_lift_pure
audit_external RHClosure.own_pure_congr
audit_external RHClosure.own_seesaw

section StatementChecks
set_option linter.unusedVariables false
universe u1 u2
example : (type_of% @RHClosure.own_seesaw) = (type_of% @Data.seesaw) := rfl
end StatementChecks
