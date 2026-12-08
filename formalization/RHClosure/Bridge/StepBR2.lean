import Bridge.StepBQ3
import Bridge.StepBJ1

/-!
# E517 (BR2) : entrées de la balançoire, un niveau plus bas

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E517_LA_LIMITE_LOCALE_REBRANCHEMENT_ET_COUCHE_5_20261205.md`.
Nœuds visés : `IsAdmissibleComb.smul/.map/.pure`, `Data.evaluatedDatum_out`, `Data.thetaKernelY_omega_upsilonY`
(paquet externe GRH de Levent Alpöge avec Claude, Apache 2.0). Les définitions du paquet sont gardées ; les
théorèmes externes encore appelés sont listés dans le rapport final.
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

/-! ### Combinaisons admissibles : multiplication par un scalaire entier, image linéaire, produits tensoriels -/

section Comb2
variable {α α' Z Z' : Type*} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup Z'] [Module ℂ Z']

/-- The Dirac combination: a single point of `A` with coefficient `1`. -/
theorem own_comb_single_BR2 {v : α → Z} {A : Set α} {n d : ℕ} {p : Prop} (x : α) (hx : x ∈ A) :
    IsAdmissibleComb v A n d p 1 (v x) := by
  refine ⟨Finsupp.single x 1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    have : y ∈ ({x} : Finset α) := Finsupp.support_single_subset hy
    rw [Finset.mem_singleton] at this
    exact this ▸ hx
  · intro y
    by_cases hyx : y = x
    · subst hyx
      rw [Finsupp.single_eq_same, mul_one]
      exact natCast_mem _ d
    · rw [Finsupp.single_eq_of_ne hyx, mul_zero]
      exact zero_mem _
  · intro _ σ
    rw [Finsupp.sum_single_index (by simp only [map_zero, norm_zero]), map_one, norm_one]
  · rw [Finsupp.sum_single_index (zero_smul ℂ (v x)), one_smul]

theorem own_comb_map {v : α → Z} {A : Set α} {n d : ℕ} {p : Prop} {B : ℝ} {z : Z}
    (h : IsAdmissibleComb v A n d p B z) (L : Z →ₗ[ℂ] Z') :
    IsAdmissibleComb (L ∘ v) A n d p B (L z) := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨r, hr, ?_⟩
  have e : ∀ x b, b • (L ∘ v) x = L (b • v x) := fun x b => (map_smul L b (v x)).symm
  rw [Finsupp.sum, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl (fun x _ => (e x _).symm)

theorem own_comb_smul {v : α → Z} {A : Set α} {n d : ℕ} {p : Prop} {B : ℝ} {z : Z}
    (h : IsAdmissibleComb v A n d p B z) {c : ℂ} (hc : c ∈ integralAway n)
    (hc' : p → ∀ σ : ℂ ≃+* ℂ, ‖σ c‖ ≤ 1) : IsAdmissibleComb v A n d p B (c • z) := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨c • r, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact hr.support_subset x (Finsupp.support_smul hx)
  · intro x
    have h1 : (d : ℂ) * (c • r) x = c * ((d : ℂ) * r x) := by
      rw [Finsupp.smul_apply, smul_eq_mul]; ring
    rw [h1]
    exact Subring.mul_mem _ hc (hr.integral x)
  · intro hp σ
    have hnn : 0 ≤ r.sum fun _ b => ‖σ b‖ :=
      Finsupp.sum_nonneg (fun _ _ => norm_nonneg _)
    rw [Finsupp.sum_smul_index (fun _ => by simp only [map_zero, norm_zero])]
    have e : (r.sum fun _ b => ‖σ (c * b)‖) = ‖σ c‖ * r.sum fun _ b => ‖σ b‖ := by
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr (fun x _ => ?_)
      rw [map_mul, norm_mul]
    rw [e]
    calc ‖σ c‖ * (r.sum fun _ b => ‖σ b‖) ≤ 1 * (r.sum fun _ b => ‖σ b‖) :=
          mul_le_mul_of_nonneg_right (hc' hp σ) hnn
      _ = r.sum fun _ b => ‖σ b‖ := one_mul _
      _ ≤ B := hr.size_le hp σ
  · rw [Finsupp.sum_smul_index' (fun i => zero_smul ℂ (v i)), Finsupp.smul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact (smul_assoc c (r x) (v x)).symm


/-- Re-indexing: if every point of `A` is a value of `v'` on `A'`, then combinations of `v` over `A`
are combinations of `v'` over `A'` (same denominator and size). -/
theorem br2_comb_reindex {v : α → Z} {v' : α' → Z} {A : Set α} {A' : Set α'} {n d : ℕ} {p : Prop}
    {B : ℝ} {z : Z} (h : IsAdmissibleComb v A n d p B z)
    (H : ∀ x ∈ A, ∃ y ∈ A', v x = v' y) : IsAdmissibleComb v' A' n d p B z := by
  have H' : ∀ x ∈ A, IsAdmissibleComb v' A' n 1 p 1 (v x) := by
    intro x hx
    obtain ⟨y, hy, e⟩ := H x hx
    rw [e]
    exact own_comb_single_BR2 y hy
  refine own_bind h H' (d' := 1) (B' := 1) (by simp) ?_
  intro _
  simp

theorem br2_comb_map_bilinear {W : Type*} [AddCommGroup W] [Module ℂ W] {v : α → Z} {v' : α' → Z'}
    {A : Set α} {A' : Set α'} {n d d' : ℕ} {p : Prop} {B B' : ℝ} {z : Z} {z' : Z'}
    (h : IsAdmissibleComb v A n d p B z) (b : Z →ₗ[ℂ] Z' →ₗ[ℂ] W)
    (g : IsAdmissibleComb v' A' n d' p B' z') :
    IsAdmissibleComb (fun x : α × α' => b (v x.1) (v' x.2)) (A ×ˢ A') n (d * d') p (B * |B'|)
      (b z z') := by
  -- first put the left factor in the form `b (v x) z'`
  have h1 : IsAdmissibleComb (fun x => b (v x) z') A n d p B (b z z') :=
    own_comb_map h (b.flip z')
  -- then expand `z'` along `v'` for each fixed `x`
  have H : ∀ x ∈ A, IsAdmissibleComb (fun u : α × α' => b (v u.1) (v' u.2)) (A ×ˢ A') n d' p B'
      (b (v x) z') := by
    intro x hx
    have h2 : IsAdmissibleComb (fun y => b (v x) (v' y)) A' n d' p B' (b (v x) z') :=
      own_comb_map g (b (v x))
    refine own_bind h2 (d' := 1) (B' := 1) (fun y hy => ?_) (by simp) (by intro _; simp)
    exact own_comb_single_BR2 (v := fun u : α × α' => b (v u.1) (v' u.2)) (x, y) ⟨hx, hy⟩
  exact own_bind h1 H dvd_rfl (fun _ => le_rfl)


theorem br2_comb_mono_size {v : α → Z} {A : Set α} {n d : ℕ} {p : Prop} {B B' : ℝ} {z : Z}
    (h : IsAdmissibleComb v A n d p B z) (hB : p → B ≤ B') : IsAdmissibleComb v A n d p B' z := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨r, ⟨hr.support_subset, hr.integral, fun hp σ => (hr.size_le hp σ).trans (hB hp)⟩, e⟩

theorem br2_pure_succ {F : ℕ → Type} [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)]
    (f : ∀ j, F j) (m : ℕ) :
    TensorChain.pure f (m + 1) = f m ⊗ₜ[ℂ] TensorChain.pure f m := rfl

theorem br2_pure_zero {F : ℕ → Type} [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)]
    (f : ∀ j, F j) : TensorChain.pure f 0 = (1 : ℂ) := rfl

theorem own_comb_pure {n : ℕ} {p : Prop} {α : ℕ → Type*} {F : ℕ → Type} [∀ j, AddGroup (α j)]
    [∀ j, AddCommGroup (F j)] [∀ j, Module ℂ (F j)] {v : ∀ i, α (2 * i) × α (2 * i + 1) → F i}
    {A : ∀ j, AddSubgroup (α j)} {f : ∀ j, F j} (d : ℕ) (B : ℝ) (m : ℕ) :
    (∀ i < m, IsAdmissibleComb (v i) ((A (2 * i) : Set (α (2 * i))) ×ˢ (A (2 * i + 1) : Set (α (2 * i + 1))))
      n d p B (f i)) →
    IsAdmissibleComb (fun y : ∀ j, α j => TensorChain.pure (fun i => v i (y (2 * i), y (2 * i + 1))) m)
      {y | ∀ j, y j ∈ A j} n (d ^ m) p (|B| ^ m) (TensorChain.pure f m) := by
  classical
  induction m with
  | zero =>
    intro _
    have h0 : (0 : ∀ j, α j) ∈ {y : ∀ j, α j | ∀ j, y j ∈ A j} := fun j => (A j).zero_mem
    have := own_comb_single_BR2 (v := fun y : ∀ j, α j =>
        TensorChain.pure (fun i => v i (y (2 * i), y (2 * i + 1))) 0)
      (n := n) (d := d ^ 0) (p := p) 0 h0
    rw [pow_zero, pow_zero]
    exact this
  | succ m ih =>
    intro H
    have hIH := ih (fun i hi => H i (Nat.lt_succ_of_lt hi))
    have hm := H m (Nat.lt_succ_self m)
    -- tensor the newest factor with the chain of length `m`
    have hT := br2_comb_map_bilinear hm (TensorProduct.mk ℂ (F m) (TensorChain F m)) hIH
    rw [← pow_succ' d m, abs_pow, abs_abs] at hT
    have hT' := br2_comb_mono_size hT (B' := |B| ^ (m + 1)) (fun _ => by
      rw [pow_succ' |B| m]
      exact mul_le_mul_of_nonneg_right (le_abs_self B) (pow_nonneg (abs_nonneg B) m))
    refine br2_comb_reindex hT' ?_
    rintro ⟨⟨s, t⟩, u⟩ ⟨⟨hs, ht⟩, hu⟩
    refine ⟨Function.update (Function.update u (2 * m) s) (2 * m + 1) t, ?_, ?_⟩
    · intro j
      by_cases h1 : j = 2 * m + 1
      · subst h1; rw [Function.update_self]; exact ht
      · rw [Function.update_of_ne h1]
        by_cases h2 : j = 2 * m
        · subst h2; rw [Function.update_self]; exact hs
        · rw [Function.update_of_ne h2]; exact hu j
    · have e1 : Function.update (Function.update u (2 * m) s) (2 * m + 1) t (2 * m + 1) = t :=
        Function.update_self _ _ _
      have e0 : Function.update (Function.update u (2 * m) s) (2 * m + 1) t (2 * m) = s := by
        rw [Function.update_of_ne (by omega)]; exact Function.update_self _ _ _
      show TensorProduct.mk ℂ (F m) (TensorChain F m) (v m (s, t))
          (TensorChain.pure (fun i => v i (u (2 * i), u (2 * i + 1))) m) =
        TensorChain.pure (fun i => v i (Function.update (Function.update u (2 * m) s) (2 * m + 1) t (2 * i),
          Function.update (Function.update u (2 * m) s) (2 * m + 1) t (2 * i + 1))) (m + 1)
      rw [br2_pure_succ, e0, e1]
      simp only [TensorProduct.mk_apply]
      congr 1
      refine own_pure_congr (fun j hj => ?_)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

end Comb2


/-! ### Action de Weil d'un élément de niveau principal sur la donnée Υ -/

section WeilStep
open Space Modulus Matrix Weil

theorem br2_conj_inj {R : Type*} [CommRing R] {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] (u : GL m₁ R) (w : GL m₂ R) (M y : Matrix m₁ m₂ R) :
    ((u⁻¹ : GL m₁ R) : Matrix m₁ m₁ R) * M * ((w : GL m₂ R) : Matrix m₂ m₂ R) =
      ((u⁻¹ : GL m₁ R) : Matrix m₁ m₁ R) * y * ((w : GL m₂ R) : Matrix m₂ m₂ R) ↔ M = y := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have hu1 : ∀ X : Matrix m₁ m₂ R, ((u : GL m₁ R) : Matrix m₁ m₁ R) *
      (((u⁻¹ : GL m₁ R)) : Matrix m₁ m₁ R) * X = X := fun X => by
    rw [u.mul_inv, Matrix.one_mul]
  have e' : ∀ N : Matrix m₁ m₂ R, ((u : GL m₁ R) : Matrix m₁ m₁ R) *
      ((((u⁻¹ : GL m₁ R)) : Matrix m₁ m₁ R) * N * ((w : GL m₂ R) : Matrix m₂ m₂ R)) *
      (((w⁻¹ : GL m₂ R)) : Matrix m₂ m₂ R) = N := fun N => by
    rw [Matrix.mul_assoc (((u⁻¹ : GL m₁ R)) : Matrix m₁ m₁ R) N, ← Matrix.mul_assoc _ _ _,
      hu1, Matrix.mul_assoc, w.mul_inv, Matrix.mul_one]
  have := congrArg (fun N => ((u : GL m₁ R) : Matrix m₁ m₁ R) * N *
    (((w⁻¹ : GL m₂ R)) : Matrix m₂ m₂ R)) e
  simp only [e'] at this
  exact this

theorem br2_pairChar_eq {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    [Fintype n'] {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : AutChar E) (k : Kf E n) (k' : Kf E n') :
    pairChar (s := s) (s' := s') a b ((1, k.1), 1, k'.1) =
      ((a.1 (detFin s' k'.1) * (b.1 (detFin s k.1))⁻¹ : Circle) : ℂ) := by
  simp only [detFin, Circle.coe_mul, Circle.coe_inv, pairChar, InvMemClass.coe_inv,
    ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.coprod_apply, MonoidHom.coe_ofClass, circleChar_inv_apply, map_mul, map_inv]
  rw [mul_comm]
  rfl

theorem own_pairWeil_modDatum_single {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
    [Fintype n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {S : Space E n s} {T : Space E n' s'}
    {𝔪 : Modulus E} {a b : AutChar E} {x y : Matrix n' n 𝔪.ResRing}
    {v : Heisenberg.IsVacuum.Model (realHeis (realSigns E (homSigns s s')))} (k : Kf E n)
    (k' : Kf E n') (h : x = (𝔪.reductionK₀ k')⁻¹.1 * y * (𝔪.reductionK₀ k).1) :
    pairWeil S T a b ((1, k.1), 1, k'.1) (modDatum S T 𝔪 (Pi.single x 1) v) =
      pairChar (s := s) (s' := s') a b ((1, k.1), 1, k'.1) • modDatum S T 𝔪 (Pi.single y 1) v := by
  have h1 := pairWeil_modDatum_Kf S T a b 𝔪 k k' (Pi.single x 1) v
  have h2 : (fun M : Matrix n' n 𝔪.ResRing => (Pi.single x 1 : Matrix n' n 𝔪.ResRing → ℂ)
      ((𝔪.reductionK₀ k')⁻¹.1 * M * (𝔪.reductionK₀ k).1)) = Pi.single y 1 := by
    subst h
    funext M
    simp only [Pi.single_apply]
    exact if_congr (br2_conj_inj _ _ _ _) rfl rfl
  rw [h1, h2, br2_pairChar_eq]

section Level
variable {P} {D : Data P} (ϑ : D.TameChar) (j : ℕ)

theorem own_thetaKernelY_omega_upsilonY {k : Kf D.E (D.Y j)} {k' : Kf D.E (D.Y (j+1))} {g g'} (e : Kf.reduceFamily _ k = g) (e' :
  Kf.reduceFamily (D.levelPlaces ϑ).placeAt k' = g') (h : ∀ x, (g' x).1.submatrix id (D.inclY j) =
  inclMatrix _ (D.inclY j) * (g x).1) : (thetaKernelY ϑ j).ω ((1, k), 1, k') (upsilonY ϑ j) =
  (∏ x, liftTame ϑ j _ (g' x).1.det / liftTame ϑ j _ (g x).1.det) • upsilonY ϑ j := by
  subst e e'
  have hU : (upsilonY ϑ j).1 = modDatum (D.spaceY j) (D.spaceY (j + 1)) (D.𝔪 ϑ 1)
      (Pi.single (inclMatrix _ (D.inclY j)) 1) vacVector := by
    simp [upsilonY, ← modDatum_vacVector]
  have hxy : inclMatrix (D.𝔪 ϑ 1).ResRing (D.inclY j) =
      ((D.𝔪 ϑ 1).reductionK₀ k')⁻¹.1 * inclMatrix (D.𝔪 ϑ 1).ResRing (D.inclY j) * ((D.𝔪 ϑ 1).reductionK₀ k).1 := by
    refine (Modulus.matrix_ext_modulusResidue (D.levelPlaces ϑ).apart.1).2 fun x => ?_
    simp only [map_inclMatrix, ← map_inv, Matrix.map_mul, reductionK₀_map_modulusResidue]
    -- `incl · R_k = R_{k'} · incl` at the place `x`, from the hypothesis `h`
    have hx := (h x).symm.trans (mul_inclMatrix _ _).symm
    erw [Matrix.mul_assoc, hx, ← Matrix.mul_assoc, map_inv, Units.inv_mul, Matrix.one_mul]
  rw [hU]
  have := own_pairWeil_modDatum_single (S := D.spaceY j) (T := D.spaceY (j+1)) (a := rankTwist (D.chainChar ϑ (j + 1)) (D.Y j)) (b := rankTwist (D.chainChar ϑ (j + 1)) (D.Y (j + 1))) (v := vacVector) k k' hxy
  refine this.trans ?_
  rw [br2_pairChar_eq]
  congr 1
  simp only [detFin, Circle.coe_mul,
    D.hasWeight_liftChar.hasWeight_rankTwist.apply_det_eq_prod (auxPair ..).apart.1 (AuxPair.tame_eq_one _),
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Circle.coe_inv, prod_div_distrib]
  rfl

end Level
end WeilStep

/-! ### Données évaluées : indépendance du représentant dans le quotient -/

section Evaluated
open Space Grading stdLattice Prod Modulus
variable {P} {D : Data P} (ϑ : D.TameChar) (y : ∀ k, Gf D.E (D.Y k))

/-- A pair of elements of the principal levels fixes the datum Υ_j (the character ratio is `1`). -/
theorem br2_translatedUpsilon_level (j : ℕ) (a : levelY ϑ j) (b : levelY ϑ (j + 1)) :
    liftWeilFin (D.chainChar ϑ (j + 1)) ((a : Gf D.E (D.Y j)), (b : Gf D.E (D.Y (j + 1))))
      (upsilonY ϑ j) = upsilonY ϑ j := by
  have ha := (mem_levelOf.1 a.2).2
  have hb := (mem_levelOf.1 b.2).2
  have := own_thetaKernelY_omega_upsilonY ϑ j ha hb fun _ ↦ (@Matrix.mul_one _ _ _ _ _ (_) _).symm
  simp only [Pi.one_apply, Units.val_one, Matrix.det_one, map_one, div_one, Finset.prod_const_one,
    one_smul] at this
  exact Subtype.ext this


/-- Moving the evaluation point by an element of the principal level does not change Υ translated. -/
theorem br2_translatedUpsilon_mul_level (j : ℕ) (a : Gf D.E (D.Y j)) (b : Gf D.E (D.Y (j + 1)))
    (a' : levelY ϑ j) (b' : levelY ϑ (j + 1)) :
    liftWeilFin (D.chainChar ϑ (j + 1)) (a * (a' : Gf D.E (D.Y j)), b * (b' : Gf D.E (D.Y (j + 1))))
      (upsilonY ϑ j) = liftWeilFin (D.chainChar ϑ (j + 1)) (a, b) (upsilonY ϑ j) := by
  have e : (a * (a' : Gf D.E (D.Y j)), b * (b' : Gf D.E (D.Y (j + 1)))) =
      (a, b) * ((a' : Gf D.E (D.Y j)), (b' : Gf D.E (D.Y (j + 1)))) := rfl
  rw [e, map_mul, Module.End.mul_apply, br2_translatedUpsilon_level]

theorem own_evaluatedDatum_out :
    evaluatedDatum ϑ (fun k ↦ (y k : _ ⧸ levelY ϑ k).out) = evaluatedDatum ϑ y := by
  -- representatives differ from `y k` by an element `u k` of the principal level
  choose u e using (QuotientGroup.mk_out_eq_mul (levelY ϑ _) <| y ·)
  have hT : ∀ k, translatedUpsilon ϑ (fun k ↦ (y k : _ ⧸ levelY ϑ k).out) k =
      translatedUpsilon ϑ y k := by
    intro k
    show liftWeilFin (D.chainChar ϑ (k + 1)) (Quotient.out (y k : _ ⧸ levelY ϑ k),
        Quotient.out (y (k + 1) : _ ⧸ levelY ϑ (k + 1))) (upsilonY ϑ k) =
      liftWeilFin (D.chainChar ϑ (k + 1)) (y k, y (k + 1)) (upsilonY ϑ k)
    rw [e k, e (k + 1)]
    exact br2_translatedUpsilon_mul_level ϑ k _ _ _ _
  funext i
  show D.pairEvalY i (arrowProduct (translatedUpsilon ϑ (fun k ↦ (y k : _ ⧸ levelY ϑ k).out) (2 * i)).1
      (translatedUpsilon ϑ (fun k ↦ (y k : _ ⧸ levelY ϑ k).out) (2 * i + 1)).1) =
    D.pairEvalY i (arrowProduct (translatedUpsilon ϑ y (2 * i)).1 (translatedUpsilon ϑ y (2 * i + 1)).1)
  rw [hT, hT]


end Evaluated


/-! ### Un datum bon à partir d'une combinaison admissible invariante -/

section Chain2
variable {S : ℕ → Type} {M : ℕ → Type*} [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
  [∀ j, AddCommGroup (M j)] [∀ j, Module ℂ (M j)] (b : ∀ j, S j →ₗ[ℂ] M j →ₗ[ℂ] M (j + 1))
  (f : ∀ j, S j)

theorem own_liftInPairs_pure (p : ℕ) (x : M (2 * 0)) :
    compUpTo (fun i => TensorChain.liftInPairs b i (f (2 * i) ⊗ₜ[ℂ] f (2 * i + 1))) p x =
      compUpTo (b · (f _)) (2 * p) x := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have step : TensorChain.liftInPairs b p (f (2 * p) ⊗ₜ[ℂ] f (2 * p + 1)) =
        (b (2 * p + 1) (f (2 * p + 1))) ∘ₗ (b (2 * p) (f (2 * p))) := by
      refine LinearMap.ext (fun y => ?_)
      unfold TensorChain.liftInPairs
      rw [LinearMap.congr_fun (TensorProduct.lift.tmul (f (2 * p)) (f (2 * p + 1))) y]
      rfl
    show (TensorChain.liftInPairs b p (f (2 * p) ⊗ₜ[ℂ] f (2 * p + 1)))
      (compUpTo (fun i => TensorChain.liftInPairs b i (f (2 * i) ⊗ₜ[ℂ] f (2 * i + 1))) p x) =
      (b (2 * p + 1) (f (2 * p + 1))) ((b (2 * p) (f (2 * p))) (compUpTo (b · (f _)) (2 * p) x))
    rw [ih, step]
    rfl

theorem own_map_pure (t : ∀ j, S j →ₗ[ℂ] S j) (j : ℕ) :
    TensorChain.map t j (TensorChain.pure f j) = TensorChain.pure (fun i => t i (f i)) j :=
  (own_lift_pure (M := (TensorChain S ·)) (fun i => TensorProduct.mk ℂ (S i) (TensorChain S i) ∘ₗ t i)
    f (1 : ℂ) j).trans rfl

end Chain2

section GoodDatum
open Finset Ideal Matrix Modulus Space TensorProduct TensorChain Weil
variable {P} (D : Data P) (ϑ : D.Twist)

theorem own_exists_isGoodDatum_of_invariant {w} (hw :
  IsAdmissibleComb D.reducedVacuum (D.admissibleTranslations ϑ.levelNorm) ϑ.levelNorm 1 (ϑ.Q = ∅)
  (↑(D.cutBound ^ (2 * D.m)) * D.cutBound ^ (2 * D.ϱ + 2)) w) (hi : ∀ b : ∀ k, D.columnLevel k,
  b (2 * D.ϱ + 2) = 1 → TensorChain.map (twoKernelAction (D.liftKernel ϑ) (b ·)) _ w = w) : ∃ Ψ,
  IsGoodDatum ϑ Ψ ∧ ∀ φ, TensorChain.lift (TensorChain.liftInPairs (D.liftKernel ϑ · |>.lift)) φ _
  w = chainComb ϑ Ψ D.translateDatum _ φ := by
  have hsize : ϑ.Q = ∅ → ((D.cutBound ^ (2 * D.m) : ℕ) : ℝ) * (D.cutBound : ℝ) ^ (2 * D.ϱ + 2) *
        |((|((D.N ^ (D.f * D.n D.m) : ℕ) : ℝ)|) ^ D.ϱ.succ)| ≤ Real.exp (D.x ^ 60) := by
    intro _
    simpa using Real.le_exp_of_log_le (own_le_of_hasLogBound D)
  have hb := own_bind hw (d' := 1 ^ D.ϱ.succ) (B' := |((D.N ^ (D.f * D.n D.m) : ℕ) : ℝ)| ^ D.ϱ.succ) (e := 1) (C := .exp (D.x ^ 60))
    (A' := D.admissibleTranslations (ϑ.levelNorm * D.N)) (v' := fun x ↦ TensorChain.pure (fun _ ↦ D.translateDatum x _ ⊗ₜ D.translateDatum x _) _)
    (fun t ht => D.isAdmissibleComb_reducedVacuum ht) (by simp) hsize
  have hFix : w = TensorChain.map (fun i ↦ translateSum _ _ D.piPlaces D.N _ ∘ₗ
      TensorProduct.map (projOnFinPart _ D.piPlaces) (projOnFinPart _ D.piPlaces)) _ w := by
    obtain ⟨r, hr, e⟩ := hw
    have hRV : ∀ t ∈ D.admissibleTranslations ϑ.levelNorm,
        TensorChain.map (fun i ↦ translateSum _ _ D.piPlaces D.N _ ∘ₗ
          TensorProduct.map (projOnFinPart _ D.piPlaces) (projOnFinPart _ D.piPlaces)) (D.ϱ + 1)
          (D.reducedVacuum t) = D.reducedVacuum t := by
      intro t ht
      unfold Data.reducedVacuum
      rw [own_map_pure]
      refine own_pure_congr (fun i _ => ?_)
      show translateSum _ _ D.piPlaces D.N _ (TensorProduct.map (projOnFinPart _ D.piPlaces)
        (projOnFinPart _ D.piPlaces) (D.pairTranslates (D.translateDatum t) i)) = _
      rw [D.projOnFinPart_pairTranslates ϑ.toTameChar ht i]
      rfl
    have hmap : TensorChain.map (fun i ↦ translateSum _ _ D.piPlaces D.N _ ∘ₗ
          TensorProduct.map (projOnFinPart _ D.piPlaces) (projOnFinPart _ D.piPlaces)) (D.ϱ + 1) w = w := by
      rw [e]
      simp only [Finsupp.sum, map_sum, map_smul]
      exact Finset.sum_congr rfl (fun t ht => by rw [hRV t (hr.support_subset t ht)])
    exact hmap.symm
  obtain ⟨Ψ, hΨ, hwΨ⟩ := hb
  have hG3 : ∀ φ : SubmoduleElem (AlgForm (D.X (2 * 0)) D.κ (D.lastEntry (2 * 0))),
      (TensorChain.lift (liftInPairs fun x => (liftKernel ϑ.toTameChar x).lift) φ (D.ϱ + 1)) w =
        (chainComb ϑ.toTameChar Ψ translateDatum (2 * (D.ϱ + 1))) φ := by
    intro φ
    have key : ∀ x : D.Translations, TensorChain.lift (liftInPairs fun x => (liftKernel ϑ.toTameChar x).lift) φ (D.ϱ + 1)
        (TensorChain.pure (fun x_2 => translateDatum x (2 * x_2) ⊗ₜ[ℂ] translateDatum x (2 * x_2 + 1)) (D.ϱ + 1)) =
        chain (liftKernel ϑ.toTameChar) (translateDatum x) (2 * (D.ϱ + 1)) φ := by
      intro x
      rw [own_lift_pure, own_liftInPairs_pure]
      rfl
    rw [hwΨ]
    simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_congr rfl (fun x _ => by rw [key x])

  refine ⟨Ψ, ⟨hΨ, ?_, ?_⟩, hG3⟩
  · intro a ha β
    have hm : D.m = 2 * (D.ϱ + 1) := by
      have := D.m_eq_two_mul_varrho_add_two
      omega
    have hb1 : (a (2 * D.ϱ + 2) : D.columnLevel (2 * D.ϱ + 2)) = 1 := ha _ (by omega)
    let Sg : ℕ → Type := fun j => ↥(D.homX j).finitePart
    let T : TensorChain (fun j => Sg (2 * j) ⊗[ℂ] Sg (2 * j + 1)) (D.ϱ + 1) →ₗ[ℂ]
        ↑(TensorChain Sg (2 * (D.ϱ + 1))) :=
      TensorChain.lift (S := fun j => Sg (2 * j) ⊗[ℂ] Sg (2 * j + 1))
        (M := fun j => ↑(TensorChain Sg (2 * j)))
        (TensorChain.liftInPairs (S := Sg) (M := (TensorChain Sg ·))
          fun j ↦ TensorProduct.mk ℂ (Sg j) ↑(TensorChain Sg j)) (1 : ℂ) (D.ϱ + 1)
    have hT0 : ∀ g : ∀ j, Sg j,
        T (TensorChain.pure (fun i => g (2 * i) ⊗ₜ[ℂ] g (2 * i + 1)) (D.ϱ + 1)) =
          TensorChain.pure g (2 * (D.ϱ + 1)) := by
      intro g
      exact (own_lift_pure _ _ _ _).trans (own_liftInPairs_pure _ _ _ _)
    suffices gen : ∀ m, m = 2 * (D.ϱ + 1) → ∀ β' : ↑(TensorChain Sg m) →ₗ[ℂ] (WeylIndex (D.X m) D.κ → ℂ),
        ∑ x ∈ Ψ.support, Ψ x • β' (TensorChain.pure (fun j =>
          ((liftKernel ϑ.toTameChar j).ω (↑(a j), ↑(a (j + 1)))) (translateDatum x j)) m) =
        ∑ x ∈ Ψ.support, Ψ x • β' (TensorChain.pure (translateDatum x) m) from gen D.m hm β
    intro m hm' β'
    subst hm'
    have H := congrArg (fun z => β' (T z)) (hi a hb1)
    simp only [hwΨ, Finsupp.sum, map_sum, map_smul, own_map_pure] at H
    have e1 : ∀ x : D.Translations, T (TensorChain.pure (fun i =>
        (twoKernelAction (liftKernel ϑ.toTameChar) (fun x => ↑(a x)) i)
          (translateDatum x (2 * i) ⊗ₜ[ℂ] translateDatum x (2 * i + 1))) (D.ϱ + 1)) =
        TensorChain.pure (fun j => ((liftKernel ϑ.toTameChar j).ω (↑(a j), ↑(a (j + 1))))
          (translateDatum x j)) (2 * (D.ϱ + 1)) :=
      fun x => hT0 (fun j => ((liftKernel ϑ.toTameChar j).ω (↑(a j), ↑(a (j + 1)))) (translateDatum x j))
    have e2 : ∀ x : D.Translations, T (TensorChain.pure (fun x_1 =>
        translateDatum x (2 * x_1) ⊗ₜ[ℂ] translateDatum x (2 * x_1 + 1)) (D.ϱ + 1)) =
        TensorChain.pure (translateDatum x) (2 * (D.ϱ + 1)) := fun x => hT0 (translateDatum x)
    simp only [e1, e2] at H
    exact H
  · intro φ
    rw [← hG3 φ]
    have h1 := congrArg (TensorChain.lift (liftInPairs fun x => (liftKernel ϑ.toTameChar x).lift) φ (D.ϱ + 1)) hFix
    refine h1.trans ?_
    rw [hwΨ]
    simp only [Finsupp.sum, map_sum, map_smul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [own_map_pure, own_lift_pure]
    rfl

end GoodDatum

end RHClosure

/-! ### Contrôles -/

assert_avoids RHClosure.own_exists_isGoodDatum_of_invariant : Data.exists_isGoodDatum_of_invariant
assert_avoids RHClosure.own_exists_isGoodDatum_of_invariant : TensorChain.liftInPairs_pure
assert_avoids RHClosure.own_comb_smul : IsAdmissibleComb.smul
assert_avoids RHClosure.own_comb_map : IsAdmissibleComb.map
assert_avoids RHClosure.own_comb_pure : IsAdmissibleComb.pure
assert_avoids RHClosure.own_thetaKernelY_omega_upsilonY : Data.thetaKernelY_omega_upsilonY
assert_avoids RHClosure.own_thetaKernelY_omega_upsilonY : pairWeil_modDatum_single
assert_avoids RHClosure.own_evaluatedDatum_out : Data.evaluatedDatum_out
assert_avoids RHClosure.own_evaluatedDatum_out : Data.thetaKernelY_omega_upsilonY

#print axioms RHClosure.own_exists_isGoodDatum_of_invariant
#print axioms RHClosure.own_comb_smul
#print axioms RHClosure.own_comb_map
#print axioms RHClosure.own_comb_pure
#print axioms RHClosure.own_thetaKernelY_omega_upsilonY
#print axioms RHClosure.own_evaluatedDatum_out

audit_external RHClosure.own_exists_isGoodDatum_of_invariant
audit_external RHClosure.own_comb_smul
audit_external RHClosure.own_comb_map
audit_external RHClosure.own_comb_pure
audit_external RHClosure.own_thetaKernelY_omega_upsilonY
audit_external RHClosure.own_evaluatedDatum_out

section StatementChecks
set_option linter.unusedVariables false
universe u1 u2 u3
example : (type_of% @RHClosure.own_comb_smul.{u1, u2}) = (type_of% @IsAdmissibleComb.smul.{u1, u2}) := rfl
example : (type_of% @RHClosure.own_comb_map.{u1, u2, u3}) = (type_of% @IsAdmissibleComb.map.{u2, u3, u1}) := rfl
example : (type_of% @RHClosure.own_comb_pure.{u1}) = (type_of% @IsAdmissibleComb.pure.{u1}) := rfl
example : (type_of% @RHClosure.own_thetaKernelY_omega_upsilonY) = (type_of% @Data.thetaKernelY_omega_upsilonY) := rfl
example : (type_of% @RHClosure.own_evaluatedDatum_out) = (type_of% @Data.evaluatedDatum_out) := rfl
example : (type_of% @RHClosure.own_exists_isGoodDatum_of_invariant) = (type_of% @Data.exists_isGoodDatum_of_invariant) := rfl
end StatementChecks
