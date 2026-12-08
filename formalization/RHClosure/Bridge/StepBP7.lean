import Bridge.StepAK
import New.Rows.RowVolume

/-!
# E515 (BP7) : volume de la chaîne = constante × volumes des relèvements, par nos preuves

Le nœud `Data.volume_iota_eq_prod_liftVolume` (New/Rows/RowVolume.lean) est ré-établi par `own_volume_iota_eq_prod_liftVolume` ;
ses entrées algébriques sont aussi ré-établies ici :
`normDet_sq_eq_pow_mul_det` (Gram : u†u = a • S), `finrank_rows_eq_finrank_goodForms` et `det_heckeOnGood_eq`
(à partir de l'égalité de traces `trace_heckeOnGood_eq`, restée externe ; déterminant = produit des valeurs propres,
sommes de puissances ⇒ mêmes valeurs propres par indépendance linéaire des caractères), le triangle abstrait
`IsTriangle.weightedChain_descent`, `eq_zero_of_weightedChain`, `inner_weightedChain_eq` (récurrences sur la longueur)
et `Data.iotaAtLevel_injective`. Restent externes : théories des relèvements thêta (Rallis), Hecke, triangle concret.
-/

open Finset Fint LinearMap Module Polynomial Matrix
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace RHClosure

theorem own_normDet_sq_eq_pow_mul_det {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [Module.Finite ℂ U]
    (u : U →ₗ[ℂ] V) (S : End ℂ U) {a : ℂ}
    (h : ∀ x y, inner ℂ (u x) (u y) = a * inner ℂ x (S y)) :
    (u.normDet : ℂ) ^ 2 = a ^ finrank ℂ U * S.det := by
  -- Gram operator u† u equals a • S
  have hgram : LinearMap.adjoint u ∘ₗ u = a • S := by
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro v
    calc inner ℂ v ((LinearMap.adjoint u ∘ₗ u) x) = inner ℂ (u v) (u x) := by
          rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      _ = a * inner ℂ v (S x) := h v x
      _ = inner ℂ v ((a • S) x) := by
          rw [LinearMap.smul_apply, inner_smul_right]
  have hsq : ((u.normDet ^ 2 : ℝ) : ℂ) = (LinearMap.adjoint u ∘ₗ u).det := LinearMap.normDet_sq u
  have hdet : (a • S).det = a ^ finrank ℂ U * S.det := LinearMap.det_smul a S
  calc (u.normDet : ℂ) ^ 2 = ((u.normDet ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    _ = (LinearMap.adjoint u ∘ₗ u).det := hsq
    _ = (a • S).det := by rw [hgram]
    _ = a ^ finrank ℂ U * S.det := hdet

example : (type_of% @own_normDet_sq_eq_pow_mul_det.{0,0}) = (type_of% @normDet_sq_eq_pow_mul_det.{0,0}) := rfl

/-- Multisets of complex numbers with the same power sums are equal. -/
theorem own_multiset_eq_of_powerSums_eq (R R' : Multiset ℂ)
    (h : ∀ k : ℕ, (R.map (· ^ k)).sum = (R'.map (· ^ k)).sum) : R = R' := by
  classical
  let S : Finset ℂ := (R + R').toFinset
  have hS : ∀ M : Multiset ℂ, M ≤ R + R' → ∀ k : ℕ,
      (M.map (· ^ k)).sum = ∑ a ∈ S, (M.count a : ℂ) * a ^ k := by
    intro M hM k
    rw [Finset.sum_multiset_map_count]
    have hsub : M.toFinset ⊆ S := by
      intro a ha
      rw [Multiset.mem_toFinset] at ha
      exact Multiset.mem_toFinset.2 (Multiset.subset_of_le hM ha)
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [nsmul_eq_mul]
    · intro a _ ha
      rw [Multiset.mem_toFinset] at ha
      rw [Multiset.count_eq_zero_of_notMem ha]; simp
  -- linear independence of the characters k ↦ a ^ k
  let v : ℂ → (Multiplicative ℕ → ℂ) := fun a ↦ ⇑(powersHom ℂ a)
  have hli : LinearIndependent ℂ v :=
    (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp _ (powersHom ℂ).injective
  have hsum : ∑ a ∈ S, ((R.count a : ℂ) - (R'.count a : ℂ)) • v a = 0 := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib]
    have h1 := hS R (Multiset.le_add_right _ _) (Multiplicative.toAdd k)
    have h2 := hS R' (Multiset.le_add_left _ _) (Multiplicative.toAdd k)
    have := h (Multiplicative.toAdd k)
    rw [h1, h2] at this
    rw [sub_eq_zero]
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (this.trans (Finset.sum_congr rfl fun a _ ↦ ?_))
    · simp [v, powersHom]
    · simp [v, powersHom]
  have hzero := (linearIndependent_iff'.1 hli) S _ hsum
  refine Multiset.ext.2 fun a ↦ ?_
  by_cases ha : a ∈ S
  · have := hzero a ha
    rw [sub_eq_zero] at this
    exact_mod_cast this
  · have hR : a ∉ R := fun hh ↦ ha (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inl hh)))
    have hR' : a ∉ R' := fun hh ↦ ha (Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inr hh)))
    rw [Multiset.count_eq_zero_of_notMem hR, Multiset.count_eq_zero_of_notMem hR']


section matrix

variable {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)

/-- det q(-A) is the product of the values q(-λ) over the eigenvalues λ (roots of the
characteristic polynomial, with multiplicity). -/
theorem own_det_aeval_neg (q : ℂ[X]) :
    (aeval (-A) q).det = (A.charpoly.roots.map (fun x ↦ q.eval (-x))).prod := by
  have hsp : A.charpoly.Splits := IsAlgClosed.splits _
  have hcard : Multiset.card A.charpoly.roots = Fintype.card n := by
    exact hsp.natDegree_eq_card_roots.symm.trans (Matrix.charpoly_natDegree_eq_dim A)
  have hq : q ∈ Submonoid.closure ({C a | a : ℂ} ∪ {X + C a | a : ℂ}) := IsAlgClosed.splits q
  induction hq using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp only [aeval_C, eval_C, Multiset.map_const', Multiset.prod_replicate, hcard]
      rw [Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one, mul_one]
    · have h1 : (aeval (-A)) (X + C a) = Matrix.scalar n a - A := by
        simp only [map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.scalar_apply,
          Matrix.smul_eq_diagonal_mul]
        rw [mul_one, neg_add_eq_sub]
      rw [h1, ← Matrix.eval_charpoly, hsp.eval_eq_prod_roots_of_monic A.charpoly_monic]
      simp only [eval_add, eval_X, eval_C]
      congr 1
      refine Multiset.map_congr rfl fun x _ ↦ ?_
      ring
  | one => simp [hcard]
  | mul x y _ _ hx hy =>
    rw [map_mul, Matrix.det_mul, hx, hy, ← Multiset.prod_map_mul]
    simp [eval_mul]

/-- tr A^m is the m-th power sum of the eigenvalues. -/
theorem own_trace_pow_eq_sum_roots (m : ℕ) :
    (A ^ m).trace = (A.charpoly.roots.map (· ^ m)).sum := by
  -- characteristic polynomial of A^m, evaluated at t, by det q(-A) with q = C t - (-X)^m
  have hchar : (A ^ m).charpoly = (A.charpoly.roots.map (fun x ↦ X - C (x ^ m))).prod := by
    apply Polynomial.funext
    intro t
    have h1 := own_det_aeval_neg A (C t - (-X) ^ m)
    have h2 : aeval (-A) (C t - (-X : ℂ[X]) ^ m) = Matrix.scalar n t - A ^ m := by
      simp only [map_sub, aeval_C, map_pow, map_neg, aeval_X, neg_neg,
        Algebra.algebraMap_eq_smul_one, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul, mul_one]
    rw [h2] at h1
    rw [Matrix.eval_charpoly, h1, eval_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ ↦ ?_)
    simp only [Function.comp, eval_sub, eval_C, eval_pow, eval_neg, eval_X, neg_neg]
  have hsp : (A ^ m).charpoly.Splits := IsAlgClosed.splits _
  have hmap : A.charpoly.roots.map (fun x ↦ X - C (x ^ m)) =
      (A.charpoly.roots.map (· ^ m)).map (fun a ↦ X - C a) := by
    rw [Multiset.map_map]; rfl
  rw [Matrix.trace_eq_sum_roots_charpoly_of_splits hsp, hchar, hmap,
    Polynomial.roots_multiset_prod_X_sub_C]

/-- Two square matrices over ℂ with the same traces of all powers have the same determinant. -/
theorem own_det_eq_of_trace_pow_eq {n' : Type*} [Fintype n'] [DecidableEq n']
    (B : Matrix n' n' ℂ) (h : ∀ m : ℕ, (A ^ m).trace = (B ^ m).trace) : A.det = B.det := by
  have hroots : A.charpoly.roots = B.charpoly.roots :=
    own_multiset_eq_of_powerSums_eq _ _ fun k ↦ by
      rw [← own_trace_pow_eq_sum_roots, ← own_trace_pow_eq_sum_roots, h k]
  rw [Matrix.det_eq_prod_roots_charpoly, Matrix.det_eq_prod_roots_charpoly B, hroots]

end matrix

/-- Endomorphisms of finite-dimensional complex spaces with the same traces of all powers have
the same determinant. -/
theorem own_linearMap_det_eq_of_trace_pow_eq {V V' : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] [AddCommGroup V'] [Module ℂ V'] [Module.Finite ℂ V']
    (f : Module.End ℂ V) (g : Module.End ℂ V')
    (h : ∀ k : ℕ, LinearMap.trace ℂ V (f ^ k) = LinearMap.trace ℂ V' (g ^ k)) :
    f.det = g.det := by
  let b := Module.finBasis ℂ V
  let b' := Module.finBasis ℂ V'
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b']
  refine own_det_eq_of_trace_pow_eq _ _ fun k ↦ ?_
  rw [LinearMap.toMatrix_pow, LinearMap.toMatrix_pow, ← LinearMap.trace_eq_matrix_trace ℂ b,
    ← LinearMap.trace_eq_matrix_trace ℂ b']
  exact h k


/-- Own version of `Data.finrank_rows_eq_finrank_goodForms`, from the trace of the identity. -/
theorem own_finrank_rows_eq_finrank_goodForms {P : Parameters} (D : Data P) (j : D.LiftIndex) :
    D.rowDim = finrank ℂ (D.goodForms (D.spaceW j)) := by
  have h := D.trace_heckeOnGood_eq D.hasRigidLabels_spaceY_zero (D.hasRigidLabels_spaceW j) 1
  rw [MonoidHom.map_one, MonoidHom.map_one, LinearMap.trace_one, LinearMap.trace_one] at h
  exact_mod_cast h

/-- Own version of `Data.det_heckeOnGood_eq`: equal traces of all powers give equal determinants. -/
theorem own_det_heckeOnGood_eq {P : Parameters} (D : Data P) {s s' : D.RowIndex → ℤˣ}
    {V : Space D.E D.RowIndex s} {V' : Space D.E D.RowIndex s'}
    [∀ v, (toHCParam s (D.paramW v)).HasGap D.h] [∀ v, (toHCParam s' (D.paramW v)).HasGap D.h]
    (o : D.HasRigidLabels V) (o' : D.HasRigidLabels V') (p : D.heckeAlgebra) :
    (D.heckeOnGood V p).det = (D.heckeOnGood V' p).det := by
  refine own_linearMap_det_eq_of_trace_pow_eq _ _ fun k ↦ ?_
  rw [← map_pow, ← map_pow]
  exact D.trace_heckeOnGood_eq o o' (p ^ k)

section triangle

open ComplexInnerProductSpace ComplexConjugate

variable {I V : Type} {F : ℕ → ℕ → Type} [∀ i n, NormedAddCommGroup (F i n)] [∀ i n,
  InnerProductSpace ℂ (F i n)] [NormedAddCommGroup V] [InnerProductSpace ℂ V] (m) (w : I → ℕ → ℕ)
  (M : ℕ → (I → ℂ) → Prop) (a : I → ∀ i n, F i n →ₗ[ℂ] F i (n + 1))
  (d : I → ∀ i n, F i (n + 1) →ₗ[ℂ] F (i + 1) n) (j : ∀ i, V →ₗᵢ[ℂ] F i 0) (G : Prop)

variable {m w M a d j G} (h : IsTriangle m w M a d j G) [∀ t n, NeZero (w t n)]
include h

theorem own_weightedChain_descent (i n : ℕ) (hi : i + n < m) : ∃ β κ, (∀ t y,
    weightedChain w a t (i + 1) n (d t i 0 (a t i 0 y)) =
      (w t n.succ / w t 1 / w t 0 / conj (β t) : ℂ) • d t i n (weightedChain w a t i (n + 1) y)) ∧
    (G → M n (κ * β) ∧ ∀ t y z, ⟪z, a t i n (weightedChain w a t i n (j i y))⟫ =
      κ t * ⟪d t i n z, weightedChain w a t (i + 1) n (j (i + 1) y)⟫) := by
  induction n with
  | zero =>
    refine ⟨1, 1, fun t y ↦ ?_, fun hG ↦ ⟨?_, fun t y z ↦ ?_⟩⟩
    · have h0 : (w t 0 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
      have h1 : (w t 1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
      show d t i 0 (a t i 0 y) = _ • d t i 0 ((w t 0 : ℂ) • a t i 0 y)
      rw [map_smul, smul_smul]
      simp only [Pi.one_apply, map_one, div_one]
      rw [div_self h1, one_div, inv_mul_cancel₀ h0, one_smul]
    · simpa using h.cost_one
    · rw [Pi.one_apply, one_mul]
      exact (h.length_one i hi t y).1 z
  | succ n ih =>
    obtain ⟨β, κ, hA, hB⟩ := ih (by omega)
    obtain ⟨β', hsq, hG'⟩ := h.square_law i n (by omega)
    -- the vector form of the square law
    have hvec : ∀ t (u : F i (n + 1)), (w t n : ℂ) • a t (i + 1) n (d t i n u) =
        (conj (β' t)⁻¹ * (w t (n + 2) : ℂ)) • d t i (n + 1) (a t i (n + 1) u) := by
      intro t u
      refine ext_inner_left ℂ fun z ↦ ?_
      rw [inner_smul_right, inner_smul_right]
      exact hsq t u z
    -- first part: the descent identity at n + 1
    have hA' : ∀ t y, weightedChain w a t (i + 1) (n + 1) (d t i 0 (a t i 0 y)) =
        (w t (n + 1).succ / w t 1 / w t 0 / conj ((β * β') t) : ℂ) •
          d t i (n + 1) (weightedChain w a t i (n + 1 + 1) y) := by
      intro t y
      have e1 : weightedChain w a t (i + 1) (n + 1) (d t i 0 (a t i 0 y)) =
          (w t n : ℂ) • a t (i + 1) n (weightedChain w a t (i + 1) n (d t i 0 (a t i 0 y))) := rfl
      have e2 : weightedChain w a t i (n + 1 + 1) y =
          (w t (n + 1) : ℂ) • a t i (n + 1) (weightedChain w a t i (n + 1) y) := rfl
      rw [e1, hA t y, map_smul, smul_comm, hvec, smul_smul, e2, map_smul, smul_smul]
      congr 1
      simp only [Pi.mul_apply, map_mul, map_inv₀, Nat.succ_eq_add_one]
      ring
    refine ⟨β * β', ?_⟩
    by_cases hG : G
    · obtain ⟨hβ'M, κ', hκ'M, hx⟩ := hG' hG
      obtain ⟨hMn, hBn⟩ := hB hG
      refine ⟨κ * κ', hA', fun _ ↦ ⟨?_, fun t y z ↦ ?_⟩⟩
      · have h2 := h.cost_mul (h.cost_mul hMn hβ'M le_rfl) hκ'M (le_refl _)
        have e : κ * κ' * (β * β') = κ * β * β' * κ' := by ring
        rw [e]; exact h2
      · obtain ⟨x, hx1, hx2⟩ := hx t z
        set Y := weightedChain w a t (i + 1) n (j (i + 1) y) with hY
        have s1 : ⟪z, a t i (n + 1) (weightedChain w a t i (n + 1) (j i y))⟫ =
            ⟪x, weightedChain w a t i (n + 1) (j i y)⟫ := by
          rw [← inner_conj_symm z, hx1, inner_conj_symm]
        have e3 : weightedChain w a t i (n + 1) (j i y) =
            (w t n : ℂ) • a t i n (weightedChain w a t i n (j i y)) := rfl
        have e4 : weightedChain w a t (i + 1) (n + 1) (j (i + 1) y) =
            (w t n : ℂ) • a t (i + 1) n Y := rfl
        rw [s1, e3, inner_smul_right, hBn t y x, hx2 Y, e4, inner_smul_right]
        simp only [Pi.mul_apply]
        ring
    · exact ⟨κ, hA', fun g ↦ (hG g).elim⟩

theorem own_eq_zero_of_weightedChain {t : I} : ∀ n i, i + n ≤ m → ∀ y,
    weightedChain w a t i n (j i y) = 0 → y = 0 := by
  intro n
  induction n with
  | zero =>
    intro i _ y hy
    -- the chain of length 0 is the identity and j i is an isometry
    have hy' : j i y = 0 := hy
    have : ‖y‖ = 0 := by rw [← LinearIsometry.norm_map (j i) y, hy', norm_zero]
    exact norm_eq_zero.1 this
  | succ n ih =>
    intro i hi y hy
    obtain ⟨β, κ, hA, -⟩ := own_weightedChain_descent h i n (by omega)
    obtain ⟨hdj, v, hv, hv0⟩ := h.length_one i (by omega) t y
    -- the descended vector is the image of v and is killed by the shorter chain
    have h1 : weightedChain w a t (i + 1) n (j (i + 1) v) = 0 := by
      rw [hv, hA t (j i y), hy, map_zero, smul_zero]
    exact hv0 (ih (i + 1) (by omega) v h1)

theorem own_inner_weightedChain_eq (hG : G) {U : Type*} [AddCommGroup U] [Module ℂ U] {s : U → V}
    (S : I → ℕ → End ℂ U)
    (hS : ∀ i < m, ∀ t x y, w t 0 * ⟪a t i 0 (j i x), a t i 0 (j i (s y))⟫ = ⟪x, s (S t i y)⟫) :
    ∀ n i, i + n = m → ∃ κ, M (n * n) κ ∧ ∀ t, ∃ T : End ℂ U, T.det = ∏ k ∈ Ico i m, (S t k).det ∧
      ∀ x y, ⟪weightedChain w a t i n (j i x), weightedChain w a t i n (j i (s y))⟫ =
        κ t * (w t 0 * w t 1 ^ n / w t n) * ⟪x, s (T y)⟫ := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have him : i = m := by omega
    refine ⟨1, by simpa using h.cost_one, fun t ↦ ⟨1, ?_, fun x y ↦ ?_⟩⟩
    · rw [him, Finset.Ico_self, Finset.prod_empty, map_one]
    · have h0 : (w t 0 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
      show ⟪j i x, j i (s y)⟫ = _
      rw [LinearIsometry.inner_map_map, pow_zero, Pi.one_apply, mul_one,
        div_self h0, one_mul, one_mul]
      rfl
  | succ n ih =>
    intro i hi
    obtain ⟨κ0, hM0, hT0⟩ := ih (i + 1) (by omega)
    obtain ⟨β, κd, hA, hB⟩ := own_weightedChain_descent h i n (by omega)
    obtain ⟨hMd, hBd⟩ := hB hG
    refine ⟨κd * β * κ0, ?_, fun t ↦ ?_⟩
    · have := h.cost_mul hMd hM0 (N := (n + 1) * (n + 1)) (by nlinarith)
      exact this
    obtain ⟨T0, hdet0, hT0'⟩ := hT0 t
    refine ⟨S t i * T0, ?_, fun x y ↦ ?_⟩
    · rw [map_mul, hdet0, Finset.prod_eq_prod_Ico_succ_bot (by omega : i < m)]
    · by_cases hx : x = 0
      · rw [hx, map_zero, map_zero, inner_zero_left, inner_zero_left, mul_zero]
      obtain ⟨hdj, v, hv, hv0⟩ := h.length_one i (by omega) t x
      have hvne : v ≠ 0 := fun h0 ↦ hx (hv0 h0)
      have hWv : weightedChain w a t (i + 1) n (j (i + 1) v) ≠ 0 := fun h0 ↦
        hvne (own_eq_zero_of_weightedChain h n (i + 1) (by omega) v h0)
      have hwn : (w t n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
      have hw0 : (w t 0 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
      have hw1 : (w t 1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
      have hwn1 : (w t (n + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
      -- the descent constant c is nonzero, since the descended vector is nonzero
      have hcA := hA t (j i x)
      rw [← hv] at hcA
      have hc0 : (w t n.succ / w t 1 / w t 0 / conj (β t) : ℂ) ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hcA
        exact hWv hcA
      have hβ : β t ≠ 0 := by
        intro h0
        apply hc0
        rw [h0, map_zero, div_zero]
      have hd : d t i n (weightedChain w a t i (n + 1) (j i x)) =
          (w t n.succ / w t 1 / w t 0 / conj (β t) : ℂ)⁻¹ •
            weightedChain w a t (i + 1) n (j (i + 1) v) := by
        rw [hcA, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      -- P is the image of the shorter chain under the first arrow
      set P := a t i n (weightedChain w a t i n (j i x)) with hP
      have eP : weightedChain w a t i (n + 1) (j i x) = (w t n : ℂ) • P := rfl
      have e5 : weightedChain w a t i (n + 1) (j i (s y)) =
          (w t n : ℂ) • a t i n (weightedChain w a t i n (j i (s y))) := rfl
      have hdP : d t i n P = ((w t n : ℂ) * (w t n.succ / w t 1 / w t 0 / conj (β t) : ℂ))⁻¹ •
          weightedChain w a t (i + 1) n (j (i + 1) v) := by
        have h1 : d t i n (weightedChain w a t i (n + 1) (j i x)) = (w t n : ℂ) • d t i n P := by
          rw [eP, map_smul]
        rw [h1] at hd
        have h2 := congrArg (fun z ↦ ((w t n : ℂ))⁻¹ • z) hd
        simp only [smul_smul, inv_mul_cancel₀ hwn, one_smul] at h2
        rw [h2, mul_inv, mul_comm]
      -- the inner product of the descended vectors, back on V
      have hv' : ⟪v, s (T0 y)⟫ = (w t 0 : ℂ)⁻¹ * ⟪x, s (S t i (T0 y))⟫ := by
        calc ⟪v, s (T0 y)⟫ = ⟪j (i + 1) v, j (i + 1) (s (T0 y))⟫ :=
              (LinearIsometry.inner_map_map _ _ _).symm
          _ = ⟪d t i 0 (a t i 0 (j i x)), j (i + 1) (s (T0 y))⟫ := by rw [hv]
          _ = ⟪a t i 0 (j i x), a t i 0 (j i (s (T0 y)))⟫ :=
              ((h.length_one i (by omega) t (s (T0 y))).1 (a t i 0 (j i x))).symm
          _ = (w t 0 : ℂ)⁻¹ * ⟪x, s (S t i (T0 y))⟫ := by
              rw [← hS i (by omega) t x (T0 y)]; field_simp
      rw [eP, e5, inner_smul_left, inner_smul_right, hBd t (s y) P, hdP, inner_smul_left,
        hT0' v y, hv']
      simp only [Pi.mul_apply, Module.End.mul_apply, map_mul, map_inv₀, map_div₀, map_natCast,
        Nat.succ_eq_add_one, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hβ' : conj (β t) ≠ 0 := by simpa using hβ
      field_simp
      ring

end triangle

/-- Own version of `Data.iotaAtLevel_injective`. -/
theorem own_iotaAtLevel_injective {P : Parameters} (D : Data P) (ϑ : D.MFoldTwist) :
    Function.Injective (D.iotaAtLevel ϑ.toTameChar) := by
  rw [injective_iff_map_eq_zero]
  intro y e
  have hin := D.inner_iotaAtLevel ϑ y y
  rw [e, inner_zero_left] at hin
  have hidx0 : (stdLevelIndex (levelOf (D.levelPlaces ϑ.toTameChar).placeAt
      (Data.lastResLevel ϑ.toTameChar)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (relIndex_ne_zero_of_isLevel _)
  have hcard0 : (Fintype.card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hself : inner ℂ (weightedChain (Data.triangleOrder false) (D.triLift false) ϑ 0 D.m y.1)
      (weightedChain (Data.triangleOrder false) (D.triLift false) ϑ 0 D.m y.1) = 0 := by
    have := hin.symm
    rcases mul_eq_zero.1 this with h1 | h1
    · exact (mul_ne_zero hidx0 hcard0 h1).elim
    · exact h1
  have hu := inner_self_eq_zero.1 hself
  exact own_eq_zero_of_weightedChain (Data.exists_isTriangle (D := D) false).choose_spec D.m 0
    (by omega) y hu

theorem own_volume_iota_eq_prod_liftVolume {P : Parameters} (D : Data P) :
    ∃ c, D.CostsSquares (D.m * D.m) c ∧ ∀ ϑ, D.𝔷 ϑ ≠ 0 ∧
      D.𝔷 ϑ = ‖c ϑ‖ ^ D.rowDim * ∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j := by
  -- (1) constants of the single lifts (heavy input: theta lift + Rallis inner product)
  choose! A hA H using (@Data.auxLift_injective_and_hasSum_inner _ D ⟨·, ·⟩)
  -- (2) constants of the first arrows of the triangle
  choose! C _ g using D.hasSum_inner_triLift false
  -- (3) Hecke operators p ϑ i realising both Gram forms (heavy input)
  choose! p e e' using fun (ϑ : D.MFoldTwist) i h ↦
    D.exists_common_hecke_rallis (ϑ.pow _) _ (a' := _ * (D.auxPair ϑ 1).gramFactor)
    (V := D.spaceY 0) (fun _ ↦ (g i h ϑ · _)) (H (i + 1) (by simpa) _).2
  -- (4) the triangle and its chain Gram formula (heavy input exists_isTriangle)
  choose κ hκ T hT K using own_inner_weightedChain_eq (Data.exists_isTriangle (D := D) false).choose_spec
    rfl (fun ϑ i ↦ C i • D.heckeOnGood _ _)
    (fun i h ϑ x ↦ (e ϑ i h x ·.1 |>.trans (inner_smul_right ..).symm)) _ _ (zero_add _)
  -- (5) index of the last level
  obtain ⟨γ, l, hidx⟩ := D.stdLevelIndex_lastResLevel_eq
  -- volume of a single lift
  have hvol : ∀ (ϑ : D.MFoldTwist) (i : ℕ), i < D.m → D.liftVolume ϑ (i + 1) =
      (A (i + 1) * (D.auxPair ϑ.toTameChar 1).gramFactor) ^ D.rowDim *
        (D.heckeOnGood (D.spaceY 0) (p ϑ i)).det := by
    intro ϑ i hi
    have hmem : i + 1 ∈ D.LiftIndex := ⟨by omega, by omega⟩
    have h1 := own_normDet_sq_eq_pow_mul_det (D.goodLift (ϑ.pow (i + 1)) (i + 1))
      (D.heckeOnGood (D.spaceW (i + 1)) (p ϑ i))
      (a := A (i + 1) * (D.auxPair ϑ.toTameChar 1).gramFactor) (fun x y ↦ e' ϑ i hi x.1 y.1)
    have h2 : D.rowDim = finrank ℂ (D.goodForms (D.spaceW (i + 1))) :=
      own_finrank_rows_eq_finrank_goodForms D ⟨i + 1, hmem⟩
    have h3 := own_det_heckeOnGood_eq D (D.hasRigidLabels_spaceW ⟨i + 1, hmem⟩)
      D.hasRigidLabels_spaceY_zero (p ϑ i)
    have h3' : LinearMap.det ((D.heckeOnGood (D.spaceW (i + 1))) (p ϑ i)) =
        LinearMap.det ((D.heckeOnGood (D.spaceY 0)) (p ϑ i)) := h3
    calc D.liftVolume ϑ (i + 1)
        = ((D.goodLift (ϑ.pow (i + 1)) (i + 1)).normDet : ℂ) ^ 2 := rfl
      _ = (A (i + 1) * (D.auxPair ϑ.toTameChar 1).gramFactor) ^ finrank ℂ (D.goodForms (D.spaceW (i + 1))) *
            LinearMap.det ((D.heckeOnGood (D.spaceW (i + 1))) (p ϑ i)) := h1
      _ = (A (i + 1) * (D.auxPair ϑ.toTameChar 1).gramFactor) ^ D.rowDim *
            LinearMap.det ((D.heckeOnGood (D.spaceY 0)) (p ϑ i)) := by rw [h3', ← h2]
  -- volume of the chain
  have hΘ : ∀ ϑ : D.MFoldTwist, D.𝔷 ϑ =
      ((↑(stdLevelIndex (levelOf (D.levelPlaces ϑ.toTameChar).placeAt (Data.lastResLevel ϑ.toTameChar))) :
          ℂ) * ↑(Fintype.card (WeylIndex (D.Y D.m) D.columnsY)) *
        (κ ϑ * (↑(Data.triangleOrder false ϑ 0) * ↑(Data.triangleOrder false ϑ 1) ^ D.m /
          ↑(Data.triangleOrder false ϑ D.m)))) ^ D.rowDim * (T ϑ).det := by
    intro ϑ
    have h1 := own_normDet_sq_eq_pow_mul_det (D.Θ ϑ) (T ϑ)
      (a := (↑(stdLevelIndex (levelOf (D.levelPlaces ϑ.toTameChar).placeAt
          (Data.lastResLevel ϑ.toTameChar))) : ℂ) * ↑(Fintype.card (WeylIndex (D.Y D.m) D.columnsY)) *
        (κ ϑ * (↑(Data.triangleOrder false ϑ 0) * ↑(Data.triangleOrder false ϑ 1) ^ D.m /
          ↑(Data.triangleOrder false ϑ D.m))))
      (fun x y ↦ by
        have hi := D.inner_iotaAtLevel ϑ x.1 y.1
        have hk := K ϑ x.1 y
        have hk' : inner ℂ ((weightedChain (Data.triangleOrder false) (D.triLift false) ϑ 0 D.m) x.1.1)
            ((weightedChain (Data.triangleOrder false) (D.triLift false) ϑ 0 D.m) y.1.1) =
            κ ϑ * (↑(Data.triangleOrder false ϑ 0) * ↑(Data.triangleOrder false ϑ 1) ^ D.m /
              ↑(Data.triangleOrder false ϑ D.m)) * inner ℂ x ((T ϑ) y) := hk
        calc inner ℂ ((D.Θ ϑ) x) ((D.Θ ϑ) y)
            = _ * _ * inner ℂ ((weightedChain (Data.triangleOrder false) (D.triLift false) ϑ 0 D.m) x.1.1)
              ((weightedChain (Data.triangleOrder false) (D.triLift false) ϑ 0 D.m) y.1.1) := hi
          _ = _ := by rw [hk']; ring)
    exact h1
  -- a nonnegative real number viewed in ℂ equals the cast of its norm
  have hreal : ∀ r : ℝ, 0 ≤ r → (r : ℂ) = ((‖(r : ℂ)‖ : ℝ) : ℂ) := by
    intro r hr
    rw [Complex.norm_real, Real.norm_of_nonneg hr]
  -- the constant part of c
  set c0 : ℂ := (∏ i ∈ range D.m, C i / A (i + 1)) *
    ↑(Fintype.card (WeylIndex (D.Y D.m) D.columnsY)) * γ with hc0
  have hf : D.CostsSquares 0 (fun ϑ : D.MFoldTwist ↦
      c0 * (↑(Fintype.card (D.𝔪 ϑ.toTameChar 0).ResRing) : ℂ) ^ l) := by
    refine Data.CostsSquares.of_norm_sq_eq_mul_card_zpow 0 (‖c0‖ ^ 2) (l * 2) ?_
    intro ϑ
    rw [norm_mul, norm_zpow, Complex.norm_natCast, mul_pow]
    congr 1
    rw [← zpow_natCast, ← _root_.zpow_mul]
    rfl
  refine ⟨fun ϑ ↦ κ ϑ * (c0 * (↑(Fintype.card (D.𝔪 ϑ.toTameChar 0).ResRing) : ℂ) ^ l),
    hκ.mul hf (le_of_eq (Nat.add_zero _)), fun ϑ ↦ ⟨?_, ?_⟩⟩
  · -- nonvanishing: the chain is injective on rows
    have hker : LinearMap.ker (D.Θ ϑ) = ⊥ :=
      LinearMap.ker_eq_bot.2 ((own_iotaAtLevel_injective D ϑ).comp Subtype.coe_injective)
    have hnd : (D.Θ ϑ).normDet ≠ 0 := fun h0 ↦
      (LinearMap.normDet_eq_zero_iff_ker_ne_bot.1 h0) hker
    show ((D.Θ ϑ).normDet : ℂ) ^ 2 ≠ 0
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hnd)
  · -- the equality of volumes
    -- notation: δ, Nl and the three weights, all nonzero or opaque
    set δ : ℂ := (D.auxPair ϑ.toTameChar 1).gramFactor with hδ
    set Nl : ℂ := (↑(Fintype.card (D.𝔪 ϑ.toTameChar 0).ResRing) : ℂ) ^ l with hNl
    have hw0 : ((Data.triangleOrder false ϑ 0 : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (NeZero.ne _)
    have hw1 : ((Data.triangleOrder false ϑ 1 : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (NeZero.ne _)
    have hwm : ((Data.triangleOrder false ϑ D.m : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (NeZero.ne _)
    -- products over the m rows
    have hPA : ∏ i ∈ range D.m, A (i + 1) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i hi
      have := Finset.mem_range.1 hi
      exact hA _ ⟨by omega, by omega⟩
    have hdiv : ∏ i ∈ range D.m, C i / A (i + 1) =
        (∏ i ∈ range D.m, C i) / ∏ i ∈ range D.m, A (i + 1) := by
      rw [Finset.prod_div_distrib]
    have hAδ : ∏ i ∈ range D.m, (A (i + 1) * δ) = (∏ i ∈ range D.m, A (i + 1)) * δ ^ D.m := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    -- (a) determinant of T
    have hdetT : (T ϑ).det = (∏ i ∈ range D.m, C i) ^ D.rowDim *
        ∏ i ∈ range D.m, (D.heckeOnGood (D.spaceY 0) (p ϑ i)).det := by
      rw [hT ϑ, ← Finset.range_eq_Ico]
      have : ∀ i ∈ range D.m, (C i • D.heckeOnGood (D.spaceY 0) (p ϑ i)).det =
          C i ^ D.rowDim * (D.heckeOnGood (D.spaceY 0) (p ϑ i)).det :=
        fun i _ ↦ LinearMap.det_smul _ _
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_pow]
    -- (b) product of the lift volumes
    have hIcc : Icc 1 D.m = Ico 1 (D.m + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
    have hlv : ∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j = (∏ i ∈ range D.m, (A (i + 1) * δ)) ^ D.rowDim *
        ∏ i ∈ range D.m, (D.heckeOnGood (D.spaceY 0) (p ϑ i)).det := by
      rw [hIcc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
      have : ∀ i ∈ range D.m, D.liftVolume ϑ (1 + i) = (A (i + 1) * δ) ^ D.rowDim *
          (D.heckeOnGood (D.spaceY 0) (p ϑ i)).det := by
        intro i hi
        rw [add_comm]
        exact hvol ϑ i (Finset.mem_range.1 hi)
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_pow]
    -- (c) the constant identity
    have hid := hidx ϑ
    dsimp only at hid
    have hkey : ((↑(stdLevelIndex (levelOf (D.levelPlaces ϑ.toTameChar).placeAt
          (Data.lastResLevel ϑ.toTameChar))) : ℂ) * ↑(Fintype.card (WeylIndex (D.Y D.m) D.columnsY)) *
        (κ ϑ * (↑(Data.triangleOrder false ϑ 0) * ↑(Data.triangleOrder false ϑ 1) ^ D.m /
          ↑(Data.triangleOrder false ϑ D.m)))) * ∏ i ∈ range D.m, C i =
        (κ ϑ * (c0 * Nl)) * ∏ i ∈ range D.m, (A (i + 1) * δ) := by
      rw [hid, hAδ, hc0, hdiv]
      field_simp
      ring
    -- (d) the identity in ℂ
    have hcomplex : D.𝔷 ϑ = (κ ϑ * (c0 * Nl)) ^ D.rowDim * ∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j := by
      rw [hΘ ϑ, hdetT, hlv]
      calc _ = (((↑(stdLevelIndex (levelOf (D.levelPlaces ϑ.toTameChar).placeAt
          (Data.lastResLevel ϑ.toTameChar))) : ℂ) * ↑(Fintype.card (WeylIndex (D.Y D.m) D.columnsY)) *
          (κ ϑ * (↑(Data.triangleOrder false ϑ 0) * ↑(Data.triangleOrder false ϑ 1) ^ D.m /
            ↑(Data.triangleOrder false ϑ D.m)))) * ∏ i ∈ range D.m, C i) ^ D.rowDim *
          ∏ i ∈ range D.m, (D.heckeOnGood (D.spaceY 0) (p ϑ i)).det := by
            rw [mul_pow]; ring
        _ = ((κ ϑ * (c0 * Nl)) * ∏ i ∈ range D.m, (A (i + 1) * δ)) ^ D.rowDim *
          ∏ i ∈ range D.m, (D.heckeOnGood (D.spaceY 0) (p ϑ i)).det := by rw [hkey]
        _ = _ := by rw [mul_pow]; ring
    -- (e) pass to norms: both volumes are nonnegative reals
    have hz : D.𝔷 ϑ = (((D.Θ ϑ).normDet ^ 2 : ℝ) : ℂ) := by
      show ((D.Θ ϑ).normDet : ℂ) ^ 2 = _
      push_cast; rfl
    have hP : ∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j =
        ((∏ j ∈ Icc 1 D.m, ((D.goodLift (ϑ.pow j) j).normDet ^ 2 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      show ((D.goodLift (ϑ.pow j) j).normDet : ℂ) ^ 2 = _
      push_cast; rfl
    have hP0 : 0 ≤ ∏ j ∈ Icc 1 D.m, ((D.goodLift (ϑ.pow j) j).normDet ^ 2 : ℝ) :=
      Finset.prod_nonneg fun j _ ↦ sq_nonneg _
    have hnorm : ‖D.𝔷 ϑ‖ = ‖κ ϑ * (c0 * Nl)‖ ^ D.rowDim *
        ‖∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j‖ := by
      rw [hcomplex, norm_mul, norm_pow]
    have hz' : D.𝔷 ϑ = ((‖D.𝔷 ϑ‖ : ℝ) : ℂ) := by
      rw [hz]; exact hreal _ (sq_nonneg _)
    have hP' : ∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j =
        ((‖∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j‖ : ℝ) : ℂ) := by
      rw [hP]; exact hreal _ hP0
    calc D.𝔷 ϑ = ((‖D.𝔷 ϑ‖ : ℝ) : ℂ) := hz'
      _ = (((‖κ ϑ * (c0 * Nl)‖ ^ D.rowDim *
        ‖∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j‖ : ℝ)) : ℂ) := by rw [hnorm]
      _ = _ := by rw [Complex.ofReal_mul, Complex.ofReal_pow, ← hP']

end RHClosure

/- Statements identical to the originals (universes instantiated at 0 where they are bound). -/
example : (type_of% @RHClosure.own_volume_iota_eq_prod_liftVolume) =
    (type_of% @Data.volume_iota_eq_prod_liftVolume) := rfl
example : (type_of% @RHClosure.own_normDet_sq_eq_pow_mul_det.{0, 0}) =
    (type_of% @normDet_sq_eq_pow_mul_det.{0, 0}) := rfl
example : (type_of% @RHClosure.own_finrank_rows_eq_finrank_goodForms) =
    (type_of% @Data.finrank_rows_eq_finrank_goodForms) := rfl
example : (type_of% @RHClosure.own_det_heckeOnGood_eq) = (type_of% @Data.det_heckeOnGood_eq) := rfl
example : (type_of% @RHClosure.own_iotaAtLevel_injective) = (type_of% @Data.iotaAtLevel_injective) := rfl
example : (type_of% @RHClosure.own_weightedChain_descent) = (type_of% @IsTriangle.weightedChain_descent) := rfl
example : (type_of% @RHClosure.own_eq_zero_of_weightedChain) =
    (type_of% @IsTriangle.eq_zero_of_weightedChain) := rfl
example : (type_of% @RHClosure.own_inner_weightedChain_eq.{0}) =
    (type_of% @IsTriangle.inner_weightedChain_eq.{0}) := rfl

assert_avoids RHClosure.own_volume_iota_eq_prod_liftVolume : Data.volume_iota_eq_prod_liftVolume normDet_sq_eq_pow_mul_det Data.finrank_rows_eq_finrank_goodForms Data.det_heckeOnGood_eq
assert_avoids RHClosure.own_normDet_sq_eq_pow_mul_det : normDet_sq_eq_pow_mul_det
assert_avoids RHClosure.own_finrank_rows_eq_finrank_goodForms : Data.finrank_rows_eq_finrank_goodForms
assert_avoids RHClosure.own_det_heckeOnGood_eq : Data.det_heckeOnGood_eq charpoly_eq_mul_of_trace_pow_add
assert_avoids RHClosure.own_iotaAtLevel_injective : Data.iotaAtLevel_injective IsTriangle.eq_zero_of_weightedChain
assert_avoids RHClosure.own_weightedChain_descent : IsTriangle.weightedChain_descent
assert_avoids RHClosure.own_eq_zero_of_weightedChain : IsTriangle.eq_zero_of_weightedChain IsTriangle.weightedChain_descent
assert_avoids RHClosure.own_inner_weightedChain_eq : IsTriangle.inner_weightedChain_eq IsTriangle.weightedChain_descent IsTriangle.eq_zero_of_weightedChain
assert_avoids RHClosure.own_linearMap_det_eq_of_trace_pow_eq : charpoly_eq_mul_of_trace_pow_add

#print axioms RHClosure.own_volume_iota_eq_prod_liftVolume
#print axioms RHClosure.own_normDet_sq_eq_pow_mul_det
#print axioms RHClosure.own_finrank_rows_eq_finrank_goodForms
#print axioms RHClosure.own_det_heckeOnGood_eq
#print axioms RHClosure.own_iotaAtLevel_injective
#print axioms RHClosure.own_weightedChain_descent
#print axioms RHClosure.own_eq_zero_of_weightedChain
#print axioms RHClosure.own_inner_weightedChain_eq
#print axioms RHClosure.own_linearMap_det_eq_of_trace_pow_eq

audit_external RHClosure.own_normDet_sq_eq_pow_mul_det
audit_external RHClosure.own_linearMap_det_eq_of_trace_pow_eq
audit_external RHClosure.own_weightedChain_descent
audit_external RHClosure.own_eq_zero_of_weightedChain
audit_external RHClosure.own_inner_weightedChain_eq
audit_external RHClosure.own_iotaAtLevel_injective
audit_external RHClosure.own_finrank_rows_eq_finrank_goodForms
audit_external RHClosure.own_det_heckeOnGood_eq
audit_external RHClosure.own_volume_iota_eq_prod_liftVolume
