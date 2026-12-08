import New.Selmer.FitTwistsExist
import Bridge.StepAK
import Bridge.StepBJ1
import Bridge.StepBK1

/-!
# E515 (BP8) : l'existence des twists à congruences bornées, `exists_isFitFamily`

Définitions, structures et instances du paquet externe GRH (Levent Alpöge avec Claude, Apache 2.0) gardées ;
le théorème `exists_isFitFamily` n'est pas appelé.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
open Submodule Data Polynomial Multiset Finset Real NumberField

namespace RHClosure

theorem own_sum_padicVal_log_le (T : Finset ℕ) (hT : ∀ l ∈ T, Nat.Prime l) (a : ℕ) :
    ∑ l ∈ T, (padicValNat l a : ℝ) * Real.log l ≤ log⁺ (a : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [padicValNat_zero_right, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
    exact Real.posLog_nonneg
  have h1 : ∀ l ∈ T, (padicValNat l a : ℝ) * Real.log l = (a.factorization l : ℝ) * Real.log l := by
    intro l hl
    rw [Nat.factorization_def a (hT l hl)]
  have h2 : ∑ l ∈ T, (padicValNat l a : ℝ) * Real.log l ≤
      ∑ l ∈ T ∪ a.primeFactors, (a.factorization l : ℝ) * Real.log l := by
    rw [Finset.sum_congr rfl h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left ?_
    intro l _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg l)
  have h3 : ∑ l ∈ T ∪ a.primeFactors, (a.factorization l : ℝ) * Real.log l
      = ∑ l ∈ a.primeFactors, (a.factorization l : ℝ) * Real.log l := by
    symm
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro l _ hl
    have : a.factorization l = 0 := Finsupp.notMem_support_iff.1 (by simpa using hl)
    simp [this]
  have h4 : Real.log a = ∑ l ∈ a.primeFactors, (a.factorization l : ℝ) * Real.log l := by
    rw [Real.log_nat_eq_sum_factorization a]
    rfl
  calc _ ≤ _ := h2
    _ = Real.log a := by rw [h3, h4]
    _ = _ := (Real.log_of_nat_eq_posLog).symm


theorem own_sum_half_pow_log_le (T : Finset ℕ) :
    ∑ l ∈ T, ((1 / 2 : ℝ) ^ l) * Real.log l ≤ 2 := by
  have h1 : ∀ l ∈ T, ((1 / 2 : ℝ) ^ l) * Real.log l ≤ (l : ℝ) * (1 / 2 : ℝ) ^ l := by
    intro l _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.log_le_self (Nat.cast_nonneg l)) (by positivity)
  have hs : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) ((1 / 2) / (1 - 1 / 2) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num [abs_of_pos])
  have h2 : ∑ l ∈ T, (l : ℝ) * (1 / 2 : ℝ) ^ l ≤ (1 / 2) / (1 - 1 / 2) ^ 2 :=
    sum_le_hasSum T (fun n _ => by positivity) hs
  calc _ ≤ ∑ l ∈ T, (l : ℝ) * (1 / 2 : ℝ) ^ l := Finset.sum_le_sum h1
    _ ≤ _ := h2
    _ = 2 := by norm_num

theorem own_sum_crudeUnit_log_le {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ l ∈ T, Nat.Prime l) :
    ∑ l ∈ T, ((crudeUnit l D : NNReal) : ℝ) * Real.log l ≤ log⁺ (D.chosenGroupOrder : ℝ) + 2 := by
  have e : ∀ l, ((crudeUnit l D : NNReal) : ℝ) * Real.log l =
      (padicValNat l D.chosenGroupOrder : ℝ) * Real.log l + ((1 / 2 : ℝ) ^ l) * Real.log l := by
    intro l
    simp only [crudeUnit, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    ring
  simp only [e, Finset.sum_add_distrib]
  exact add_le_add (own_sum_padicVal_log_le T hT _) (own_sum_half_pow_log_le T)


/-- the integer `X` of the odd-Sha bound, as used in `rowBudget`. -/
noncomputable abbrev shaX {P : Parameters} (D : Data P) : ℕ :=
  (exists_length_shaOdd_le _ D.t _ D.algebraMap_mem_cycloField).choose

theorem own_rowBudget_eq {P : Parameters} (D : Data P) (l : ℕ) :
    ((rowBudget D l : NNReal) : ℝ) =
      (D.h₂ : ℝ) ^ 27 * (((crudeUnit l D : NNReal) : ℝ) + (padicValNat l (shaX D) : ℝ)) +
      4 * (D.f : ℝ) * (10 ^ 6 * ((D.m : ℝ) / D.k * ((D.b₁ : ℝ) * (padicValNat l D.gProd : ℝ) +
        (padicValNat l ((2 * D.b₁).factorial *
          (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^ D.h₂ ^ 3) : ℝ)))) := by
  unfold rowBudget _root_.loss lambdaLoss
  push_cast
  ring

theorem own_sum_rowBudget_log_eq {P : Parameters} (D : Data P) (T : Finset ℕ) :
    ∑ l ∈ T, ((rowBudget D l : NNReal) : ℝ) * Real.log l =
      (D.h₂ : ℝ) ^ 27 * (∑ l ∈ T, ((crudeUnit l D : NNReal) : ℝ) * Real.log l +
        ∑ l ∈ T, (padicValNat l (shaX D) : ℝ) * Real.log l) +
      4 * (D.f : ℝ) * (10 ^ 6 * ((D.m : ℝ) / D.k * ((D.b₁ : ℝ) *
        ∑ l ∈ T, (padicValNat l D.gProd : ℝ) * Real.log l +
        ∑ l ∈ T, (padicValNat l ((2 * D.b₁).factorial *
          (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^ D.h₂ ^ 3) : ℝ) *
            Real.log l))) := by
  simp only [own_rowBudget_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring


section numberfield
open NumberField

theorem own_finrank_eq_two_mul_card (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K] :
    Module.finrank ℚ K = 2 * Fintype.card (InfinitePlace K) := by
  rw [← InfinitePlace.sum_mult_eq]
  simp only [IsTotallyComplex.mult_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

theorem own_abs_discr_eq (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K] :
    (|discr K| : ℝ) = (rootDiscr K ^ Fintype.card (InfinitePlace K)) ^ 2 := by
  rw [← pow_mul, mul_comm, ← own_finrank_eq_two_mul_card, rootDiscr_def]
  have h := (Real.rpow_inv_natCast_pow (x := ((|discr K| : ℤ) : ℝ)) (Int.cast_nonneg (abs_nonneg _))
    (Module.finrank_pos (R := ℚ) (M := K)).ne').symm
  rw [Int.cast_abs] at h ⊢
  exact h

end numberfield

section budget
open NumberField

/-- the product of `k` over `(b - a, b + a]` is at most `(b + a)^(2a)`. -/
theorem own_prod_Ioc_le (b a : ℕ) :
    (∏ k ∈ Finset.Ioc (b - a) (b + a), k) ≤ (b + a) ^ (a + a) := by
  have h1 : (∏ k ∈ Finset.Ioc (b - a) (b + a), k) ≤ ∏ _k ∈ Finset.Ioc (b - a) (b + a), (b + a) :=
    Finset.prod_le_prod (fun k hk => (Finset.mem_Ioc.1 hk).2)
  rw [Finset.prod_const, Nat.card_Ioc] at h1
  refine h1.trans ?_
  rcases Nat.eq_zero_or_pos (b + a) with h0 | h0
  · have : b = 0 ∧ a = 0 := by omega
    obtain ⟨rfl, rfl⟩ := this
    simp
  · exact Nat.pow_le_pow_right h0 (by omega)

theorem own_posLog_shaX_le {P : Parameters} (D : Data P) :
    log⁺ (shaX D : ℝ) ≤ Real.log (2 ^ (4 * (D.cycloConductor + D.t + 3) ^ 27) *
      (2 ^ (2 * Fintype.card (InfinitePlace D.E)) *
        (rootDiscr D.E ^ Fintype.card (InfinitePlace D.E)) ^ 2) ^
        (2 * Fintype.card (InfinitePlace D.E) + 1)) := by
  obtain ⟨hne, hle, -⟩ := (exists_length_shaOdd_le _ D.t _ D.algebraMap_mem_cycloField).choose_spec
  have hcn : classNumber D.E ≤ (2 ^ Module.finrank ℚ D.E * (discr D.E).natAbs) ^
      (Module.finrank ℚ D.E + 1) := classNumber_le D.E
  have h1 : (shaX D : ℝ) ≤ 2 ^ (4 * (D.cycloConductor + D.t + 3) ^ 27) *
      (2 ^ (2 * Fintype.card (InfinitePlace D.E)) *
        (rootDiscr D.E ^ Fintype.card (InfinitePlace D.E)) ^ 2) ^
        (2 * Fintype.card (InfinitePlace D.E) + 1) := by
    have h2 : (shaX D : ℝ) ≤ ((2 ^ (4 * (D.cycloConductor + D.t + 3) ^ 27) *
        (2 ^ Module.finrank ℚ D.E * (discr D.E).natAbs) ^ (Module.finrank ℚ D.E + 1) : ℕ) : ℝ) :=
      Nat.cast_le.2 (hle.trans (Nat.mul_le_mul_left _ hcn))
    refine h2.trans (le_of_eq ?_)
    have hd : (((discr D.E).natAbs : ℕ) : ℝ) =
        (rootDiscr D.E ^ Fintype.card (InfinitePlace D.E)) ^ 2 := by
      rw [← own_abs_discr_eq, Nat.cast_natAbs, Int.cast_abs]
    rw [own_finrank_eq_two_mul_card]
    push_cast
    rw [hd]
  have hpos : (0 : ℝ) < ((shaX D : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hne)
  rw [Real.log_of_nat_eq_posLog]
  exact Real.log_le_log hpos h1


theorem own_posLog_W_le {P : Parameters} (D : Data P) :
    log⁺ (((2 * D.b₁).factorial * (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^
        D.h₂ ^ 3 : ℕ) : ℝ) ≤
      Real.log (((2 * D.b₁).factorial : ℝ) *
        (((D.b₁ : ℝ) + 30 * (D.h₂ : ℝ) ^ 3) ^ (30 * D.h₂ ^ 3 + 30 * D.h₂ ^ 3)) ^ D.h₂ ^ 3) := by
  have h1 : ((2 * D.b₁).factorial * (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^
        D.h₂ ^ 3 : ℕ) ≤ (2 * D.b₁).factorial *
      ((D.b₁ + 30 * D.h₂ ^ 3) ^ (30 * D.h₂ ^ 3 + 30 * D.h₂ ^ 3)) ^ D.h₂ ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (own_prod_Ioc_le _ _) _)
  have hpos : 0 < (2 * D.b₁).factorial * (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^
        D.h₂ ^ 3 := by
    refine Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Finset.prod_pos fun k hk => ?_) _)
    have := (Finset.mem_Ioc.1 hk).1
    omega
  rw [Real.log_of_nat_eq_posLog]
  have h2 := Real.log_le_log (Nat.cast_pos.2 hpos) (Nat.cast_le (α := ℝ).2 h1)
  refine h2.trans (le_of_eq ?_)
  push_cast
  rfl


/-- the three comparisons with the scale of the data (`HasLogBound`), each by instance search. -/
theorem own_cmp_group {P : Parameters} (D : Data P) :
    9 * (Real.log D.chosenGroupOrder + 1 / 2 / (1 / 2) ^ 2) ≤ D.x ^ 999 := own_le_of_hasLogBound D

theorem own_cmp_loss {P : Parameters} (D : Data P) :
    4 * ((D.f : ℝ) * (10 ^ 6 * ((D.m : ℝ) / D.k * ((D.b₁ : ℝ) *
      Real.log D.gProd + Real.log (((2 * D.b₁).factorial : ℝ) *
      (((D.b₁ : ℝ) + 30 * (D.h₂ : ℝ) ^ 3) ^ (30 * D.h₂ ^ 3 + 30 * D.h₂ ^ 3)) ^ D.h₂ ^ 3))))) ≤
      D.B₀ / 2 := own_le_of_hasLogBound D

theorem own_cmp_unit {P : Parameters} (D : Data P) :
    (D.h₂ : ℝ) ^ 27 * (Real.log D.chosenGroupOrder + 1 / 2 / (1 / 2) ^ 2 +
      Real.log (2 ^ (4 * (D.cycloConductor + D.t + 3) ^ 27) *
      (2 ^ (2 * Fintype.card (InfinitePlace D.E)) *
        (rootDiscr D.E ^ Fintype.card (InfinitePlace D.E)) ^ 2) ^
        (2 * Fintype.card (InfinitePlace D.E) + 1))) ≤ D.B₀ / 2 := own_le_of_hasLogBound D

theorem own_budget_sums {P : Parameters} (D : Data P) (T : Finset ℕ) (hT : ∀ l ∈ T, Nat.Prime l) :
    ∑ l ∈ T, (rowBudget D l : ℝ) * Real.log l ≤ D.B₀ ∧
      ∑ l ∈ T, 9 * (crudeUnit l D : ℝ) * Real.log l ≤ D.x ^ 999 := by
  -- the local sums, one per prime-power content
  have sc := own_sum_crudeUnit_log_le D T hT
  have sX := own_sum_padicVal_log_le T hT (shaX D)
  have sg := own_sum_padicVal_log_le T hT D.gProd
  have sW := own_sum_padicVal_log_le T hT ((2 * D.b₁).factorial *
    (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^ D.h₂ ^ 3)
  have lX := own_posLog_shaX_le D
  have lW := own_posLog_W_le D
  have lg : log⁺ (D.gProd : ℝ) = Real.log D.gProd := Real.log_of_nat_eq_posLog
  have lc : log⁺ (D.chosenGroupOrder : ℝ) = Real.log D.chosenGroupOrder :=
    Real.log_of_nat_eq_posLog
  have e2 : ∑ l ∈ T, 9 * (crudeUnit l D : ℝ) * Real.log l =
      9 * ∑ l ∈ T, (crudeUnit l D : ℝ) * Real.log l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have hA : ∑ l ∈ T, (crudeUnit l D : ℝ) * Real.log l ≤
      Real.log D.chosenGroupOrder + 1 / 2 / (1 / 2) ^ 2 := by
    rw [← lc]; norm_num at sc ⊢; linarith
  rw [own_sum_rowBudget_log_eq, e2]
  have hh : (0 : ℝ) ≤ (D.h₂ : ℝ) ^ 27 := by positivity
  have hf : (0 : ℝ) ≤ (D.f : ℝ) := by positivity
  have hmk : (0 : ℝ) ≤ (D.m : ℝ) / D.k := by positivity
  have hb : (0 : ℝ) ≤ (D.b₁ : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · have hI : (D.h₂ : ℝ) ^ 27 * (∑ l ∈ T, (crudeUnit l D : ℝ) * Real.log l +
        ∑ l ∈ T, (padicValNat l (shaX D) : ℝ) * Real.log l) ≤
        (D.h₂ : ℝ) ^ 27 * (Real.log D.chosenGroupOrder + 1 / 2 / (1 / 2) ^ 2 +
          Real.log (2 ^ (4 * (D.cycloConductor + D.t + 3) ^ 27) *
      (2 ^ (2 * Fintype.card (InfinitePlace D.E)) *
        (rootDiscr D.E ^ Fintype.card (InfinitePlace D.E)) ^ 2) ^
        (2 * Fintype.card (InfinitePlace D.E) + 1))) :=
      mul_le_mul_of_nonneg_left (add_le_add hA (sX.trans lX)) hh
    have hII : 4 * (D.f : ℝ) * (10 ^ 6 * ((D.m : ℝ) / D.k * ((D.b₁ : ℝ) *
        ∑ l ∈ T, (padicValNat l D.gProd : ℝ) * Real.log l +
        ∑ l ∈ T, (padicValNat l ((2 * D.b₁).factorial *
          (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^ D.h₂ ^ 3) : ℝ) *
            Real.log l))) ≤ 4 * ((D.f : ℝ) * (10 ^ 6 * ((D.m : ℝ) / D.k * ((D.b₁ : ℝ) *
        Real.log D.gProd + Real.log (((2 * D.b₁).factorial : ℝ) *
        (((D.b₁ : ℝ) + 30 * (D.h₂ : ℝ) ^ 3) ^ (30 * D.h₂ ^ 3 + 30 * D.h₂ ^ 3)) ^ D.h₂ ^ 3))))) := by
      have inner : (D.b₁ : ℝ) * ∑ l ∈ T, (padicValNat l D.gProd : ℝ) * Real.log l +
          ∑ l ∈ T, (padicValNat l ((2 * D.b₁).factorial *
            (∏ k ∈ Finset.Ioc (D.b₁ - 30 * D.h₂ ^ 3) (D.b₁ + 30 * D.h₂ ^ 3), k) ^ D.h₂ ^ 3) : ℝ) *
              Real.log l ≤ (D.b₁ : ℝ) * Real.log D.gProd + Real.log (((2 * D.b₁).factorial : ℝ) *
        (((D.b₁ : ℝ) + 30 * (D.h₂ : ℝ) ^ 3) ^ (30 * D.h₂ ^ 3 + 30 * D.h₂ ^ 3)) ^ D.h₂ ^ 3) :=
        add_le_add (mul_le_mul_of_nonneg_left (sg.trans lg.le) hb) (sW.trans lW)
      rw [mul_assoc 4]
      gcongr
    calc _ ≤ D.B₀ / 2 + D.B₀ / 2 :=
          add_le_add (hI.trans (own_cmp_unit D)) (hII.trans (own_cmp_loss D))
      _ = D.B₀ := add_halves _
  · exact (mul_le_mul_of_nonneg_left hA (by norm_num)).trans (own_cmp_group D)


end budget

/-- re-proof of `cmSign_star`. -/
theorem own_cmSign_star {P : Parameters} {D : Data P} (σ : D.E →+* ℂ) :
    @cmSign D.E _ _ (star σ) = -cmSign σ := by
  have hmk : InfinitePlace.mk (star σ) = InfinitePlace.mk σ := InfinitePlace.mk_conjugate_eq σ
  have hor : Φ (InfinitePlace.mk σ) = σ ∨ star (Φ (InfinitePlace.mk σ)) = σ :=
    InfinitePlace.mk_eq_iff.1 (mk_Φ _)
  have hne : ∀ φ : D.E →+* ℂ, star φ ≠ φ := fun φ h =>
    IsTotallyComplex.complexEmbedding_not_isReal φ (ComplexEmbedding.isReal_iff.2 h)
  unfold cmSign
  rw [hmk]
  rcases hor with h | h
  · have e1 : σ = Φ (InfinitePlace.mk σ) := h.symm
    have e2 : ¬ star σ = Φ (InfinitePlace.mk σ) := fun h2 => hne σ (h2.trans h)
    rw [if_pos e1, if_neg e2]
  · have e1 : ¬ σ = Φ (InfinitePlace.mk σ) := fun h2 => hne (Φ (InfinitePlace.mk σ)) (h.trans h2)
    have e2 : star σ = Φ (InfinitePlace.mk σ) := (congrArg star h.symm).trans (star_star _)
    rw [if_neg e1, if_pos e2]
    rfl

theorem own_coprime_q_of_isAuxiliary {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] {I : Finset (FinPlace D.E)}
    (c : IsAuxiliary (badPlaces D ℓ) I) :
    ℓ.Coprime (∏ w ∈ I, w.q) ∧ (D.gProd * D.N).Coprime (∏ w ∈ I, w.q) := by
  -- each place of I has prime norm, not dividing ℓ·(g·N)
  have hnd : ∀ w ∈ I, ¬ (w.q ∣ ℓ * (D.gProd * D.N)) := by
    intro w hw hdvd
    refine (c w hw).1 ?_
    simpa [badPlaces] using w.1.mem_of_dvd hdvd.natCast w.1.absNorm_mem
  have h1 : ∀ w ∈ I, Nat.Coprime (ℓ * (D.gProd * D.N)) w.q := fun w hw =>
    ((Nat.Prime.coprime_iff_not_dvd (c w hw).2.1).2 (hnd w hw)).symm
  have h2 : Nat.Coprime (ℓ * (D.gProd * D.N)) (∏ w ∈ I, w.q) := Nat.Coprime.prod_right h1
  exact Nat.coprime_mul_iff_left.1 h2

theorem own_row_rank_one {P : Parameters} (D : Data P) {ℓ : ℕ} [ThePrime ℓ] (ι : PadicIso ℓ)
    (p : {p : D.Pair × D.LiftIndex // p.1.IsRankOne p.2}) : ∃ T : GalRep ℓ D.E Unit, HasRow (p.1.1.lValueData p.2.1 (Twist.toTameChar 1)).auxPair 1 T := by
  refine exists_row_for_all_twists ι (isApt_rank_one 1 p.2) 1 (fun _ ↦ {0}) 1 ?_ ?_ ?_
  · have hfin := (@isFiniteTypeAt_char ℓ _ _ D.E _ _ · 1 Unit _ _ continuous_one (by simp))
    simp_rw [← C_1]
    have hr : (Matrix.GeneralLinearGroup.scalar Unit).comp (1 : Gal(Ω/D.E) →* (PadicAlgCl ℓ)ˣ) = 1 := by
      ext g; simp
    have hkill : ∀ A : ClosurePlace, IsFiniteTypeAt (1 : GalRep ℓ D.E Unit) A ∧ (HasJumpsAt (1 : GalRep ℓ D.E Unit) A fun _ => {0}) ∧
        ∀ s, PolyKillsAt (1 : GalRep ℓ D.E Unit) A s (Polynomial.X - 1) := by
      intro A
      have h := hfin A
      simp only [hr] at h
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨h1, h2, fun t => ?_⟩
      have := h3 t
      simpa only [MonoidHom.one_apply, Units.val_one, map_one] using this
    have hconj : IsConjSelfDual (Fintype.card Unit) (1 : GalRep ℓ D.E Unit) := by
      refine ⟨continuous_one, ?_, ?_⟩
      · intro x _ hx
        have h1 := hx 1
        simp only [MonoidHom.one_apply, Units.val_one, mul_one] at h1
        ext a b
        simp only [Matrix.trace, Matrix.diag, Finset.univ_unique, Finset.sum_singleton] at h1
        simpa [Subsingleton.elim a (), Subsingleton.elim b ()] using h1
      · intro g
        simp only [Fintype.card_unit, tsub_self, pow_zero, one_mul, MonoidHom.one_apply,
          Units.val_one]
    refine { toIsConjSelfDual := hconj, local_conditions := ?_, labelled := ?_ }
    · intro v _ A _
      obtain ⟨h1, h2, h3⟩ := hkill A
      exact ⟨h1, h2, fun _ => isGoodAt_iff.2 ⟨h1, fun s _ => h3 s⟩⟩
    · intro i A s a _
      have h := (hkill A).2.2 s
      rw [Polynomial.aroots_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.roots_X_sub_C]
      simp only [map_one, Multiset.map_singleton, Multiset.prod_singleton, Polynomial.C_1]
      exact h
  · intro g
    simp only [Pi.one_apply, map_one, MonoidHom.one_apply, Units.val_one]
    rw [Matrix.trace_one, Fintype.card_unit, Nat.cast_one]
    exact tendsto_const_nhds
  · -- arithmetic facts on the pair p = (ν, z), rank one for j
    obtain ⟨⟨p0, j⟩, hp⟩ := p
    obtain ⟨hlift, hz, ⟨hj, hψ⟩, hcw⟩ := hp
    have hzm : D.m < p0.z := (Set.mem_Ioc.1 hz).1
    have hzr : p0.z ≤ D.r := (Set.mem_Ioc.1 hz).2
    have hjm : (j : ℕ) ≤ D.m := (hj : (j : ℕ) ∈ D.LiftIndex).2
    have ht : D.t = 5 * D.r := rfl
    have hbig : ∀ v, 2 * D.h₂ ^ 2 + D.t + 1 ≤ D.w j v := fun v =>
      RHClosure.own_nat_le_of_hasLogBound D
    have hr1 : 1 ≤ D.r := RHClosure.own_nat_le_of_hasLogBound D
    have hrd : (Pair.lValueData hlift (Twist.toTameChar 1)).auxPair.rankDiff = 2 * p0.z - 1 := by
      simp [AuxPair.rankDiff, hlift.1]
    have hwt : ∀ v, (Pair.lValueData hlift (Twist.toTameChar 1)).auxPair.weight v =
        -(p0.z : ℤ) - ((p0.c v - p0.z : ℕ) : ℤ) := by
      intro v
      have h2 : Fintype.card (RankOneIndex p0.z) = 2 * p0.z := hlift.1
      simp only [LValueData.auxPair, Pair.lValueData, h2]
      rw [Nat.mul_div_cancel_left _ two_pos, Nat.cast_add]
      ring
    -- the shifted jump at σ, in integers: u_σ = -ε c_σ + z - 1 (ε = ±1 the CM sign)
    have hfacts : ∀ σ : D.E →+* ℂ, p0.z ≤ p0.c (NumberField.InfinitePlace.mk σ) ∧
        p0.c (NumberField.InfinitePlace.mk σ) ≤ D.w j (NumberField.InfinitePlace.mk σ) ∧
        D.w j (NumberField.InfinitePlace.mk σ) + D.r ≤ p0.c (NumberField.InfinitePlace.mk σ) + D.t ∧
        2 * D.h₂ ^ 2 + D.t + 1 ≤ D.w j (NumberField.InfinitePlace.mk σ) := by
      intro σ
      obtain ⟨h1, h2⟩ : p0.c (NumberField.InfinitePlace.mk σ) ≤ D.w j (NumberField.InfinitePlace.mk σ) ∧
          D.w j (NumberField.InfinitePlace.mk σ) + D.r ≤ p0.c (NumberField.InfinitePlace.mk σ) + D.t :=
        hcw (NumberField.InfinitePlace.mk σ)
      have h3 := hbig (NumberField.InfinitePlace.mk σ)
      refine ⟨?_, h1, h2, h3⟩
      generalize D.h₂ ^ 2 = H2 at h3
      omega
    have hε : ∀ σ : D.E →+* ℂ, ((cmSign σ : ℤˣ) : ℤ) = 1 ∨ ((cmSign σ : ℤˣ) : ℤ) = -1 := fun σ => by
      rcases Int.units_eq_one_or (cmSign σ) with h | h <;> simp [h]
    have hsub : ∀ σ : D.E →+* ℂ, p0.c (NumberField.InfinitePlace.mk σ) - p0.z + p0.z =
        p0.c (NumberField.InfinitePlace.mk σ) := fun σ => Nat.sub_add_cancel (hfacts σ).1
    have h2c : Fintype.card (RankOneIndex p0.z) = 2 * p0.z := hlift.1
    refine ⟨?_, ?_, ⟨(j : ℕ), hjm, ?_⟩, ?_, ?_⟩
    · exact ⟨by simp, by simpa using hr1⟩
    · rw [hrd]; omega
    · intro σ u hmem
      simp only [Multiset.map_singleton, Multiset.mem_singleton] at hmem
      subst hmem
      right
      obtain ⟨h1, h2, h3, h4⟩ := hfacts σ
      rw [h2c, Nat.mul_div_cancel_left _ two_pos, hsub σ, hrd, Fintype.card_unit]
      rw [abs_le]
      rcases hε σ with h | h <;> rw [h] <;> push_cast [Nat.cast_sub (show 1 ≤ 2 * p0.z by omega)] <;>
        constructor <;> omega
    · intro σ
      simp only [← Multiset.cons_zero, Multiset.map_cons, Multiset.map_zero, Multiset.countP_cons,
        Multiset.countP_zero]
      obtain ⟨h1, h2, h3, h4⟩ := hfacts σ
      rw [h2c, Nat.mul_div_cancel_left _ two_pos, hsub σ, hrd, Fintype.card_unit]
      have hk : 100 * D.m ≤ D.k := RHClosure.own_nat_le_of_hasLogBound D
      split_ifs with h
      · rcases hε σ with h' | h' <;> rw [h'] at h <;> push_cast [Nat.cast_sub (show 1 ≤ 2 * p0.z by omega)] at h <;>
          generalize D.h₂ ^ 2 = H2 at h h4 <;> omega
      · omega
    · intro σ
      simp only [← Multiset.cons_zero, Multiset.map_cons, Multiset.map_zero, Multiset.countP_cons,
        Multiset.countP_zero]
      obtain ⟨h1, h2, h3, h4⟩ := hfacts σ
      have hstar : NumberField.InfinitePlace.mk (star σ) = NumberField.InfinitePlace.mk σ :=
        NumberField.InfinitePlace.mk_conjugate_eq σ
      rw [hstar, own_cmSign_star, h2c, Nat.mul_div_cancel_left _ two_pos, hsub σ, hrd, Fintype.card_unit]
      have hz2 : 1 ≤ 2 * p0.z := by omega
      have hzm' : D.m < (p0, j).1.z := hzm
      have hzr' : (p0, j).1.z ≤ D.r := hzr
      rcases hε σ with h | h <;> simp only [Units.val_neg, h] <;>
        push_cast [Nat.cast_sub hz2] <;> split_ifs <;> omega


theorem own_exists_isFitFamily {P : Parameters} (D : Data P) : ∃ θ, D.IsFitFamily θ := by
  -- Step 1 : for each rank-one pair, a row of the trivial lift (same row for all twists)
  choose R' F' using fun {ℓ} {_ : ThePrime ℓ} {ι : PadicIso ℓ}
    (p : {p : D.Pair × D.LiftIndex // p.1.IsRankOne p.2}) => own_row_rank_one D ι p
  -- Step 2 : for each good eigensystem, a row of the auxiliary pair
  choose R F using fun {ℓ} {_ : ThePrime ℓ} {ι : PadicIso ℓ} (a : _ × (D.finite_eigenPart _
    (D.goodForms _)).toFinset) ↦ exists_hasRow_auxPair ι ((Set.Finite.mem_toFinset _).1 a.2.2) a.1
  -- Step 3 : one m-fold twist per embedding, with short Selmer groups
  choose τ H using fun κ : PrimePadicIso ↦ @exists_mFoldTwist_selmerLengthLe _ D κ.1 ⟨⟩ ⟨κ.2⟩ _ _
    (·.getRight?.map 0 |> @RowBlockIndex _ 1) _
    (Sum.rec _ _) (Sum.rec (⟨_, F · |>.1⟩) (⟨_, F' · |>.1⟩)) ⌊D.r * rowBudget D κ.1⌋₊.succ
  have hD1 : ∀ (κ : PrimePadicIso) (j : D.LiftIndex), DenominatorLe κ.2
      (D.auxPair ((τ κ).powTwist j).toTameChar j) D.e₀ (D.goodLift ((τ κ).powTwist j).toTameChar j).range
      (rowBudget D κ.1 * Real.log κ.1) := by
    intro κ j
    have := ThePrime.mk (p := κ.1)
    refine denominatorLe_rowBudget _ _ (H κ j).1 ?_
    refine D.range_goodLift_le ?_
    intro q y hy c hc hmem
    rcases eq_or_ne (y : _) 0 with h0 | h0
    · simp [h0]
    · have hqm : D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ := by
        intro hbot
        apply h0
        have := (D.goodForms_inf_eigenPart_eq_bot (D.hasRigidLabels_spaceW j)
          (D.hasRigidLabels_spaceW ⟨_, RHClosure.own_nat_le_of_hasLogBound D, .refl⟩) hbot).le hy
        simpa using this
      refine Submodule.subset_span ⟨⟨⟨y, hy.1⟩, rfl⟩, ⟨c, hmem, isApt_auxPair D _ j hc,
        D.range_tupleIdem_le hc⟩, _, D.lifts_auxLift _ hy.2, _, _,
        F ⟨j, q, (Set.Finite.mem_toFinset _).2 hqm⟩, ?_, (H κ j).2.1 (.inl _)⟩
      change D.liftChar _ j = D.liftChar TameChar.one j * ((τ κ).powTwist j).toAutChar
      have h1 : TameChar.toAutChar (TameChar.one : D.TameChar) = 1 := (D.twist_one_spec).1.1
      unfold Data.liftChar
      rw [h1, mul_one]
  have hD2 : ∀ (κ : PrimePadicIso) (j : D.LiftIndex) (p : D.Pair) (hp : p.IsRankOne j),
      DenominatorLe κ.2 (p.lValueData hp.1 ((τ κ).powTwist j).toTameChar).auxPair
        (tupleIdem Unit fun _ => Polynomial.X - 1)
        (ℂ ∙ (p.lValueData hp.1 ((τ κ).powTwist j).toTameChar).trivialLift)
        (rowBudget D κ.1 * Real.log κ.1) := by
    intro κ j p hp
    have := ThePrime.mk (p := κ.1)
    refine denominatorLe_rowBudget _ _ (H κ j).1 ?_
    refine Submodule.span_mono (fun y hy => ?_)
    rw [Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨Submodule.mem_span_singleton_self _, ⟨_, trivialLift_mem_range_tupleProj_rank_one _ hp,
      isApt_rank_one _ hp, le_rfl⟩, _, LValueData.auxPair_lifts_trivialLift _, _, _,
      F' ⟨(p, j), hp⟩, ?_, (H κ j).2.1 (.inr _)⟩
    have h1 : (1 : D.Twist).toAutChar = 1 := (D.twist_one_spec).1.1
    change p.ν * ((τ κ).powTwist j).toAutChar = (p.ν * (1 : D.Twist).toAutChar) * ((τ κ).powTwist j).toAutChar
    rw [h1, mul_one]
  -- Step 4 : the budgets summed over the primes (own derivation, `own_budget_sums`)
  have s : ∀ T : Finset ℕ, (∀ l ∈ T, Nat.Prime l) →
      ∑ l ∈ T, (rowBudget D l : ℝ) * Real.log l ≤ D.B₀ := fun T hT => (own_budget_sums D T hT).1
  have s' : ∀ T : Finset ℕ, (∀ l ∈ T, Nat.Prime l) →
      ∑ l ∈ T, 9 * (crudeUnit l D : ℝ) * Real.log l ≤ D.x ^ 999 :=
    fun T hT => (own_budget_sums D T hT).2
  -- Step 5 : the three fields of `IsFitFamily`
  refine ⟨τ, ?_, ?_, ?_⟩
  · -- Q_ι prime to ℓ : from the auxiliary property of the first power
    intro κ
    have := ThePrime.mk (p := κ.1)
    have hq := (H κ ⟨1, .refl, RHClosure.own_nat_le_of_hasLogBound D⟩).1
    exact (own_coprime_q_of_isAuxiliary hq.1).1
  · -- denominators of the lifts and of the rank-one lines, summing to at most B₀
    intro j
    exact ⟨fun l => (rowBudget D l : ℝ) * Real.log l, s, fun κ => ⟨hD1 κ j, hD2 κ j⟩⟩
  · -- height of the inverse ratios of ramified pairs
    intro j p t hp
    exact own_HeightLe_of_le s' fun κ => have := ThePrime.mk (p := κ.1); (H κ j).2.2 p t hp

end RHClosure

/-- identité des énoncés. -/
example : (type_of% @RHClosure.own_exists_isFitFamily) = (type_of% @exists_isFitFamily) := rfl

assert_avoids RHClosure.own_exists_isFitFamily : exists_isFitFamily
assert_avoids RHClosure.own_exists_isFitFamily : HeightLe.of_le
assert_avoids RHClosure.own_budget_sums : exists_isFitFamily
assert_avoids RHClosure.own_row_rank_one : exists_isFitFamily
assert_avoids RHClosure.own_row_rank_one : cmSign_star
assert_avoids RHClosure.own_coprime_q_of_isAuxiliary : coprime_q_of_isAuxiliary
assert_avoids RHClosure.own_cmSign_star : cmSign_star
assert_avoids RHClosure.own_finrank_eq_two_mul_card : finrank_eq_two_mul_card_infinitePlace
assert_avoids RHClosure.own_abs_discr_eq : abs_discr_eq_rootDiscr_pow

audit_external RHClosure.own_exists_isFitFamily
audit_external RHClosure.own_budget_sums
audit_external RHClosure.own_row_rank_one
audit_external RHClosure.own_coprime_q_of_isAuxiliary
audit_external RHClosure.own_cmSign_star
audit_external RHClosure.own_sum_padicVal_log_le

#print axioms RHClosure.own_exists_isFitFamily
#print axioms RHClosure.own_budget_sums
#print axioms RHClosure.own_row_rank_one
#print axioms RHClosure.own_coprime_q_of_isAuxiliary
#print axioms RHClosure.own_cmSign_star
