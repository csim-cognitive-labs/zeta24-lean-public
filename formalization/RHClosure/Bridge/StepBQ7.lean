import New.Selmer.DenominatorBound
import Bridge.StepAK
import Bridge.StepBP7
import Bridge.StepBK2

/-!
# E516 (BQ7) : `classNumber_le` et petits lemmes d'entrée de `exists_isFitFamily`
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
namespace RHClosure

section partA
open scoped nonZeroDivisors Real
open Module NumberField InfinitePlace Ideal Nat

/-- Minkowski bound ≤ 2^d |disc|. -/
theorem bq7_minkowski_le (F : Type*) [Field F] [NumberField F] :
    (4 / π) ^ nrComplexPlaces F *
      ((finrank ℚ F)! / (finrank ℚ F) ^ (finrank ℚ F) * √|(discr F : ℝ)|) ≤
    ((2 ^ finrank ℚ F * (discr F).natAbs : ℕ) : ℝ) := by
  have hd : (0 : ℝ) < (discr F).natAbs := by
    exact_mod_cast Int.natAbs_pos.2 (NumberField.discr_ne_zero F)
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hn : (0 : ℝ) < (finrank ℚ F : ℝ) ^ (finrank ℚ F) := by
    have : 0 < finrank ℚ F := Module.finrank_pos
    positivity
  have h1 : (4 / π) ≤ 2 := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  have h4pos : 0 ≤ 4 / π := by positivity
  have hr2 : nrComplexPlaces F ≤ finrank ℚ F := by
    have := InfinitePlace.card_add_two_mul_card_eq_rank F
    omega
  have hA : (4 / π) ^ nrComplexPlaces F ≤ 2 ^ finrank ℚ F :=
    calc (4 / π) ^ nrComplexPlaces F ≤ 2 ^ nrComplexPlaces F := pow_le_pow_left₀ h4pos h1 _
      _ ≤ 2 ^ finrank ℚ F := pow_le_pow_right₀ (by norm_num) hr2
  have hB : ((finrank ℚ F)! : ℝ) / (finrank ℚ F) ^ (finrank ℚ F) ≤ 1 := by
    rw [div_le_one hn]; exact_mod_cast Nat.factorial_le_pow _
  have hC : √|(discr F : ℝ)| ≤ ((discr F).natAbs : ℝ) := by
    rw [habs]
    exact Real.sqrt_le_self_iff.2 (Or.inr (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero F))))
  have hBpos : 0 ≤ ((finrank ℚ F)! : ℝ) / (finrank ℚ F) ^ (finrank ℚ F) := by positivity
  push_cast
  calc (4 / π) ^ nrComplexPlaces F *
        (((finrank ℚ F)! : ℝ) / (finrank ℚ F) ^ (finrank ℚ F) * √|(discr F : ℝ)|)
      ≤ 2 ^ finrank ℚ F * (1 * ((discr F).natAbs : ℝ)) := by
        refine mul_le_mul hA (mul_le_mul hB hC (Real.sqrt_nonneg _) zero_le_one) ?_ (by positivity)
        positivity
    _ = _ := by ring

/-- own: pairs (n, x mod n) cover the class group -/
theorem own_classNumber_le (F : Type*) [Field F] [NumberField F] :
    classNumber F ≤ (2 ^ finrank ℚ F * (discr F).natAbs) ^ (finrank ℚ F + 1) := by
  set B : ℕ := 2 ^ finrank ℚ F * (discr F).natAbs with hB
  -- indexing type
  have hne : ∀ n : Finset.Ioc 0 B, span {((n : ℕ) : 𝓞 F)} ≠ ⊥ := fun n => by
    have : ((n : ℕ) : 𝓞 F) ≠ 0 := by exact_mod_cast (Finset.mem_Ioc.1 n.2).1.ne'
    simpa using this
  have : ∀ n : Finset.Ioc 0 B, Finite (𝓞 F ⧸ span {((n : ℕ) : 𝓞 F)}) :=
    fun n => Ideal.finiteQuotientOfFreeOfNeBot _ (hne n)
  -- the covering map
  let f : (Σ n : Finset.Ioc 0 B, 𝓞 F ⧸ span {((n : ℕ) : 𝓞 F)}) → ClassGroup (𝓞 F) :=
    fun x => ClassGroup.mk0 ⟨span {((x.1 : ℕ) : 𝓞 F), x.2.out}, mem_nonZeroDivisors_of_ne_zero (by
      intro h0
      have hm : ((x.1 : ℕ) : 𝓞 F) ∈ (span {((x.1 : ℕ) : 𝓞 F), x.2.out} : Ideal (𝓞 F)) :=
        subset_span (by simp)
      rw [h0, Ideal.zero_eq_bot, Ideal.mem_bot] at hm
      exact hne x.1 (by rw [hm]; simp))⟩
  have hsurj : Function.Surjective f := by
    intro C
    obtain ⟨I, rfl, hI⟩ := exists_ideal_in_class_of_norm_le C
    have hIB : absNorm (I : Ideal (𝓞 F)) ≤ B := by
      have h := hI.trans (bq7_minkowski_le F)
      exact_mod_cast h
    have hpos : 0 < absNorm (I : Ideal (𝓞 F)) := absNorm_pos_of_nonZeroDivisors I
    set m := absNorm (I : Ideal (𝓞 F)) with hm
    have hle : span {(m : 𝓞 F)} ≤ (I : Ideal (𝓞 F)) := by
      rw [span_singleton_le_iff_mem]; exact absNorm_mem _
    have hm0 : span {(m : 𝓞 F)} ≠ 0 := by
      have : (m : 𝓞 F) ≠ 0 := by exact_mod_cast hpos.ne'
      simpa using this
    obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq hle hm0
    have hmem : m ∈ Finset.Ioc 0 B := Finset.mem_Ioc.2 ⟨hpos, hIB⟩
    refine ⟨⟨⟨m, hmem⟩, Ideal.Quotient.mk _ a⟩, ?_⟩
    simp only [f]
    congr 1
    apply Subtype.ext
    simp only
    -- span {m, out (mk a)} = I
    rw [← ha, span_insert]
    set y := (Ideal.Quotient.mk (span {((m : ℕ) : 𝓞 F)}) a).out with hy
    have hout : y - a ∈ span {((m : ℕ) : 𝓞 F)} := by
      rw [← Ideal.Quotient.eq]
      exact Quotient.out_eq _
    have h1 : y ∈ span {((m : ℕ) : 𝓞 F)} ⊔ span {a} := by
      have := Ideal.add_mem _ (Ideal.mem_sup_left hout) (Ideal.mem_sup_right (mem_span_singleton_self a))
      simpa using this
    have h2 : a ∈ span {((m : ℕ) : 𝓞 F)} ⊔ span {y} := by
      have := Ideal.sub_mem _ (Ideal.mem_sup_right (mem_span_singleton_self y)) (Ideal.mem_sup_left hout)
      simpa using this
    apply le_antisymm
    · exact sup_le le_sup_left ((span_singleton_le_iff_mem _).2 h1)
    · exact sup_le le_sup_left ((span_singleton_le_iff_mem _).2 h2)
  -- count
  have : Finite (Σ n : Finset.Ioc 0 B, 𝓞 F ⧸ span {((n : ℕ) : 𝓞 F)}) := inferInstance
  have hcard := Nat.card_le_card_of_surjective f hsurj
  rw [Nat.card_sigma] at hcard
  have hterm : ∀ n : Finset.Ioc 0 B, Nat.card (𝓞 F ⧸ span {((n : ℕ) : 𝓞 F)}) ≤ B ^ finrank ℚ F := by
    intro n
    have h1 : Nat.card (𝓞 F ⧸ span {((n : ℕ) : 𝓞 F)}) = (n : ℕ) ^ finrank ℤ (𝓞 F) := by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      exact absNorm_span_natCast _
    rw [h1, RingOfIntegers.rank]
    exact Nat.pow_le_pow_left (Finset.mem_Ioc.1 n.2).2 _
  have hsum : ∑ n : Finset.Ioc 0 B, Nat.card (𝓞 F ⧸ span {((n : ℕ) : 𝓞 F)}) ≤
      B * B ^ finrank ℚ F := by
    calc _ ≤ ∑ _n : Finset.Ioc 0 B, B ^ finrank ℚ F := Finset.sum_le_sum fun n _ => hterm n
      _ = Fintype.card (Finset.Ioc 0 B) * B ^ finrank ℚ F := by simp
      _ ≤ B * B ^ finrank ℚ F := by
        refine Nat.mul_le_mul_right _ ?_
        simp
  have : classNumber F = Nat.card (ClassGroup (𝓞 F)) := by
    rw [classNumber, Nat.card_eq_fintype_card]
  rw [this]
  calc _ ≤ _ := hcard
    _ ≤ B * B ^ finrank ℚ F := hsum
    _ = B ^ (finrank ℚ F + 1) := (pow_succ' B _).symm


end partA

/-! ## (b) -/

section partB
open Polynomial Fintype Module Submodule Finset LinearMap

theorem own_twist_one_spec {P : Parameters} {D : Data P} :
    ((Data.Twist.toTameChar 1 : D.TameChar).toAutChar = 1 ∧
      Data.MFoldTwist.toTwist 1 = (1 : D.Twist)) ∧
    (Data.Twist.toTameChar 1 : D.TameChar).Q = ∅ :=
  ⟨⟨rfl, rfl⟩, rfl⟩

theorem own_algebraMap_mem_cycloField {P : Parameters} (D : Data P) (x : D.E) :
    algebraMap D.E Ω x ∈ cycloField D.cycloConductor :=
  (P.toCycloField x).2

universe uU
theorem own_range_tupleIdem_le {U : Type uU} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {P : Parameters} (D : Data P)
    {f : MonoidAlgebra ℂ ((i : (i : Fin 2) × D.ChosenPlace i) → GL D.RowIndex (ResField (D.chosen ⟨i.fst, i.snd⟩))) →ₐ[ℂ]
      Module.End ℂ U}
    {c : (x : (i : Fin 2) × D.ChosenPlace i) → Polynomial (ResField (D.chosen ⟨x.fst, x.snd⟩))}
    (h : c ∈ D.goodTupleFamilies) :
    LinearMap.range (f (tupleIdem D.RowIndex c)) ≤ LinearMap.range (f D.e₀) := by
  classical
  have ho := tupleIdem_orthogonal (k := fun x : (i : Fin 2) × D.ChosenPlace i => ResField (D.chosen ⟨x.fst, x.snd⟩))
    (n := D.RowIndex)
  -- e₀ · e_c = e_c, by orthogonality of the idempotents
  have h1 : D.e₀ * tupleIdem D.RowIndex c = tupleIdem D.RowIndex c := by
    unfold Data.e₀
    rw [Finset.sum_mul, Finset.sum_eq_single c]
    · rw [ho.mul_eq]; simp only [↓reduceIte]
    · intro b _ hb
      rw [ho.mul_eq]; simp only [hb, ↓reduceIte]
    · intro hc; exact absurd h hc
  -- apply f : f e_c = f e₀ ∘ f e_c
  have h2 : f (tupleIdem D.RowIndex c) = f D.e₀ ∘ₗ f (tupleIdem D.RowIndex c) := by
    conv_lhs => rw [← h1]
    rw [map_mul]; rfl
  rw [h2]
  exact LinearMap.range_comp_le_range _ _
example : (type_of% @own_range_tupleIdem_le.{uU}) = (type_of% @Data.range_tupleIdem_le.{uU}) := rfl

theorem own_range_goodLift_le {P : Parameters} (D : Data P) {ϑ : D.TameChar} {j : ↑D.LiftIndex}
    {N : Submodule ℂ (D.auxPair ϑ ↑j).FormV}
    (h : ∀ (p : FinPlace D.E × ℕ → ℂ),
      ∀ y ∈ D.goodForms (D.spaceW ↑j) ⊓ D.eigenPart (D.spaceW ↑j) p,
        ∀ c ∈ D.goodTupleFamilies,
          (D.auxLift ϑ ↑j) y ∈ LinearMap.range ((D.auxPair ϑ ↑j).groupAlgAction (tupleIdem D.RowIndex c)) →
            (D.auxLift ϑ ↑j) y ∈ N) :
    (D.goodLift ϑ ↑j).range ≤ N := by
  classical
  set W := D.spaceW (j : ℕ) with hW
  -- the pull-back of N under  θ_j^* ∘ e₀  is a subspace of the forms of principal level
  let S : Submodule ℂ (D.principalForms W) :=
    N.comap (D.auxLift ϑ j ∘ₗ (D.principalRep W).asAlgebraHom D.e₀)
  -- (i) each simultaneous eigenspace lies in S
  have hS : ∀ p, D.eigenPart W p ≤ S := by
    intro p y hy
    -- e₀ is the sum of the good tuple idempotents
    have hsum : (D.principalRep W).asAlgebraHom D.e₀ y =
        ∑ c ∈ D.goodTupleFamilies, (D.principalRep W).asAlgebraHom (tupleIdem D.RowIndex c) y := by
      simp only [Data.e₀, map_sum, LinearMap.sum_apply]
    show D.auxLift ϑ j ((D.principalRep W).asAlgebraHom D.e₀ y) ∈ N
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun c hc => ?_
    -- the component e_c y is a good form with the same eigensystem
    have hgood : (D.principalRep W).asAlgebraHom (tupleIdem D.RowIndex c) y ∈ D.goodForms W :=
      own_range_tupleIdem_le D (f := (D.principalRep W).asAlgebraHom) hc ⟨y, rfl⟩
    have heig : (D.principalRep W).asAlgebraHom (tupleIdem D.RowIndex c) y ∈ D.eigenPart W p :=
      D.principalRep_mem_eigenPart _ hy _
    -- θ_j^* is equivariant for the group algebra
    have hlift : D.auxLift ϑ j ((D.principalRep W).asAlgebraHom (tupleIdem D.RowIndex c) y) =
        (D.auxPair ϑ j).groupAlgAction (tupleIdem D.RowIndex c) (D.auxLift ϑ j y) :=
      D.groupAlgAction_auxLift y
    exact h p _ ⟨hgood, heig⟩ c hc (by rw [hlift]; exact ⟨_, rfl⟩)
  -- (ii) hence S = ⊤, by decomposition into eigenspaces
  have hTop : ⊤ ≤ S := by
    rw [← D.iSup_eigenPart W]
    exact iSup_le hS
  -- (iii) conclude on the range of θ_j^* restricted to the good forms
  rintro _ ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := z.2
  have hw' : w ∈ S := hTop trivial
  have : D.goodLift ϑ j z = (D.auxLift ϑ j ∘ₗ (D.principalRep W).asAlgebraHom D.e₀) w := by
    simp only [Data.goodLift, LinearMap.comp_apply, Submodule.subtype_apply, ← hw]
    rfl
  rw [this]
  exact hw'
example : (type_of% @own_range_goodLift_le) = (type_of% @Data.range_goodLift_le) := rfl

end partB

section partC
open Finset Fint Fintype Matrix NumberField Polynomial Submodule LevelPlaces.LevelForm

theorem bq7_inv_pow_eq_one {k : Type*} [Field k] (u : kˣ) (M : ℕ) (h : (u : k) ^ M = 1) :
    ((u⁻¹ : kˣ) : k) ^ M = 1 := by
  have hu : u ^ M = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one])
  rw [← Units.val_pow_eq_pow_val, inv_pow, hu, inv_one, Units.val_one]

theorem bq7_scaleRoots_not_isRoot_one {k : Type*} [Field k] (p : k[X]) (u : kˣ)
    (h : ¬ p.IsRoot ((u⁻¹ : kˣ) : k)) : ¬ (p.scaleRoots (u : k)).IsRoot 1 := by
  intro h1
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := p) (RingHom.id k) ((u⁻¹ : kˣ) : k) (u : k)
  simp only [RingHom.id_apply] at h2
  rw [Units.mul_inv] at h2
  have h3 : Polynomial.eval₂ (RingHom.id k) 1 (p.scaleRoots (u : k)) = 0 := by
    simpa [Polynomial.eval₂_id] using h1
  rw [h3] at h2
  simp only [RingHom.id_apply, Polynomial.eval₂_id] at h2
  have h4 : (u : k) ^ p.natDegree ≠ 0 := pow_ne_zero _ u.ne_zero
  have := (mul_eq_zero.1 h2.symm).resolve_left h4
  exact h (by simpa [Units.val_inv_eq_inv_val] using this)


theorem own_isApt_auxPair {P : Parameters} (D' : Data P) (ϑ' : D'.Twist) (j : D'.LiftIndex)
    {c : (x : (i : Fin 2) × D'.ChosenPlace i) → Polynomial (ResField (D'.chosen ⟨x.fst, x.snd⟩))}
    (h : c ∈ D'.goodTupleFamilies) :
  IsApt (D'.auxPair ϑ'.toTameChar j) c ϑ' := by
  have hcard : Fintype.card D'.RowIndex = D'.r := D'.card_rowIndex
  have hrk : (D'.auxPair ϑ'.toTameChar j).rankDiff = D'.t := by
    show Fintype.card (D'.RowIndex ⊕ Fin D'.t) - Fintype.card D'.RowIndex = D'.t
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have h' i := (mem_filter.1 (mem_piFinset.1 (Finset.mem_map_equiv.1 h) i)).2
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨j, j.2, rfl⟩
  · rw [hrk, hcard]; exact ⟨D'.r_odd, D'.t_odd⟩
  · rw [hrk, hcard]; exact ⟨le_rfl, le_rfl⟩
  · intro i
    exact ((h' i.1).1 i.2).1
  · intro k
    obtain ⟨w, hw⟩ := (h' k).2
    refine ⟨⟨k, w⟩, w.2.2, Or.inl ⟨hcard, hw⟩⟩
  · intro i
    unfold twistedLabel
    refine bq7_scaleRoots_not_isRoot_one _ _ ?_
    have hch := isChosen_chosenPlace (ϑ := ϑ'.toTameChar) (L := D'.levelPlaces ϑ'.toTameChar) rfl i
    -- ψ of the auxiliary pair at the chosen place: (ω^j ϑ)_w, killed by ω-exponent
    have hψ : ((D'.auxPair ϑ'.toTameChar ↑j).ψ ((D'.auxPair ϑ'.toTameChar ↑j).chosenPlace i)) ^ P.Mω D'.s = 1 :=
      D'.omega_zpow_mul_pow_eq_one (j : ℤ) hch.2.1
    have hψ' : (((D'.auxPair ϑ'.toTameChar ↑j).ψ ((D'.auxPair ϑ'.toTameChar ↑j).chosenPlace i))⁻¹) ^ P.Mω D'.s = 1 := by
      rw [inv_pow, hψ, inv_one]
    have hu := charName_pow_eq_one (T := faithfulChar (ResField ((D'.auxPair ϑ'.toTameChar ↑j).chosenPlace i))) hψ'
    refine ((h' i.1).1 i.2).2 _ ?_
    exact bq7_inv_pow_eq_one _ _ hu

section rankone
variable {P} {D : Data P} (ϑ : D.Twist) {p : D.Pair} {j} (H : p.IsRankOne j)
theorem own_isApt_rank_one {P : Parameters} {D : Data P} (ϑ : D.Twist) {p : D.Pair} {j : ℕ}
    (H : p.IsRankOne j) :
    IsApt (p.lValueData H.1 ϑ).auxPair (fun _ ↦ X - 1) ϑ := by
  obtain ⟨hlift, hz, hj, hc⟩ := H
  have h2c : Fintype.card (Data.RankOneIndex p.z) = 2 * p.z := hlift.1
  have hrk : (p.lValueData hlift ϑ.toTameChar).auxPair.rankDiff = 2 * p.z - 1 := by
    simp [AuxPair.rankDiff, h2c]
  have hzm : D.m < p.z := (Set.mem_Ioc.1 hz).1
  have hzr : p.z ≤ D.r := (Set.mem_Ioc.1 hz).2
  have ht : D.t = 5 * D.r := rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨j, hj.1, ?_⟩
    show p.ψ * ϑ.ψ = D.ω ^ (j : ℤ) * ϑ.ψ
    rw [hj.2]
  · rw [hrk, Fintype.card_unit]
    refine ⟨odd_one, ?_⟩
    have : 2 * p.z - 1 = 2 * (p.z - 1) + 1 := by omega
    rw [this]; exact odd_two_mul_add_one _
  · rw [hrk, Fintype.card_unit]
    refine ⟨by omega, ?_⟩
    omega
  · intro i
    rw [Fintype.card_unit]
    refine ⟨monic_X_sub_C 1, ?_, ?_, ?_⟩
    · exact (separable_X_sub_C (x := (1 : _))).squarefree
    · exact natDegree_X_sub_C 1
    · simp
  · intro k
    exact ⟨⟨k, D.chosenEquiv k 1⟩, (D.chosenEquiv k 1).2.2, Or.inr ⟨rfl, rfl⟩⟩
  · intro i
    unfold twistedLabel
    refine bq7_scaleRoots_not_isRoot_one _ _ ?_
    have hch := isChosen_chosenPlace (ϑ := ϑ.toTameChar) (L := D.levelPlaces ϑ.toTameChar) rfl i
    set w := (p.lValueData hlift ϑ.toTameChar).auxPair.chosenPlace i with hw
    -- the tame part of the auxiliary pair at the chosen place w is ω_w^j (ϑ is trivial there), nontrivial
    have hj1 : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast (Set.mem_Icc.1 hj.1).1
    have hjm : (j : ℤ).natAbs ≤ 8 * D.m := by
      have := (Set.mem_Icc.1 hj.1).2; omega
    have hne : (D.ω ^ (j : ℤ)) w ≠ 1 := (D.omega_zpow_ne_one (j : ℤ) ⟨by omega, hjm⟩ w).2 hch.1
    have hψ : (p.lValueData hlift ϑ.toTameChar).auxPair.ψ w ≠ 1 := by
      show (p.ψ * ϑ.ψ) w ≠ 1
      rw [Pi.mul_apply, hj.2, hch.2.1, mul_one]
      exact hne
    intro hroot
    have h1 : (((charName (faithfulChar (ResField w))) ((p.lValueData hlift ϑ.toTameChar).auxPair.ψ w)⁻¹)⁻¹ : _) = 1 :=
      Units.ext (by simpa [sub_eq_zero] using hroot)
    have h2 := (map_eq_one_iff _ (charName (faithfulChar (ResField w))).injective).1 (inv_eq_one.1 h1)
    exact hψ (inv_eq_one.1 h2)

end rankone
end partC

section partE
open Polynomial Fintype Module Submodule Finset LinearMap Matrix

theorem own_goodForms_inf_eigenPart_eq_bot {P : Parameters} (D : Data P) {s s' : D.RowIndex → ℤˣ}
    {V : Space D.E D.RowIndex s} {V' : Space D.E D.RowIndex s'}
    [∀ (v : D.Φ), (toHCParam s (D.paramW v)).HasGap ↑D.h]
    [∀ (v : D.Φ), (toHCParam s' (D.paramW v)).HasGap ↑D.h]
    (o : D.HasRigidLabels V) (o' : D.HasRigidLabels V')
    {q : FinPlace D.E × ℕ → ℂ} (e : D.goodForms V' ⊓ D.eigenPart V' q = ⊥) :
    D.goodForms V ⊓ D.eigenPart V q = ⊥ := by
  classical
  -- a Hecke element πH equal to 1 on the q-parts and 0 on all other (finitely many) parts
  obtain ⟨πH, hπH⟩ := D.exists_hecke_proj_eigenPart q (D.finite_eigenPart V' ⊤).toFinset
  -- (1) πH maps every eigenspace of V' into the q-part
  have hmap : ∀ d, ∀ y ∈ D.eigenPart V' d, πH.1 V' y ∈ D.eigenPart V' q := by
    intro d y hy
    by_cases hd : d ∈ insert q (D.finite_eigenPart V' ⊤).toFinset
    · have := hπH d hd y hy
      rw [this]
      split_ifs with hdq
      · rw [← hdq]; exact hy
      · exact Submodule.zero_mem _
    · have hbot : D.eigenPart V' d = ⊥ := by
        by_contra hne
        apply hd
        refine Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 ?_)
        show ⊤ ⊓ D.eigenPart V' d ≠ ⊥
        rw [top_inf_eq]; exact hne
      have : y = 0 := by simpa [hbot] using hy
      rw [this, map_zero]; exact Submodule.zero_mem _
  -- (2) hence πH maps all forms of V' into the q-part
  have hall : ∀ y, πH.1 V' y ∈ D.eigenPart V' q := by
    intro y
    have htop : y ∈ ⨆ p, D.eigenPart V' p := by rw [D.iSup_eigenPart V']; trivial
    have hle : (⨆ p, D.eigenPart V' p) ≤ (D.eigenPart V' q).comap (πH.1 V') :=
      iSup_le fun d y hy => hmap d y hy
    exact hle htop
  -- (3) πH kills the good forms of V'
  have hkill : ∀ z : D.goodForms V', D.heckeOnGood V' πH z = 0 := by
    intro z
    have hz : (D.heckeOnGood V' πH z : D.principalForms V') ∈ D.goodForms V' ⊓ D.eigenPart V' q :=
      ⟨(D.heckeOnGood V' πH z).2, hall z.1⟩
    rw [e] at hz
    exact Subtype.ext (by simpa using hz)
  -- (4) 1 - πH acts as the identity on the good forms of V', so has determinant 1
  have hdet' : (D.heckeOnGood V' (1 - πH)).det = 1 := by
    have : D.heckeOnGood V' (1 - πH) = LinearMap.id := by
      refine LinearMap.ext fun z => ?_
      have hz0 : πH.1 V' z.1 = 0 := congrArg Subtype.val (hkill z)
      have hsub : ((1 - πH).1 V') z.1 = z.1 - πH.1 V' z.1 := rfl
      refine Subtype.ext (Subtype.ext ?_)
      show (((1 - πH).1 V') z.1 : D.principalForms V').1 = z.1.1
      rw [hsub, hz0, sub_zero]
    rw [this]; exact LinearMap.det_id
  -- (5) determinants agree on V and V'
  have hdet : (D.heckeOnGood V (1 - πH)).det ≠ 0 := by
    rw [own_det_heckeOnGood_eq D o o', hdet']; exact one_ne_zero
  -- (6) so 1 - πH is injective on the good forms of V
  have hinj := (LinearMap.equivOfDetNeZero _ hdet).injective
  refine bot_unique fun y hy => ?_
  have hy1 : πH.1 V y = y := by
    have := hπH q (Finset.mem_insert_self _ _) y hy.2
    simpa using this
  have h0 : D.heckeOnGood V (1 - πH) ⟨y, hy.1⟩ = 0 := by
    refine Subtype.ext (Subtype.ext ?_)
    have hsub : ((1 - πH).1 V) y = y - πH.1 V y := rfl
    show (((1 - πH).1 V) y : D.principalForms V).1 = 0
    rw [hsub, hy1, sub_self]; rfl
  have := hinj (h0.trans (map_zero (LinearMap.equivOfDetNeZero _ hdet)).symm)
  have h' := congrArg (fun x : D.goodForms V => x.1.1) this
  simpa using h'
  


end partE

section partF
open Finset Fint Fintype Matrix NumberField Polynomial Submodule LevelPlaces.LevelForm
open ComplexConjugate MeasureTheory Complex MulAction Subgroup

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) {j : D.LiftIndex}

theorem own_lifts_auxLift {p : FinPlace D.E × ℕ → ℂ} {y : SubmoduleElem (D.principalForms (D.spaceW j))}
    (hy : y ∈ D.eigenPart (D.spaceW j) p) :
    (D.auxPair ϑ j).Lifts (D.auxLift ϑ j y) (fun x1 x2 => p (x1, x2)) := by
  intro w hw hS
  have h1 := AuxPair.adjoint_theta_eq_formLift _ (D.fitsParams_auxPair ϑ j) (D.inner_auxLift ϑ y)
  -- (a) the ranks: rank V = rank W + (rank V − rank W)
  have hrank : Fintype.card (D.RowIndex ⊕ Fin D.t) =
      Fintype.card D.RowIndex + (D.auxPair ϑ j).rankDiff := by
    simp [AuxPair.rankDiff]
  -- (b) both characters of the pair are unramified at w
  have hua : CharUnramifiedAt (HeckeChar.finPart (AutChar.baseChange (D.auxPair ϑ j).a)) w :=
    AutChar.HasWeight.charUnramifiedAt rfl rfl
  have hw1 : w ∉ (D.auxPair ϑ j).places := fun h => hS (Or.inl h)
  have hw2 : star w ∉ (D.auxPair ϑ j).places := fun h => hS (Or.inr h)
  have hub : CharUnramifiedAt (HeckeChar.finPart (AutChar.baseChange (D.auxPair ϑ j).b)) w :=
    AutChar.HasWeight.charUnramifiedAt (ν := (D.auxPair ϑ j).b) (ψ := (D.auxPair ϑ j).ψ) ((D.auxPair ϑ j).tame_eq_one w hw1)
      ((D.auxPair ϑ j).tame_eq_one (star w) hw2)
  -- (c) w is a split place off the level: needed to use sphericality of y
  have hsplit : D.IsSplitOffLevel w := by
    refine ⟨hw, fun h => hS ?_⟩
    have hsub : Set.range D.chosen ⊆ (D.auxPair ϑ j).places := by
      rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
    exact Set.union_subset_union hsub (Set.preimage_mono hsub) h
  -- (d) sphericality of the form y on W_j at w, with the Hecke polynomial of its eigensystem p
  have hsph := D.isSphericalWith_of_mem_eigenPart (D.spaceW j) hy hsplit
  rw [h1]
  refine (isSphericalWith_toAlgForm_iff _ _).2
    (isSphericalWith_formLift hrank hua hub hw ?_
      ((D.fitsParams_auxPair ϑ j).isEdge.isArrow _ _ (D.auxPair ϑ j).auxDatum.2).1 hsph)
  -- (e) the datum is supported at the single place w, off the conjugation closure of the level
  simp_all [AuxPair.auxDatum, Space.projOn_name_vacElem, places_levelModulus]

end partF

section partG
open Module Finset IsAlgClosed Matrix MvPolynomial Real Submodule Algebra.IsAlgebraic

theorem own_norm_gram_det_le_of_operators {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {V W : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {A : Set V} {Z : Submodule ℂ V}
    (hZ : Submodule.span ℂ A = Z) [Module.Finite ℂ (SubmoduleElem Z)] (j : V →ₗ[ℂ] W)
    (η : Fin (Module.finrank ℂ (SubmoduleElem Z)) → Module.Dual ℂ V)
    {x : Fin (Module.finrank ℂ (SubmoduleElem Z)) → V} (hx : ∀ b, x b ∈ Z) {γ : ℝ}
    (m : PadicAlgCl ℓ)
    (h : ∀ p ∈ A, p ≠ 0 → ∃ G : V →ₗ[ℂ] W, (∀ v ∈ A, ∃ l : ℂ, G v = l • j v) ∧
      (∀ l : ℂ, G p = l • j p → Real.exp (-γ) ≤ ‖ιℓ l * m‖) ∧
      ∀ a b : Fin (Module.finrank ℂ (SubmoduleElem Z)), ∀ w ∈ Z, j w = G (x b) →
        ‖m * ιℓ (η a w)‖ ≤ 1) :
    ‖ιℓ (Matrix.of fun a b => η a (x b)).det‖ ≤ Real.exp (↑(Module.finrank ℂ (SubmoduleElem Z)) * γ) := by
  subst hZ
  -- (1) a basis ω of span A taken inside A
  obtain ⟨ω, hωA, hωspan, hωli⟩ := exists_fun_fin_finrank_span_eq ℂ A
  generalize hd : Module.finrank ℂ (SubmoduleElem (span ℂ A)) = d at *
  -- (2) the operator G k attached to the basis vector ω k, and its scalars on the basis
  have hex : ∀ k : Fin d, ∃ G : V →ₗ[ℂ] W, (∀ v ∈ A, ∃ l : ℂ, G v = l • j v) ∧
      (∀ l : ℂ, G (ω k) = l • j (ω k) → Real.exp (-γ) ≤ ‖ιℓ l * m‖) ∧
      ∀ a b : Fin d, ∀ w ∈ span ℂ A, j w = G (x b) → ‖m * ιℓ (η a w)‖ ≤ 1 :=
    fun k => h (ω k) (hωA k) (hωli.ne_zero k)
  choose G hGA hGlow hGint using hex
  have hsc : ∀ p k : Fin d, ∃ l : ℂ, G p (ω k) = l • j (ω k) := fun p k => hGA p (ω k) (hωA k)
  choose lam hlam using hsc
  -- (3) the coordinates of x b in the basis ω
  have hcoord : ∀ b : Fin d, ∃ P : Fin d → ℂ, x b = ∑ k, P k • ω k := fun b => by
    have := hx b
    rw [← hωspan] at this
    obtain ⟨P, hP⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
    exact ⟨P, hP.symm⟩
  choose P hP using hcoord
  -- (4) a point y of the integer ring such that no column of coefficients cancels
  let f : Fin d → MvPolynomial (Fin d) (PadicAlgCl ℓ) :=
    fun k => ∑ p, C (ιℓ (lam p k) * m) * X p
  obtain ⟨y, hy⟩ := exists_val_coeff_le_val_eval (NormedField.valuation (K := PadicAlgCl ℓ)) f
  let c : Fin d → PadicAlgCl ℓ := fun k => ∑ p, ιℓ (lam p k) * m * ((y p : _) : PadicAlgCl ℓ)
  have hceval : ∀ k, MvPolynomial.eval (⇑(algebraMap _ (PadicAlgCl ℓ)) ∘ y) (f k) = c k := by
    intro k
    simp only [f, c, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp]
    rfl
  have hclow : ∀ k, Real.exp (-γ) ≤ ‖c k‖ := by
    intro k
    have h1 := hy k (Finsupp.single k 1)
    rw [hceval k] at h1
    have hcoef : (f k).coeff (Finsupp.single k 1) = ιℓ (lam k k) * m := by
      simp only [f, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X',
        Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ k]
      simp
    rw [hcoef, NormedField.valuation_apply, NormedField.valuation_apply] at h1
    have h2 : ‖ιℓ (lam k k) * m‖ ≤ ‖c k‖ := by exact_mod_cast h1
    exact (hGlow k (lam k k) (hlam k k)).trans h2
  -- (5) the matrix  M = (ι η_a ω_k) · diag(c) · (ι P_bk), whose entries are integral
  let R : Subring (PadicAlgCl ℓ) := (NormedField.valuation (K := PadicAlgCl ℓ)).integer
  have hmemR : ∀ z : PadicAlgCl ℓ, z ∈ R ↔ ‖z‖ ≤ 1 := by
    intro z
    simp only [R, Valuation.mem_integer_iff, NormedField.valuation_apply]
    exact_mod_cast Iff.rfl
  let M1 : Matrix (Fin d) (Fin d) (PadicAlgCl ℓ) := Matrix.of fun a k => ιℓ (η a (ω k))
  let M3 : Matrix (Fin d) (Fin d) (PadicAlgCl ℓ) := Matrix.of fun k b => ιℓ (P b k)
  have hMent : ∀ a b, (M1 * Matrix.diagonal c * M3) a b =
      ∑ p, ((y p : _) : PadicAlgCl ℓ) * (m * ιℓ (η a (∑ k, P b k • lam p k • ω k))) := by
    intro a b
    -- expand the product, pull the ι-linear parts out of η a and sum over k and p
    have hexp : ∀ p : Fin d, ιℓ (η a (∑ k, P b k • lam p k • ω k)) =
        ∑ k, ιℓ (P b k) * ιℓ (lam p k) * ιℓ (η a (ω k)) := by
      intro p
      simp only [map_sum, map_smul, smul_eq_mul, map_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [hexp, Matrix.mul_apply, Matrix.diagonal_apply, M1, M3, c, Matrix.of_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => ?_
    ring
  -- every entry is integral
  have hint : IsIntMatrix R (M1 * Matrix.diagonal c * M3) := by
    intro a b
    rw [hMent a b]
    refine Subring.sum_mem _ fun p _ => mul_mem ?_ ?_
    · have hy1 : NormedField.valuation (K := PadicAlgCl ℓ) ((y p : _) : PadicAlgCl ℓ) ≤ 1 := (y p).2
      rw [NormedField.valuation_apply] at hy1
      exact (hmemR _).2 (by exact_mod_cast hy1)
    · rw [hmemR]
      have hw : (∑ k, P b k • lam p k • ω k) ∈ span ℂ A := by
        rw [← hωspan]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
      have hj : j (∑ k, P b k • lam p k • ω k) = G p (x b) := by
        rw [hP b, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, map_smul, map_smul, hlam p k, smul_comm, smul_smul]
      exact hGint p a b _ hw hj
  -- (6) the determinant of that integral matrix has norm at most 1
  have hdetM : ‖(M1 * Matrix.diagonal c * M3).det‖ ≤ 1 :=
    (hmemR _).1 (own_IsIntMatrix_det_mem hint)
  -- (7) ... and it factors as ι det(η x) · ∏ c_k
  have hN : (ιℓ : ℂ →+* PadicAlgCl ℓ).mapMatrix (Matrix.of fun a b => η a (x b)) = M1 * M3 := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, M1, M3]
    rw [hP b, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, map_mul]
    exact mul_comm _ _
  have hfac : (M1 * Matrix.diagonal c * M3).det =
      ιℓ (Matrix.of fun a b => η a (x b)).det * ∏ k, c k := by
    have h1 : ιℓ (Matrix.of fun a b => η a (x b)).det = M1.det * M3.det := by
      have := RingHom.map_det (ιℓ : ℂ →+* PadicAlgCl ℓ) (Matrix.of fun a b => η a (x b))
      exact this.trans (by rw [hN, Matrix.det_mul])
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, h1]
    ring
  -- (8) the product of the c_k is at least exp(-d γ)
  have hprod : Real.exp (-(d * γ)) ≤ ∏ k, ‖c k‖ := by
    calc Real.exp (-(d * γ)) = ∏ _k : Fin d, Real.exp (-γ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1; ring
      _ ≤ ∏ k, ‖c k‖ := Finset.prod_le_prod₀ (fun k _ => (Real.exp_pos (-γ)).le) (fun k _ => hclow k)
  have hfin : ‖ιℓ (Matrix.of fun a b => η a (x b)).det‖ * Real.exp (-(d * γ)) ≤ 1 := by
    calc _ ≤ ‖ιℓ (Matrix.of fun a b => η a (x b)).det‖ * ∏ k, ‖c k‖ :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖(M1 * Matrix.diagonal c * M3).det‖ := by
          rw [hfac, norm_mul, norm_prod]
      _ ≤ 1 := hdetM
  have := mul_le_mul_of_nonneg_right hfin (Real.exp_pos (d * γ)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at this
  exact this
end partG

section partH
open Polynomial Fintype Module Filter Isotypic Real LinearMap LevelPlaces.LevelForm Submodule IsApt
  NeZero PadicInt Units

theorem own_denominatorLe_of_clearing {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] (ι : PadicIso ℓ)
    {r n : Type} [Fintype r] [Fintype n] {O : AuxPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} (A : Set O.FormV) (hZ : span ℂ A = Z) (β : ℝ)
    (m : PadicAlgCl ℓ)
    (hclear : ∀ (Ξ Ξ' : Fin (finrank ℂ (SubmoduleElem Z)) →
        O.LevelForm (auxLevel O.toLevelPlaces O.incl) O.auxLevelChar O.κ O.detExp),
      (∀ (a : Fin (finrank ℂ (SubmoduleElem Z))) (j : PadicPlace ℓ), Ξ a ∈ integralForms j) →
      (∀ (b : Fin (finrank ℂ (SubmoduleElem Z))), Ξ' b ∈ integralForms
        { ιₚ := (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ιℓ.toRingHom } ∧ O.IsTested E Zᗮ (Ξ' b)) →
      ∀ p ∈ A, p ≠ 0 → ∃ G : _ →ₗ[ℂ] _,
        (∀ v ∈ A, ∃ l : ℂ, G v = l • toSmoothForm v) ∧
        (∀ l : ℂ, G p = l • toSmoothForm p →
          Real.exp (-(Fintype.card r * β)) ≤ ‖ιℓ l * m‖) ∧
        ∀ (a b : Fin (finrank ℂ (SubmoduleElem Z))), ∀ w ∈ Z,
          toSmoothForm w = G (Z.starProjection (Ξ' b)) →
          ‖m * ιℓ ((innerₛₗ ℂ ∘ Ξ) a w)‖ ≤ 1) :
    DenominatorLe ιℓ O E Z β := by
  intro d hd Ξ Ξ' hl hΞ
  subst hd
  -- Gram determinant bound, applied to the forms Ξ_a, to the projections of Ξ'_b onto Z
  -- and to the clearing operators supplied by `hclear`
  refine own_norm_gram_det_le_of_operators (A := A) hZ toSmoothForm (innerₛₗ ℂ ∘ Ξ)
    (x := fun b => Z.starProjection (Ξ' b)) ?_ (γ := Fintype.card r * β) m
    (fun p hp hp0 => hclear Ξ Ξ' hl hΞ p hp hp0)
  intro b
  exact Submodule.starProjection_apply_mem _ _

end partH
end RHClosure

/-! ## Identité des énoncés -/
example : (type_of% @RHClosure.own_classNumber_le.{u_1}) = (type_of% @classNumber_le.{u_1}) := rfl
example : (type_of% @RHClosure.own_twist_one_spec) = (type_of% @Data.twist_one_spec) := rfl
example : (type_of% @RHClosure.own_algebraMap_mem_cycloField) = (type_of% @Data.algebraMap_mem_cycloField) := rfl
example : (type_of% @RHClosure.own_range_tupleIdem_le.{0}) = (type_of% @Data.range_tupleIdem_le.{0}) := rfl
example : (type_of% @RHClosure.own_range_goodLift_le) = (type_of% @Data.range_goodLift_le) := rfl
example : (type_of% @RHClosure.own_isApt_auxPair) = (type_of% @isApt_auxPair) := rfl
example : (type_of% @RHClosure.own_isApt_rank_one) = (type_of% @isApt_rank_one) := rfl
example : (type_of% @RHClosure.own_lifts_auxLift) = (type_of% @Data.lifts_auxLift) := rfl
example : (type_of% @RHClosure.own_goodForms_inf_eigenPart_eq_bot) =
    (type_of% @Data.goodForms_inf_eigenPart_eq_bot) := rfl
example : (type_of% @RHClosure.own_norm_gram_det_le_of_operators) =
    (type_of% @norm_gram_det_le_of_operators) := rfl

assert_avoids RHClosure.own_classNumber_le : classNumber_le
assert_avoids RHClosure.own_twist_one_spec : Data.twist_one_spec
assert_avoids RHClosure.own_algebraMap_mem_cycloField : Data.algebraMap_mem_cycloField
assert_avoids RHClosure.own_range_tupleIdem_le : Data.range_tupleIdem_le
assert_avoids RHClosure.own_range_goodLift_le : Data.range_goodLift_le Data.range_tupleIdem_le
assert_avoids RHClosure.own_isApt_auxPair : isApt_auxPair
assert_avoids RHClosure.own_isApt_rank_one : isApt_rank_one
assert_avoids RHClosure.own_lifts_auxLift : Data.lifts_auxLift
assert_avoids RHClosure.own_goodForms_inf_eigenPart_eq_bot : Data.goodForms_inf_eigenPart_eq_bot Data.det_heckeOnGood_eq
assert_avoids RHClosure.own_norm_gram_det_le_of_operators : norm_gram_det_le_of_operators IsIntMatrix.det_mem
assert_avoids RHClosure.own_denominatorLe_of_clearing : norm_gram_det_le_of_operators denominatorLe_rowBudget

audit_external RHClosure.own_classNumber_le
audit_external RHClosure.own_twist_one_spec
audit_external RHClosure.own_algebraMap_mem_cycloField
audit_external RHClosure.own_range_tupleIdem_le
audit_external RHClosure.own_range_goodLift_le
audit_external RHClosure.own_isApt_auxPair
audit_external RHClosure.own_isApt_rank_one
audit_external RHClosure.own_lifts_auxLift
audit_external RHClosure.own_goodForms_inf_eigenPart_eq_bot
audit_external RHClosure.own_norm_gram_det_le_of_operators
audit_external RHClosure.own_denominatorLe_of_clearing

#print axioms RHClosure.own_classNumber_le
#print axioms RHClosure.own_range_goodLift_le
#print axioms RHClosure.own_isApt_auxPair
#print axioms RHClosure.own_isApt_rank_one
#print axioms RHClosure.own_lifts_auxLift
#print axioms RHClosure.own_goodForms_inf_eigenPart_eq_bot
#print axioms RHClosure.own_norm_gram_det_le_of_operators
#print axioms RHClosure.own_denominatorLe_of_clearing
