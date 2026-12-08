import Bridge.StepBQ3

/-!
# E517 (BR3) : étapes de dépliage de la balançoire, par notre dérivation

`own_exists_isAdmissibleComb_unfolding` a l'énoncé de `Data.exists_isAdmissibleComb_unfolding`
(New/Seesaw/SeesawTheorem.lean:81, paquet externe GRH de Levent Alpöge avec Claude, Apache 2.0).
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
universe u
variable {P}

def br3_Unf (D : Data P) (k : ℕ) : Prop := ∀ l : k ≤ 2 * D.ϱ + 2, ∀ {X s} [Fintype X] (Y : Grading (D.spaceY k) _ X s) (hs :
  s = 2 * D.ϱ + 1 - k) (a : _ → ℂ), ∃ κ, ∀ {ϑ} {M : ModuleCat.{u} ℂ} (S : (∀ i, _ ⧸ levelY ϑ i) → M),
  ∃ w, IsAdmissibleComb (fun y : ∀ i, localLevel _ {w | ↑ϑ.levelNorm ∉ w.1} ↦ S (⟦y · |>.1⟧)) .univ
  ϑ.levelNorm 1 (ϑ.Q = ∅) (D.cutBound ^ k) w ∧ (∀ (b : ∀ i, D.columnLevel i) (ω : _ →ₗ[ℂ] _),
  (∀ q, ω (S q) = S fun i ↦ (if _ : i < k then (D.gradingY i).inclXFin (b i) else 1) • q
  i) → ω w = w) ∧ ∀ (z : (D.spaceY k).Form (star (typeKernel (D.paramY k) _))) (φ :
  D.ramifiedColumns) (L : _ →ₗ[ℂ] _), (∀ ξ y, y (2 * D.ϱ + 2) = 1 → y 0 ∈ D.chosenLevel →
  let F := unfoldStage ϑ φ ξ y k l Y * z; Integrable F Y.ratBessel.qms → Y.ratBessel.qms[F] = a ξ *
    L (S (y ·))) → (D.spaceY k).quotMeasure[z * (liftChainY ϑ k (D.poincare φ)).1] = κ * L w

theorem br3_single {α Z : Type*} [AddCommGroup Z] [Module ℂ Z] (v : α → Z) {A : Set α} {n d : ℕ}
    {p : Prop} {x : α} (hx : x ∈ A) : IsAdmissibleComb v A n d p 1 (v x) := by
  classical
  refine ⟨Finsupp.single x 1, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hy)]
    exact hx
  · intro y
    rw [Finsupp.single_apply]
    split_ifs
    · rw [mul_one]; exact natCast_mem _ d
    · rw [mul_zero]; exact Subring.zero_mem _
  · intro _ σ
    rw [Finsupp.sum_single_index (by simp only [map_zero, norm_zero])]
    simp only [map_one, norm_one, le_refl]
  · rw [Finsupp.sum_single_index (zero_smul ℂ (v x)), one_smul]

theorem br3_comb_sum {α β Z : Type*} [AddCommGroup Z] [Module ℂ Z] (v : α → Z) {n d : ℕ} {p : Prop}
    {B : ℝ} (s : Finset β) (c : β → ℂ) (g : β → α)
    (hc : ∀ i ∈ s, (d : ℂ) * c i ∈ integralAway n)
    (hB : p → ∀ σ : ℂ ≃+* ℂ, ∑ i ∈ s, ‖σ (c i)‖ ≤ B) :
    IsAdmissibleComb v Set.univ n d p B (∑ i ∈ s, c i • v (g i)) := by
  classical
  -- the coefficient family: a sum of point masses at the chosen indices
  let r : α →₀ ℂ := ∑ i ∈ s, Finsupp.single (g i) (c i)
  have hr_apply : ∀ x, r x = ∑ i ∈ s.filter (fun i => g i = x), c i := by
    intro x
    simp only [r, Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.sum_filter]
  have hsupp : r.support ⊆ s.image g := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hx)
    have : x = g i := Finset.mem_singleton.1 (Finsupp.support_single_subset hxi)
    exact Finset.mem_image.2 ⟨i, hi, this.symm⟩
  refine ⟨r, ⟨fun x _ => Set.mem_univ x, ?_, ?_⟩, ?_⟩
  · intro x
    rw [hr_apply, Finset.mul_sum]
    exact Subring.sum_mem _ (fun i hi => hc i (Finset.mem_filter.1 hi).1)
  · intro hp σ
    have h0 : (r.sum fun _ b => ‖σ b‖) = ∑ x ∈ s.image g, ‖σ (r x)‖ :=
      Finsupp.sum_of_support_subset r hsupp _ (fun _ _ => by simp only [map_zero, norm_zero])
    have h1 : ∀ x, ‖σ (r x)‖ ≤ ∑ i ∈ s.filter (fun i => g i = x), ‖σ (c i)‖ := by
      intro x
      rw [hr_apply, map_sum]
      exact norm_sum_le _ _
    calc (r.sum fun _ b => ‖σ b‖) = ∑ x ∈ s.image g, ‖σ (r x)‖ := h0
      _ ≤ ∑ x ∈ s.image g, ∑ i ∈ s.filter (fun i => g i = x), ‖σ (c i)‖ :=
          Finset.sum_le_sum (fun x _ => h1 x)
      _ = ∑ i ∈ s, ‖σ (c i)‖ :=
          Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem g hi) _
      _ ≤ B := hB hp σ
  · simp only [r]
    rw [← Finsupp.sum_finset_sum_index (fun x => zero_smul ℂ (v x))
      (fun x b₁ b₂ => add_smul b₁ b₂ (v x))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finsupp.sum_single_index (zero_smul ℂ (v (g i)))]

theorem br3_norm_inv_nat_le (σ : ℂ ≃+* ℂ) (m : ℕ) : ‖σ ((m : ℂ)⁻¹)‖ ≤ 1 := by
  rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)


theorem br3_sum_reindex {H : Type*} [Group H] {M : Type*} [AddCommGroup M] [Module ℂ M]
    (S₀ A : Subgroup H) {J : Subgroup H} (T : Finset (H ⧸ J)) (p : S₀) 
    (hT : ∀ t, t ∈ T ↔ p • t ∈ T) (f : H ⧸ J → M) :
    ∑ t ∈ T, ((coverMultiplicity S₀ A T t : ℕ) : ℂ)⁻¹ • f (p • t) =
    ∑ t ∈ T, ((coverMultiplicity S₀ A T t : ℕ) : ℂ)⁻¹ • f t := by
  refine Finset.sum_equiv (MulAction.toPerm p) hT (fun t _ => ?_)
  show _ = ((coverMultiplicity S₀ A T (p • t) : ℕ) : ℂ)⁻¹ • f (p • t)
  rw [coverMultiplicity_smul]

theorem br3_invariance_step {P} (D : Data P) (k : ℕ) (l : k + 1 ≤ 2 * D.ϱ + 2)
    (A : Subgroup (Gf D.E (D.Y k)))
    (hA' : D.columnLevel k ≤ A.comap (D.gradingY k (by omega)).inclXFin) {ϑ : D.TameChar}
    (T : Finset (Gf D.E (D.Y k) ⧸ levelY ϑ k))
    (c₁ : ∀ p : (D.gradingY k (by omega)).besselFin, ↑p ∈ A → ∀ t, t ∈ T ↔ p • t ∈ T)
    {M : ModuleCat.{u} ℂ} (S : (∀ i, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M)
    (b : ∀ i, D.columnLevel i) (ω : M →ₗ[ℂ] M)
    (e : ∀ q, ω (S q) = S fun i ↦ (if _ : i < k + 1 then (D.gradingY i (by omega)).inclXFin (b i) else 1) • q i)
    (y : ∀ i, Gf D.E (D.Y i) ⧸ levelY ϑ i) :
    ω (∑ t ∈ T, ((coverMultiplicity (D.gradingY k (by omega)).besselFin A T t : ℕ) : ℂ)⁻¹ • S (update y k t)) =
    ∑ t ∈ T, ((coverMultiplicity (D.gradingY k (by omega)).besselFin A T t : ℕ) : ℂ)⁻¹ •
      S (update (fun i ↦ (if _ : i < k then (D.gradingY i (by omega)).inclXFin (b i) else 1) • y i) k t) := by
  -- the element of the finite Bessel group acting on the cuts
  have hmem : (D.gradingY k (by omega)).inclXFin (b k).1 ∈ (D.gradingY k (by omega)).besselFin := by
    exact (D.gradingY k (by omega)).snd_mem_besselFin ((D.gradingY k (by omega)).inclX_mem_besselGroup _)
  let p : (D.gradingY k (by omega)).besselFin := ⟨_, hmem⟩
  have hpA : (p : Gf D.E (D.Y k)) ∈ A := hA' (b k).2
  -- each term, after applying ω, is the term at the translated cut
  have hterm : ∀ t : Gf D.E (D.Y k) ⧸ levelY ϑ k,
      ω (S (update y k t)) =
      S (update (fun i ↦ (if _ : i < k then (D.gradingY i (by omega)).inclXFin (b i) else 1) • y i) k (p • t)) := by
    intro t
    rw [e]
    congr 1
    funext i
    by_cases hik : i = k
    · subst hik
      simp only [update_self, lt_add_iff_pos_right, Nat.lt_one_iff, dite_true]
      rfl
    · rw [update_of_ne hik, update_of_ne hik]
      have : i < k + 1 ↔ i < k := by omega
      by_cases h : i < k
      · rw [dif_pos (by omega), dif_pos h]
      · rw [dif_neg (by omega), dif_neg h]
  rw [map_sum]
  simp only [map_smul, hterm]
  exact br3_sum_reindex (M := ↑M) (D.gradingY k (by omega)).besselFin A T p (c₁ p hpA)
    (fun t => S (update (fun i ↦ (if _ : i < k then (D.gradingY i (by omega)).inclXFin (b i) else 1) • y i) k t))

theorem br3_card_T_le {P} (D : Data P) {k : ℕ} (hk : k ≤ D.m) (ϑ : D.TameChar) (e : ϑ.Q = ∅)
    (T : Finset (Gf D.E (D.Y k) ⧸ levelY ϑ k))
    (hT : ∀ ⦃x⦄, (⟦x⟧ : Gf D.E (D.Y k) ⧸ levelY ϑ k) ∈ T →
      x ∈ localLevel (D.Y k) {w | ↑ϑ.levelNorm ∉ w.asIdeal}) :
    T.card ≤ D.cutBound := by
  have hKf : ∀ t : T, (t.1.out : Gf D.E (D.Y k)) ∈ Kf D.E (D.Y k) := by
    intro t
    have h1 := hT (x := t.1.out) (by simpa using t.2)
    simpa [e, mem_Kf_iff, localLevel, Ideal.one_notMem] using h1
  let F : T → ↥(Kf D.E (D.Y k)) ⧸ (principalLevel (D.Y k) D.piGBar).subgroupOf (Kf D.E (D.Y k)) :=
    fun t => ⟦⟨t.1.out, hKf t⟩⟧
  have hinj : Injective F := by
    intro s t hst
    have h1 : (⟨s.1.out, hKf s⟩ : ↥(Kf D.E (D.Y k)))⁻¹ * ⟨t.1.out, hKf t⟩ ∈
        (principalLevel (D.Y k) D.piGBar).subgroupOf (Kf D.E (D.Y k)) := QuotientGroup.eq.1 hst
    have h2 : s.1.out⁻¹ * t.1.out ∈ principalLevel (D.Y k) D.piGBar := h1
    have h3 : s.1.out⁻¹ * t.1.out ∈ chosenLevel ⊓ Gf.trivialOn (D.Y k) ϑ.Q :=
      ⟨D.principalLevel_le_chosenLevel dvd_rfl h2, by simp [e]⟩
    have h4 : s.1.out⁻¹ * t.1.out ∈ levelY ϑ k := D.chosenLevel_inf_trivialOn_le ϑ h3
    have h5 : (⟦s.1.out⟧ : Gf D.E (D.Y k) ⧸ levelY ϑ k) = ⟦t.1.out⟧ := QuotientGroup.eq.2 h4
    exact Subtype.ext (by simpa using h5)
  have hfin : Nat.card T ≤ (principalLevel (D.Y k) D.piGBar).relIndex (Kf D.E (D.Y k)) := by
    have := Finite.card_le_of_injective' hinj
      (fun h0 => absurd h0 (by
        have := Fact.mk D.piGBar_ne_zero
        exact relIndex_ne_zero_of_isLevel _))
    exact this
  have hrel : (principalLevel (D.Y k) D.piGBar).relIndex (Kf D.E (D.Y k)) ≤
      D.gProd ^ (D.f * Fintype.card (D.Y k) ^ 2) := by
    have := relIndex_principalLevel_le (n := D.Y k) D.piGBar_ne_zero
    rwa [D.absNorm_piGBar, ← pow_mul] at this
  have hY : D.gProd ^ (D.f * Fintype.card (D.Y k) ^ 2) ≤ D.cutBound := by
    refine Nat.pow_le_pow_right (Nat.pos_of_ne_zero ?_) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (D.card_Y_le hk) 2))
    exact NeZero.out
  have : T.card = Nat.card T := (Nat.card_eq_fintype_card.trans (Fintype.card_coe T)).symm
  omega

theorem br3_comb_step {P} (D : Data P) (k : ℕ) (l : k + 1 ≤ 2 * D.ϱ + 2)
    (A : Subgroup (Gf D.E (D.Y k))) {ϑ : D.TameChar}
    (T : Finset (Gf D.E (D.Y k) ⧸ levelY ϑ k))
    (c₃ : ∀ ⦃x : Gf D.E (D.Y k)⦄, (⟦x⟧ : Gf D.E (D.Y k) ⧸ levelY ϑ k) ∈ T →
      x ∈ localLevel (D.Y k) {w | ↑ϑ.levelNorm ∉ w.asIdeal} ∧ (k = 0 → x ∈ chosenLevel))
    (c₄ : ∀ x : Gf D.E (D.Y k), (⟦x⟧ : Gf D.E (D.Y k) ⧸ levelY ϑ k) ∈ T →
      ∃ j, coverMultiplicity (D.gradingY k (by omega)).besselFin A T ⟦x⟧ ∣ ϑ.levelNorm ^ j)
    {M : ModuleCat.{u} ℂ} (S : (∀ i, Gf D.E (D.Y i) ⧸ levelY ϑ i) → M) {w : M}
    (h : IsAdmissibleComb (fun y : ∀ i, localLevel (D.Y i) {w | ↑ϑ.levelNorm ∉ w.asIdeal} =>
        ∑ t ∈ T, ((coverMultiplicity (D.gradingY k (by omega)).besselFin A T t : ℕ) : ℂ)⁻¹ •
          S (update (fun x => ⟦(y x).1⟧) k t)) Set.univ ϑ.levelNorm 1 (ϑ.Q = ∅) (D.cutBound ^ k) w) :
    IsAdmissibleComb (fun y : ∀ i, localLevel (D.Y i) {w | ↑ϑ.levelNorm ∉ w.asIdeal} =>
        S (fun x => ⟦(y x).1⟧)) Set.univ ϑ.levelNorm 1 (ϑ.Q = ∅) (D.cutBound ^ (k + 1)) w := by
  -- every cut is represented in the local level, so the cuts give indices of the target family
  have hmem : ∀ t : Gf D.E (D.Y k) ⧸ levelY ϑ k, t ∈ T →
      (t.out : Gf D.E (D.Y k)) ∈ localLevel (D.Y k) {w | ↑ϑ.levelNorm ∉ w.asIdeal} := by
    intro t ht
    exact (c₃ (x := t.out) (by simpa using ht)).1
  -- one step of the comb: the cut-sum of translates is an admissible comb of the target family
  have hstep : ∀ y : ∀ i, localLevel (D.Y i) {w | ↑ϑ.levelNorm ∉ w.asIdeal},
      IsAdmissibleComb (fun y : ∀ i, localLevel (D.Y i) {w | ↑ϑ.levelNorm ∉ w.asIdeal} =>
        S (fun x => ⟦(y x).1⟧)) Set.univ ϑ.levelNorm 1 (ϑ.Q = ∅) (D.cutBound : ℝ)
        (∑ t ∈ T, ((coverMultiplicity (D.gradingY k (by omega)).besselFin A T t : ℕ) : ℂ)⁻¹ •
          S (update (fun x => ⟦(y x).1⟧) k t)) := by
    intro y
    classical
    let g : (Gf D.E (D.Y k) ⧸ levelY ϑ k) → (∀ i, localLevel (D.Y i) {w | ↑ϑ.levelNorm ∉ w.asIdeal}) :=
      fun t => if ht : t ∈ T then update y k ⟨t.out, hmem t ht⟩ else y
    have hc : ∀ t ∈ T, ((1 : ℕ) : ℂ) * (((coverMultiplicity (D.gradingY k (by omega)).besselFin A T t : ℕ) : ℂ)⁻¹)
        ∈ integralAway ϑ.levelNorm := by
      intro t ht
      obtain ⟨j, hj⟩ := c₄ t.out (by simpa using ht)
      have hj' : coverMultiplicity (D.gradingY k (by omega)).besselFin A T t ∣ 1 * ϑ.levelNorm ^ j := by
        rw [one_mul]; simpa using hj
      have := div_mem_integralAway hj'
      simpa using this
    have hB : (ϑ.Q = ∅) → ∀ σ : ℂ ≃+* ℂ,
        ∑ t ∈ T, ‖σ (((coverMultiplicity (D.gradingY k (by omega)).besselFin A T t : ℕ) : ℂ)⁻¹)‖ ≤ D.cutBound := by
      intro e σ
      calc _ ≤ ∑ _t ∈ T, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => br3_norm_inv_nat_le σ _)
        _ = T.card := by simp
        _ ≤ D.cutBound := by exact_mod_cast br3_card_T_le D (by rw [D.m_eq_two_mul_varrho_add_two]; omega) ϑ e T (fun x hx => (c₃ hx).1)
    have key := br3_comb_sum (fun y : ∀ i, localLevel (D.Y i) {w | ↑ϑ.levelNorm ∉ w.asIdeal} =>
        S (fun x => ⟦(y x).1⟧)) (n := ϑ.levelNorm) (d := 1) (p := (ϑ.Q = ∅)) (B := (D.cutBound : ℝ))
        T (fun t => ((coverMultiplicity (D.gradingY k (by omega)).besselFin A T t : ℕ) : ℂ)⁻¹) g hc hB
    convert key using 1
    refine Finset.sum_congr rfl (fun t ht => ?_)
    congr 1
    simp only [g, dif_pos ht]
    congr 1
    funext x
    by_cases hx : x = k
    · subst hx
      simp only [update_self]
      exact (Quotient.out_eq t).symm
    · simp only [update_of_ne hx]
  refine own_bind h (d' := 1) (B' := (D.cutBound : ℝ)) (fun y _ => hstep y) (by simp) ?_
  intro _
  rw [pow_succ, abs_of_nonneg (by positivity)]
theorem br3_step (D : Data P) (k : ℕ) (ih : br3_Unf.{u} D k) : br3_Unf.{u} D (k+1) := by
  intro l X s _ Y₀ hs a
  subst hs
  choose A hA hA' T c₁ c₃ c₄ using D.exists_stage_cut k (by omega)
  let Y := D.gradingY k
  choose κ H₂ using fun ξ ↦ Y.exists_integral_eq_sum_over_cut A (a <| update ξ k ·)
  obtain ⟨κ', H⟩ := ih (by omega) Y rfl κ
  refine ⟨κ', fun {ϑ M} S => ?_⟩
  obtain ⟨w, hw1, hw2, hw3⟩ := H (fun y ↦ ∑ t ∈ T ϑ,
    (coverMultiplicity Y.besselFin A (T ϑ) t : ℂ)⁻¹ • S (update y k t))
  refine ⟨w, ?_, ?_, ?_⟩
  · exact br3_comb_step D k l A (T ϑ) (c₃ ϑ) (fun x hx => c₄ ϑ x (Or.inl hx)) S hw1
  · intro b ω e
    exact hw2 b ω (fun q => br3_invariance_step D k l A hA' (T ϑ) (c₁ ϑ) S b ω e q)
  · intro z φ L G
    obtain ⟨hA1, hB1⟩ := isArrow_datumY ϑ (D.m_eq_two_mul_varrho_add_two ▸ l)
    -- the index and the lift of the chain at stage k
    let ι : ℂ := (stdLevelIndex (levelY ϑ k) : ℂ)
    let Pk := liftChainY ϑ k (D.poincare φ)
    let zD : (D.spaceY k).Form (star (typeKernel (D.paramY k) (D.signsY k))) :=
      ι • formLift (thetaKernelY ϑ k).swap (star (typeKernel (D.paramY (k + 1)) (D.signsY (k + 1))))
        (star (typeKernel (D.paramY k) (D.signsY k))) (datumY ϑ k) z
    have hlift : ((liftChainY ϑ (k + 1)) (D.poincare ↑φ)).1 =
        ι • (formLift (thetaKernelY ϑ k) (typeKernel (D.paramY k) (D.signsY k))
          (typeKernel (D.paramY (k + 1)) (D.signsY (k + 1))) (datumY ϑ k) Pk).1 := by
      rfl
    have hswap := hA1.integral_mul_formLift_swap hB1 Pk z
    -- transposition: the integral against the lift at stage k + 1 is an integral against zD at stage k
    have hmain : ∫ x, (z.1 * ((liftChainY ϑ (k + 1)) (D.poincare ↑φ)).1) x ∂(D.spaceY (k + 1)).quotMeasure =
        ∫ x, (zD.1 * Pk.1) x ∂(D.spaceY k).quotMeasure := by
      have e1 : ∀ x, (z.1 * ((liftChainY ϑ (k + 1)) (D.poincare ↑φ)).1) x =
          ι * (z.1 x * (formLift (thetaKernelY ϑ k) (typeKernel (D.paramY k) (D.signsY k))
          (typeKernel (D.paramY (k + 1)) (D.signsY (k + 1))) (datumY ϑ k) Pk).1 x) := by
        intro x
        rw [Pi.mul_apply, hlift]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have e2 : ∀ x, (zD.1 * Pk.1) x =
          ι * (Pk.1 x * (formLift (thetaKernelY ϑ k).swap (star (typeKernel (D.paramY (k + 1)) (D.signsY (k + 1))))
          (star (typeKernel (D.paramY k) (D.signsY k))) (datumY ϑ k) z).1 x) := by
        intro x
        rw [Pi.mul_apply]
        show (ι • (formLift (thetaKernelY ϑ k).swap (star (typeKernel (D.paramY (k + 1)) (D.signsY (k + 1))))
          (star (typeKernel (D.paramY k) (D.signsY k))) (datumY ϑ k) z).1) x * Pk.1 x = _
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      simp only [e1, e2]
      rw [integral_const_mul, integral_const_mul]
      exact congrArg _ hswap
    rw [hmain]
    refine hw3 zD φ L ?_
    intro ξ y hy1 hy0 F hFint
    have hgen := isGeneric_unfoldStage ϑ φ.1 ξ y k (by omega)
    have hnz : ∀ g : _root_.G D.E (D.signsY k), F g ≠ 0 →
        coverMultiplicity Y.besselFin A (T ϑ) ↑g.2 ≠ 0 := by
      intro g hg
      have hP : unfoldStage ϑ φ.1 ξ y k (by omega) Y g ≠ 0 := left_ne_zero_of_mul hg
      obtain ⟨j, hj⟩ := c₄ ϑ g.2 (Or.inr ⟨φ.1, φ.2, ξ, y, g.1, hP, hy0⟩)
      exact ne_zero_of_dvd_ne_zero (by simp [prod_eq_zero_iff]) hj
    have hint : ∀ t : _root_.G D.E (D.signsY k), (t.2 : Gf D.E (D.Y k) ⧸ levelY ϑ k) ∈ T ϑ →
        ∫ r : ↥Y.besselGroup, F (↑r * t) ∂Y.besselMeasure =
        ↑(stdLevelIndex (levelY ϑ k)) * (a (update ξ k t.1) * L (S (update (fun x => (↑(y x) : Gf D.E (D.Y x) ⧸ levelY ϑ x)) k ↑t.2))) := by
      intro t ht
      have hu := Grading.integral_besselGroup_unfold (Y := Y) Y₀
        (rankTwist (D.chainChar ϑ (k + 1))) (datumY ϑ k) hgen t z.2.1 (hB1 z).1.2
      -- unfolding the integrand at the cut: F at r·t is ι times the unfolded theta integral
      have hF1 : ∀ r : ↥Y.besselGroup, F (↑r * t) =
          ι * (unfoldStage ϑ φ.1 ξ y k (by omega) Y ((r : _root_.G D.E (D.signsY k)) * t) *
          ∫ (h : _root_.G D.E (D.signsY (k + 1))),
            ((D.spaceY k).hom (D.spaceY (k + 1))).θ
                (((Space.twistedPairWeil (rankTwist (D.chainChar ϑ (k + 1)))) ((r : _root_.G D.E (D.signsY k)) * t, h)) (datumY ϑ k)) *
              z.1 h ∂(D.spaceY (k + 1)).quotMeasure) := by
        intro r
        have hco := hB1.coe_formLift z
        have hzD : zD.1 = ι • Space.lift (thetaKernelY ϑ k).swap (datumY ϑ k) z.1 := by
          show (ι • (formLift (thetaKernelY ϑ k).swap (star (typeKernel (D.paramY (k + 1)) (D.signsY (k + 1))))
            (star (typeKernel (D.paramY k) (D.signsY k))) (datumY ϑ k) z).1) = _
          rw [hco]
        show unfoldStage ϑ φ.1 ξ y k (by omega) Y ((r : _root_.G D.E (D.signsY k)) * t) *
          zD.1 ((r : _root_.G D.E (D.signsY k)) * t) = _
        rw [hzD, Pi.smul_apply, smul_eq_mul, mul_left_comm]
        rfl
      -- the stage k + 1 function at the shifted data is the unfolding step at the cut
      have hF2 : unfoldStage ϑ φ.1 (update ξ k t.1) (update y k t.2) (k + 1) l Y₀ =
          Y.unfoldStep Y₀ (rankTwist (D.chainChar ϑ (k + 1))) (datumY ϑ k)
            (unfoldStage ϑ φ.1 ξ y k (by omega) Y) t := by
        show (gradingY k (by omega)).unfoldStep Y₀ (rankTwist (D.chainChar ϑ (k + 1))) (datumY ϑ k)
          (unfoldStage ϑ φ.1 (update ξ k t.1) (update y k t.2) k (by omega) (gradingY k (by omega)))
          ((update ξ k t.1 k), (update y k t.2 k)) = _
        rw [unfoldStage_update ϑ φ.1 ξ y t.1 t.2 k (by omega) le_rfl]
        simp only [update_self]
        rfl
      have hy1' : (update y k t.2) (2 * D.ϱ + 2) = 1 := by
        rw [update_of_ne (by omega)]; exact hy1
      have hy0' : (update y k t.2) 0 ∈ chosenLevel := by
        by_cases hk0 : k = 0
        · subst hk0
          simp only [update_self]
          exact (c₃ ϑ (x := t.2) (by simpa using ht)).2 rfl
        · rw [update_of_ne (Ne.symm hk0)]; exact hy0
      have hG := G (update ξ k t.1) (update y k t.2) hy1' hy0'
      simp only [hF2] at hG
      have hG2 := hG hu.1
      have hup : (fun x => (↑(update y k t.2 x) : Gf D.E (D.Y x) ⧸ levelY ϑ x)) =
          update (fun x => (↑(y x) : Gf D.E (D.Y x) ⧸ levelY ϑ x)) k ↑t.2 := by
        funext x
        by_cases hx : x = k
        · subst hx; simp only [update_self]
        · simp only [update_of_ne hx]
      rw [hup] at hG2
      have e3 : ∫ r : ↥Y.besselGroup, F (↑r * t) ∂Y.besselMeasure =
          ι * ∫ r : ↥Y.besselGroup, (unfoldStage ϑ φ.1 ξ y k (by omega) Y ((r : _root_.G D.E (D.signsY k)) * t) *
          ∫ (h : _root_.G D.E (D.signsY (k + 1))),
            ((D.spaceY k).hom (D.spaceY (k + 1))).θ
                (((Space.twistedPairWeil (rankTwist (D.chainChar ϑ (k + 1)))) ((r : _root_.G D.E (D.signsY k)) * t, h)) (datumY ϑ k)) *
              z.1 h ∂(D.spaceY (k + 1)).quotMeasure) ∂Y.besselMeasure := by
        simp only [hF1]
        exact integral_const_mul _ _
      rw [e3, hu.2, hG2]
    have h3 := H₂ ξ (J := levelY ϑ k) (T := T ϑ)
      (fun t => L (S (update (fun x => (↑(y x) : Gf D.E (D.Y x) ⧸ levelY ϑ x)) k t))) hgen zD.2.1 hFint
      (c₁ ϑ) hnz hint
    rw [h3, map_sum]
    congr 1
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [map_smul, smul_eq_mul]
theorem br3_base (D : Data P) : br3_Unf.{u} D 0 := by
  intro l X s _ Y hs a
  subst hs
  refine ⟨a 1, fun {ϑ M} S => ⟨S (fun x => ⟦(((1 : ∀ i, localLevel (D.Y i) {w | ↑ϑ.levelNorm ∉ w.asIdeal}) x) : _).1⟧), ?_, ?_, ?_⟩⟩
  · have h := br3_single (fun y : ∀ i, localLevel (D.Y i) {w | ↑ϑ.levelNorm ∉ w.asIdeal} => S fun x => ⟦(y x).1⟧)
      (A := Set.univ) (n := ϑ.levelNorm) (d := 1) (p := (ϑ.Q = ∅)) (x := 1) (Set.mem_univ _)
    have e : ((D.cutBound : ℝ) ^ 0) = 1 := pow_zero _
    rw [e]
    exact h
  · intro b ω e
    rw [e]
    congr 1
    funext i
    simp
  · intro z φ L H
    have hP := D.filling_fits.poincareMap.2 (D.columnCoords φ)
    have h1 := (D.filling_fits.integral_poincare (φ := D.columnCoords φ) (Δ := (D.spaceY 0).Γ) le_rfl z.2)
    have h2 := (D.filling_fits.integral_poincare (φ := D.columnCoords φ) (Δ := Y.ratBessel) inf_le_left z.2)
    have h3 := H 1 1 rfl (one_mem _)
    -- the stage 0 function is the Poincaré series over the rational Bessel group
    have hU : unfoldStage ϑ φ.1 (1 : ∀ k, GInf D.E (D.signsY k)) (1 : ∀ k, Gf D.E (D.Y k)) 0 l Y =
        D.filling_fits.poincare (D.columnCoords φ.1) Y.ratBessel := rfl
    have hI : ∫ x, (z.1 * ((liftChainY ϑ 0) (D.poincare φ.1)).1) x ∂(D.spaceY 0).quotMeasure =
        integral ((D.spaceY 0).Γ.qms ℙ) (z.1 * D.filling_fits.poincare (D.columnCoords φ.1) (D.spaceY 0).Γ) := by
      have hfun : ((liftChainY ϑ 0) (D.poincare φ.1)).1 =
          D.filling_fits.poincare (D.columnCoords φ.1) (D.spaceY 0).Γ := hP
      rw [hfun]
    have h3' : Integrable (z.1 * D.filling_fits.poincare (D.columnCoords φ.1) Y.ratBessel) (Y.ratBessel.qms ℙ) →
        integral (Y.ratBessel.qms ℙ) (z.1 * D.filling_fits.poincare (D.columnCoords φ.1) Y.ratBessel) =
        a 1 * L (S fun x => ↑((1 : ∀ i, Gf D.E (D.Y i)) x)) := by
      rw [mul_comm z.1]
      exact h3
    rw [hI, h1.2, ← h2.2]
    exact h3' h2.1
theorem br3_all (D : Data P) : ∀ k, br3_Unf.{u} D k := fun k =>
  Nat.rec (br3_base.{u} D) (fun k ih => br3_step.{u} D k ih) k

theorem own_exists_isAdmissibleComb_unfolding.{v} :
    type_of% @Data.exists_isAdmissibleComb_unfolding.{v} :=
  fun {P} D k l {X s} _ Y hs a => br3_all.{v} D k l Y hs a

open Pointwise
section StageCut
variable (D : Data P)

theorem br3_stage_cut_zero (hk : 0 ≤ 2 * D.ϱ + 1) : let Y := D.gradingY 0 hk; ∃ A, IsLevel A ∧ D.columnLevel 0 ≤ A.comap
    Y.inclXFin ∧ ∀ ϑ, ∃ T : Finset (_ ⧸ levelY ϑ 0), (∀ p : Y.besselFin, ↑p ∈ A → ∀ t, t ∈ T ↔ p • t
    ∈ T) ∧ (∀ ⦃x⦄, ⟦x⟧ ∈ T → x ∈ localLevel _ {w | ↑ϑ.levelNorm ∉ w.1} ∧ (0 = 0 → x ∈ chosenLevel))
    ∧ ∀ x, (⟦x⟧ ∈ T ∨ ∃ φ ∈ D.ramifiedColumns, ∃ ξ y g, unfoldStage ϑ φ ξ y 0 hk.step Y (g, x) ≠ 0 ∧
    y 0 ∈ chosenLevel) → ∃ j, coverMultiplicity Y.besselFin A T ⟦x⟧ ∣ ϑ.levelNorm ^ j := by
  intro Y
  refine ⟨D.chosenLevel, inferInstance, ?_, fun ϑ => ?_⟩
  · -- the zero-th column level maps into the chosen level
    intro a h
    exact D.filling_fits.mem_stdPrincipalLevel_iff.2
      (D.filling_fits.finiteEquiv_inclX (1, a) ▸ D.columnLevel_zero_eq_comap.le h)
  · -- the target subgroup for the cuts: chosen level inside the local level
    have b : D.chosenLevel ≤ localLevel (D.Y 0) {w | ↑ϑ.levelNorm ∉ w.1} ⊓ D.chosenLevel := by
      refine le_inf ?_ le_rfl
      exact levelOf_le_Kf.trans Kf_le_localLevel
    -- a point of the chosen level conjugates the level of ϑ back into the chosen level (no power needed)
    have hD : ∀ x ∈ (D.chosenLevel (n := D.Y 0)).toSubmonoid.carrier,
        x ∈ localLevel (D.Y 0) {w | ↑ϑ.levelNorm ∉ w.1} ⊓ D.chosenLevel ∧
        ∃ n : ℕ, ∀ u ∈ levelY ϑ 0, (x * u * x⁻¹) ^ ϑ.levelNorm ^ n ∈ D.chosenLevel (n := D.Y 0) := by
      intro x hx
      have hx' : x ∈ D.chosenLevel (n := D.Y 0) := hx
      refine ⟨b hx', 0, fun u hu => ?_⟩
      rw [pow_zero, pow_one]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hx' (levelY_le_chosenLevel ϑ 0 hu)) (Subgroup.inv_mem _ hx')
    have hW : ∀ x : Gf D.E (D.Y 0), (∃ φ ∈ D.ramifiedColumns, ∃ ξ y g, unfoldStage ϑ φ ξ y 0 hk.step Y (g, x) ≠ 0 ∧
        y 0 ∈ chosenLevel) → ∃ r ∈ Y.besselFin, r * x ∈ (D.chosenLevel (n := D.Y 0)).toSubmonoid.carrier := by
      intro x h
      obtain ⟨φ, _, ξ, y, g, e, _⟩ := h
      have e' : D.filling_fits.poincare (D.columnCoords φ) (D.gradingY 0 hk).ratBessel (g, x) ≠ 0 := e
      obtain ⟨r, hr, hm⟩ := D.filling_fits.exists_besselFin_mul_mem_of_ne_zero (D.columnCoords φ) e'
      exact ⟨r, hr, hm⟩
    obtain ⟨T, h1, h2, h3⟩ := exists_cut_coverMultiplicity_dvd (E := D.E) (ι := D.Y 0) (S := Y.besselFin)
      (A := D.chosenLevel (n := D.Y 0)) (J := levelY ϑ 0) (k := inferInstance) (o := inferInstance)
      (levelY_le_chosenLevel ϑ 0) (q := ϑ.levelNorm) (IsLevel.isCompact (K := D.chosenLevel (n := D.Y 0)))
      (W := fun x => ∃ φ ∈ D.ramifiedColumns, ∃ ξ y g, unfoldStage ϑ φ ξ y 0 hk.step Y (g, x) ≠ 0 ∧
        y 0 ∈ chosenLevel) b hD hW
    refine ⟨T, h1, fun x hx => ?_, h3⟩
    have := h2 hx
    exact ⟨(Subgroup.mem_inf.1 this).1, fun _ => (Subgroup.mem_inf.1 this).2⟩

theorem br3_stage_cut_pos (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) (e : k ≠ 0) : let Y := D.gradingY k hk; ∃ A, IsLevel A ∧ D.columnLevel k ≤ A.comap
    Y.inclXFin ∧ ∀ ϑ, ∃ T : Finset (_ ⧸ levelY ϑ k), (∀ p : Y.besselFin, ↑p ∈ A → ∀ t, t ∈ T ↔ p • t
    ∈ T) ∧ (∀ ⦃x⦄, ⟦x⟧ ∈ T → x ∈ localLevel _ {w | ↑ϑ.levelNorm ∉ w.1} ∧ (k = 0 → x ∈ chosenLevel))
    ∧ ∀ x, (⟦x⟧ ∈ T ∨ ∃ φ ∈ D.ramifiedColumns, ∃ ξ y g, unfoldStage ϑ φ ξ y k hk.step Y (g, x) ≠ 0 ∧
    y 0 ∈ chosenLevel) → ∃ j, coverMultiplicity Y.besselFin A T ⟦x⟧ ∣ ϑ.levelNorm ^ j := by
  intro Y
  choose b β hb using Y.exists_isAdaptedAt
  have l {x y b β w} (h : Y.IsAdaptedAt y b β) (e : x.atPlace w = y.atPlace w) :=
    (hb x).ideleLogVal_eq h (by simpa)
  let Φ Q d i (w : ↥(star '' Q ∪ Q)) := ideleLogVal (β d i) w.1 - ideleLogVal (β 1 i) w.1
  obtain ⟨b₁, β₁, f, n⟩ :=
    Y.hasNearLines_zero (D.spansLattice_gradingY ..) le_rfl (x := 1) (Q := ∅) ⟨1, by simp⟩
  refine ⟨Kf .., inferInstance, fun _ ↦ (Y.inclXFin_mem_Kf (D.spansLattice_gradingY ..) D.piIdele_spec ·.2), fun ϑ ↦ ?_⟩
  have hfin : (Set.Icc (-(k : Fin (2 * D.ϱ + 1 - k) → ↥(star '' ((ϑ.Q : Finset _) : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.E))) ∪ ((ϑ.Q : Finset _) : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.E)))) → ℤ)) k).Finite := Set.finite_Icc _ _
  have hcomp := ((hfin.image (componentOn _ ϑ.Q ∘ invFun (Φ ϑ.Q))).isCompact.mul isCompact_Kf)
  let B : Subgroup (Gf D.E (D.Y k)) := localLevel (D.Y k) {w | ↑ϑ.levelNorm ∉ w.1} ⊓ ⨅ (_ : k = 0), D.chosenLevel
  have hKB : Kf D.E (D.Y k) ≤ B := le_inf Kf_le_localLevel (le_iInf fun h => absurd h e)
  set Dset : Set (Gf D.E (D.Y k)) := (⇑(componentOn (D.Y k) ↑ϑ.Q) ∘ invFun (Φ ↑ϑ.Q) '' Set.Icc (-↑k) ↑k) *
    ((Kf D.E (D.Y k) : Subgroup (Gf D.E (D.Y k))) : Set (Gf D.E (D.Y k))) with hDset
  let W : Gf D.E (D.Y k) → Prop := fun x => ∃ φ ∈ D.ramifiedColumns, ∃ ξ y g,
    unfoldStage ϑ φ ξ y k hk.step Y (g, x) ≠ 0 ∧ y 0 ∈ chosenLevel
  have hD : ∀ x ∈ Dset, x ∈ B ∧ ∃ n : ℕ, ∀ u ∈ levelY ϑ k, (x * u * x⁻¹) ^ ϑ.levelNorm ^ n ∈ Kf D.E (D.Y k) := by
    intro x hx
    obtain ⟨c, ⟨y, _, hc⟩, z, hz, hxz⟩ := hx
    have hcout : ∀ w, ¬ (w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) → c.atPlace w = 1 := by
      intro w hw
      have hsup : c ∈ supportedOn (D.Y k) ((ϑ.Q : Finset _) : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.E))) :=
        hc ▸ Gf.componentOn_mem_supportedOn
      exact Gf.mem_supportedOn.1 hsup w (fun h => hw (Or.inl h)) (fun h => hw (Or.inr h))
    subst hxz
    -- first part: the point lies in the local level away from the places of the modulus
    have hB : (fun x1 x2 => x1 * x2) c z ∈ B := by
      refine Subgroup.mem_inf.2 ⟨?_, Subgroup.mem_iInf.2 (fun h => absurd h e)⟩
      intro w hw
      have hw' : ¬ (w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) := fun h => hw (D.levelNorm_mem_and_notMem_of_mem_Q ϑ h).1
      show (c * z).atPlace w ∈ Kw (D.Y k) w
      rw [map_mul, hcout w hw', one_mul]
      exact mem_Kf_iff.1 hz w
    refine ⟨hB, ?_⟩
    set x : Gf D.E (D.Y k) := (fun x1 x2 => x1 * x2) c z with hxdef
    have hev : ∀ w ∈ ϑ.Q, ∀ᶠ n in Filter.atTop, ∀ u ∈ levelY ϑ k,
        ((x * u * x⁻¹) ^ ϑ.levelNorm ^ n).atPlace w ∈ Kw (D.Y k) w := by
      intro w hw
      have hnh : (fun g : GL (D.Y k) (LocField w) => (x.atPlace w) * g * (x.atPlace w)⁻¹) ⁻¹'
          (Kw (D.Y k) w : Set (GL (D.Y k) (LocField w))) ∈ nhds 1 :=
        ((isOpen_Kw w).preimage (continuous_conj (x.atPlace w))).mem_nhds (by simp)
      refine (eventually_localCongruence_subset (n := D.Y k) (w := w) hnh).mono fun n H u hu => ?_
      have hu0 : u.atPlace w ∈ localCongruence (D.Y k) w 0 :=
        mem_localCongruence_zero.2 ⟨mem_Kf_iff.1 (levelOf_le_Kf hu) w,
          congrFun (mem_levelOf.1 hu).2 (.inr ⟨w, hw⟩)⟩
      have hpow := pow_pow_mem_localCongruence (D.levelNorm_mem_and_notMem_of_mem_Q ϑ (.inl hw)).1 hu0 n
      have := H hpow
      simpa [map_pow, map_mul] using this
    obtain ⟨n, hn⟩ := (ϑ.Q.eventually_all.2 hev).exists
    refine ⟨n, fun u hu => mem_Kf_iff.2 fun w => ?_⟩
    by_cases hwQ : w ∈ ϑ.Q
    · exact hn w hwQ u hu
    by_cases hsw : star w ∈ ϑ.Q
    · have := hn (star w) hsw u hu
      rw [Gf.atPlace_star_mem_iff] at this
      exact this
    · have hx1 : x.atPlace w = z.atPlace w := by
        rw [hxdef]
        show (c * z).atPlace w = _
        rw [map_mul, hcout w (by tauto), one_mul]
      have hzw : z.atPlace w ∈ Kw (D.Y k) w := mem_Kf_iff.1 hz w
      have huw : u.atPlace w ∈ Kw (D.Y k) w := mem_Kf_iff.1 (levelOf_le_Kf hu) w
      rw [map_pow, map_mul, map_mul, map_inv, hx1]
      exact Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hzw huw) (Subgroup.inv_mem _ hzw)) _
  have hW : ∀ x, W x → ∃ r ∈ Y.besselFin, r * x ∈ Dset := by
    intro x hx
    obtain ⟨φ, hφ, ξ, y, g, hne, hy0⟩ := hx
    have hnl := hasNearLines_of_unfoldStage_ne_zero ϑ ξ y ⟨φ, hφ⟩ hy0 k hk (g, x) hne
    obtain ⟨b', β', hg, hlog⟩ := hnl
    -- the chosen adapted basis at x has the same string valuations as the near-lines basis
    have hgx : Y.IsAdaptedAt x b' β' := hg
    have hx1 : ∀ i w, ideleLogVal (β' i) w = ideleLogVal (β x i) w := fun i w =>
      (hb x).ideleLogVal_eq hgx rfl i
    have hx2 : ∀ i w, ideleLogVal (β₁ i) w = ideleLogVal (β 1 i) w := fun i w =>
      (hb 1).ideleLogVal_eq f rfl i
    -- the string valuation vector of x lies in the box [-k, k]
    have hbox : Φ ↑ϑ.Q x ∈ Set.Icc (-(k : Fin (2 * D.ϱ + 1 - k) → ↥(star '' ((ϑ.Q : Finset _) : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.E))) ∪ ((ϑ.Q : Finset _) : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.E)))) → ℤ)) k := by
      have key : ∀ (i : Fin (2 * D.ϱ + 1 - k)) (w : ↥(star '' ((ϑ.Q : Finset _) : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.E))) ∪ ((ϑ.Q : Finset _) : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.E))))),
          |Φ ↑ϑ.Q x i w| ≤ k := by
        intro i w
        have hq : w.1 ∈ ϑ.Q ∨ star w.1 ∈ ϑ.Q := by
          rcases w.2 with ⟨q, hq, hqw⟩ | hq
          · right; rw [← hqw, star_star]; exact hq
          · left; exact hq
        have h1 := hlog i w.1
        have h2 := n i w.1
        rw [if_pos hq] at h1
        simp only [Finset.notMem_empty, or_self, if_false, Nat.cast_zero] at h2
        have hΦ : Φ ↑ϑ.Q x i w = ideleLogVal (β' i) w.1 - ideleLogVal (β₁ i) w.1 := by
          show ideleLogVal (β x i) w.1 - ideleLogVal (β 1 i) w.1 = _
          rw [hx1, hx2]
        rw [hΦ]
        rw [abs_le] at h1 h2 ⊢
        constructor <;> omega
      refine ⟨fun i w => ?_, fun i w => ?_⟩
      · have := (abs_le.1 (key i w)).1
        simpa using this
      · have := (abs_le.1 (key i w)).2
        simpa using this
    -- the representative of this box point supported on Q ∪ Q̄
    have hΦd : Φ ↑ϑ.Q (invFun (Φ ↑ϑ.Q) (Φ ↑ϑ.Q x)) = Φ ↑ϑ.Q x := Function.invFun_eq ⟨x, rfl⟩
    set d : Gf D.E (D.Y k) := invFun (Φ ↑ϑ.Q) (Φ ↑ϑ.Q x) with hd
    set x'' : Gf D.E (D.Y k) := componentOn (D.Y k) ↑ϑ.Q d with hx''
    have hvals : ∀ (i : Fin (2 * D.ϱ + 1 - k)) (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.E)),
        ideleLogVal (β x'' i) w = ideleLogVal (β' i) w := by
      intro i w
      by_cases hw : w ∈ ((ϑ.Q : Finset _) : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.E))) ∨
          star w ∈ ((ϑ.Q : Finset _) : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.E)))
      · have hat : x''.atPlace w = d.atPlace w := by
          simp only [hx'', Gf.atPlace_componentOn]
          rw [if_pos (by exact hw)]
        have h1 : ideleLogVal (β d i) w = ideleLogVal (β x'' i) w :=
          l (x := x'') (y := d) (w := w) (hb d) hat i
        have hwQ : w ∈ star '' ((ϑ.Q : Finset _) : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.E))) ∪
            ((ϑ.Q : Finset _) : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers D.E))) := by
          rcases hw with hw | hw
          · exact Or.inr hw
          · exact Or.inl ⟨star w, hw, star_star w⟩
        have h2 : ideleLogVal (β d i) w - ideleLogVal (β 1 i) w = ideleLogVal (β x i) w - ideleLogVal (β 1 i) w :=
          congrFun (congrFun (hΦd.trans rfl) i) ⟨w, hwQ⟩
        have h5 := hx1 i w
        rw [← h1]
        omega
      · have hat : x''.atPlace w = (1 : Gf D.E (D.Y k)).atPlace w := by
          simp only [hx'', Gf.atPlace_componentOn]
          rw [if_neg (by exact hw)]
          simp
        have h1 : ideleLogVal (β 1 i) w = ideleLogVal (β x'' i) w :=
          l (x := x'') (y := 1) (w := w) (hb 1) hat i
        have h3 := hlog i w
        have h4 := n i w
        have hw' : ¬ (w ∈ ϑ.Q ∨ star w ∈ ϑ.Q) := by simpa using hw
        rw [if_neg hw'] at h3
        simp only [Finset.notMem_empty, or_self, if_false, Nat.cast_zero] at h4
        have h6 := hx2 i w
        rw [← h1]
        rw [abs_le] at h3 h4
        omega
    -- equal string valuations put x'' and x in the same Bessel double coset
    obtain ⟨κ, hκ, hr⟩ := hgx.exists_mem_besselFin (hb x'') (fun i w _ => hvals i w)
    refine ⟨x'' * κ * x⁻¹, hr, ?_⟩
    rw [inv_mul_cancel_right]
    exact ⟨x'', ⟨Φ ↑ϑ.Q x, hbox, rfl⟩, κ, hκ, rfl⟩
  refine Exists.elim (exists_cut_coverMultiplicity_dvd (E := D.E) (ι := D.Y k) (S := Y.besselFin)
      (A := Kf D.E (D.Y k)) (J := levelY ϑ k) (k := inferInstance) (o := inferInstance) levelOf_le_Kf (q := ϑ.levelNorm)
      hcomp (B := B) hKB hD hW) (fun T ⟨h1, h2, h3⟩ => ?_)
  refine ⟨T, h1, fun x hx => ?_, h3⟩
  have := h2 hx
  exact ⟨(Subgroup.mem_inf.1 this).1, fun h0 => Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 this).2 h0⟩

end StageCut

theorem own_exists_stage_cut : type_of% @Data.exists_stage_cut := by
  intro P D k hk
  rcases eq_or_ne k 0 with rfl | e
  · exact br3_stage_cut_zero D hk
  · exact br3_stage_cut_pos D k hk e

end RHClosure

/-! ### Contrôles -/

assert_avoids RHClosure.own_exists_isAdmissibleComb_unfolding : Data.exists_isAdmissibleComb_unfolding
assert_avoids RHClosure.own_exists_stage_cut : Data.exists_stage_cut
assert_avoids RHClosure.br3_single : IsAdmissibleComb.single

#print axioms RHClosure.own_exists_isAdmissibleComb_unfolding
#print axioms RHClosure.own_exists_stage_cut

audit_external RHClosure.own_exists_isAdmissibleComb_unfolding
audit_external RHClosure.own_exists_stage_cut

section StatementChecks
set_option linter.unusedVariables false
example : (type_of% @RHClosure.own_exists_isAdmissibleComb_unfolding.{0}) =
    (type_of% @Data.exists_isAdmissibleComb_unfolding.{0}) := rfl
example : (type_of% @RHClosure.own_exists_stage_cut) = (type_of% @Data.exists_stage_cut) := rfl
end StatementChecks
