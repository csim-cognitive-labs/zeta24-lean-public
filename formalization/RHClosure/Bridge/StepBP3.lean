import Bridge.StepBJ1
import Bridge.StepBL3
import New.Endgame.ShortAndEnough
import New.Rows.MonomialCoefficientVector

/-!
# E515 (BP3) : la forme courte (Théorème A) et ses entrées élémentaires, par nos preuves

Pré-enregistrement : `RHV6Fresh/PREENREGISTREMENT_E515_LA_LIMITE_LOCALE_COUCHE_3_ESSAIS_LIBRES_20261205.md`.
`own_short_forms` a l'énoncé de `Data.short_forms` (New/Endgame/ShortAndEnough.lean, paquet externe GRH de Levent
Alpöge avec Claude, Apache 2.0). Entrées redémontrées ici : `own_sum_allowedLoss_mul_log_le`, `own_IndexDvd_sup`
(avec `own_IndexDvd_of_le`, `own_IndexDvd_trans`, `own_IndexDvd_map`), `own_N_prime`, `own_log_N_mem_window`,
`own_weylNormSq_comp_smul`. Les définitions du paquet sont gardées.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option linter.deprecated false

attribute [-instance] complexPlace instSecondCountableTopologyComplex_lib instContinuousAddComplex_lib
  instValuativeArcComplex
attribute [-instance] IsAICLocal.toIsDomain instIsAICLocal instIsAICOfIsAlgClosed

open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm Data

namespace RHClosure

/-! ### Index d'un sous-module -/

section IndexSection
open Matrix Pointwise
variable {O U V ι} [CommRing O] [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]

theorem own_IndexDvd_of_le {M N : Submodule O V} {z : O} (h : M ≤ N) : IndexDvd M N z := by
  intro n Φ hΦ
  refine ⟨1, ?_, ?_⟩
  · rw [Matrix.det_one]; exact one_dvd _
  · intro i
    have : ∑ k, (1 : Matrix (Fin n) (Fin n) O) i k • Φ k = Φ i := by
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
    rw [this]
    exact h (hΦ i)

theorem own_IndexDvd_trans {M N P : Submodule O V} {z a : O} (h : IndexDvd M N z)
    (g : IndexDvd N P a) : IndexDvd M P (z * a) := by
  intro n Φ hΦ
  obtain ⟨m, hm, hmN⟩ := h n Φ hΦ
  obtain ⟨m', hm', hm'P⟩ := g n (fun i => ∑ k, m i k • Φ k) hmN
  refine ⟨m' * m, ?_, ?_⟩
  · rw [Matrix.det_mul, mul_comm]
    exact mul_dvd_mul hm hm'
  · intro j
    have : ∑ k, (m' * m) j k • Φ k = ∑ i, m' j i • ∑ k, m i k • Φ k := by
      simp only [Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
    rw [this]
    exact hm'P j

theorem own_IndexDvd_map {M N : Submodule O V} {M' N' : Submodule O U} {z : O}
    (h : IndexDvd M N z) (f : V →ₗ[O] U) (a : M' ≤ M.map f ⊔ N') (b : N.map f ≤ N') :
    IndexDvd M' N' z := by
  intro n Φ hΦ
  have hsplit : ∀ k, ∃ x ∈ M, ∃ y ∈ N', f x + y = Φ k := fun k => by
    obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, e⟩ := Submodule.mem_sup.1 (a (hΦ k))
    exact ⟨x, hx, y, hy, e⟩
  choose x hx y hy e using hsplit
  obtain ⟨m, hm, hmN⟩ := h n x hx
  refine ⟨m, hm, fun i => ?_⟩
  have h1 : ∑ k, m i k • Φ k = f (∑ k, m i k • x k) + ∑ k, m i k • y k := by
    simp only [map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
    exact Finset.sum_congr rfl (fun k _ => by rw [e k])
  rw [h1]
  exact N'.add_mem (b ⟨_, hmN i, rfl⟩) (N'.sum_mem fun k _ => N'.smul_mem _ (hy k))

theorem own_IndexDvd_sup {M : Submodule O V} {N' : Submodule O U} {z : O} {f : ι → V →ₗ[O] U}
    (h : ∀ i, IndexDvd M (Submodule.comap (f i) N') z) (s : Finset ι) :
    IndexDvd (span O (Set.image2 (f ·) (s : Set ι) M ∪ N')) N' (z ^ #s) := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    have : span O (Set.image2 (f ·) ((∅ : Finset ι) : Set ι) (M : Set V) ∪ (N' : Set U)) = N' := by
      rw [Finset.coe_empty, Set.image2_empty_left, Set.empty_union, Submodule.span_eq]
    rw [this, Finset.card_empty, pow_zero]
    exact own_IndexDvd_of_le (le_refl N')
  | cons i s hi ih =>
    have hstep : IndexDvd (span O (Set.image2 (f ·) ((Finset.cons i s hi : Finset ι) : Set ι) M ∪ N'))
        (span O (Set.image2 (f ·) (s : Set ι) M ∪ N')) z := by
      refine own_IndexDvd_map (h i) (f i) ?_ ?_
      · refine span_le.2 ?_
        rintro w (⟨j, hj, x, hx, rfl⟩ | hw)
        · rcases Finset.mem_cons.1 (by exact_mod_cast hj) with rfl | hj'
          · exact Submodule.mem_sup_left ⟨x, hx, rfl⟩
          · exact Submodule.mem_sup_right (subset_span (Or.inl ⟨j, by exact_mod_cast hj', x, hx, rfl⟩))
        · exact Submodule.mem_sup_right (subset_span (Or.inr hw))
      · rintro _ ⟨x, hx, rfl⟩
        exact subset_span (Or.inr hx)
    rw [Finset.card_cons, pow_succ']
    exact own_IndexDvd_trans hstep ih

end IndexSection

/-! ### Norme de Weyl et un scalaire -/

section WeylSection
open Matrix
variable {Φ R} [CommRing R] [Fintype Φ] {n} [∀ τ : Φ, Fintype (n τ)] {κ} (ξ : WeylIndexFam n κ → ℂ)

theorem own_weylNormSq_smul (t : ℂ) :
    weylNormSq (t • ξ) = ‖t‖ ^ 2 * weylNormSq ξ := by
  unfold weylNormSq
  have h1 : star (t • ξ) ⬝ᵥ ((weylGram n κ).map (↑) *ᵥ (t • ξ))
      = ((‖t‖ ^ 2 : ℝ) : ℂ) * (star ξ ⬝ᵥ ((weylGram n κ).map (↑) *ᵥ ξ)) := by
    rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]
    congr 1
    rw [Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']
  rw [h1, Complex.re_ofReal_mul]

theorem own_weylNormSq_comp_smul (σ : ℂ ≃+* ℂ) (t : ℂ) :
    weylNormSq (σ ∘ (t • ξ)) = ‖σ t‖ ^ 2 * weylNormSq (σ ∘ ξ) := by
  have : (σ ∘ (t • ξ)) = σ t • (σ ∘ ξ) := by
    funext i; simp [map_mul]
  rw [this, own_weylNormSq_smul]

end WeylSection

/-! ### Le niveau N -/

section LevelSection
variable {P : Parameters} (D : Data P)

theorem own_N_prime : D.N.Prime := by
  unfold Data.N
  refine (Classical.choose_spec (p := fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD P.Mω D.s ^ 2] ∧
    Real.log p ∈ Set.Icc D.logLevelTarget (D.logLevelTarget + √D.logB)) ?_).1

theorem own_log_N_mem_window :
    Real.log D.N ∈ Set.Icc D.logLevelTarget (D.logLevelTarget + √D.logB) := by
  unfold Data.N
  refine (Classical.choose_spec (p := fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD P.Mω D.s ^ 2] ∧
    Real.log p ∈ Set.Icc D.logLevelTarget (D.logLevelTarget + √D.logB)) ?_).2.2

end LevelSection

/-! ### La somme des pertes permises -/

section SizeSection
variable {P : Parameters} (D : Data P)

theorem own_sum_allowedLoss_mul_log_le (U : Finset ℕ) :
    ∑ p ∈ U, D.allowedLoss p * Real.log p ≤ D.budget := by
  classical
  have hm : 10000 ≤ D.m := own_nat_le_of_hasLogBound D
  have hmR : (10000 : ℝ) ≤ D.m := by exact_mod_cast hm
  have hX1pos : 0 < D.logX₁ := own_hasLogBound_pos D
  have hx1 : 1 ≤ D.x₁ := Real.one_le_exp hX1pos.le
  have hlogx1 : Real.log D.x₁ = D.logX₁ := Real.log_exp _
  have hscale1 : 2 * (12 * ((D.f : ℝ) * D.logB ^ 2 * D.a * D.logX₁) * (1 + D.logX₁)) ≤ D.budget :=
    own_le_of_hasLogBound D
  have hscale2 : 2 * (4 * (D.m : ℝ) * D.f * D.b * Real.log D.N) ≤ D.budget :=
    own_le_of_hasLogBound D
  have hf0 : (0 : ℝ) ≤ D.f := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ D.a := Nat.cast_nonneg _
  have hb0 : 0 < D.logB := own_hasLogBound_pos D
  set K : ℝ := D.f * D.logB ^ 2 * D.a * D.logX₁ with hK
  have hK0 : 0 ≤ K := by positivity
  set C := ⌊D.x₁⌋₊ with hC
  -- the facts on a non-split prime
  have hns : ∀ p ∈ D.nonsplitPrimes, p.Prime ∧ (p : ℝ) < D.x₁ ∧ p ≤ C := by
    intro p hp
    obtain ⟨hr, hpr, _⟩ := Finset.mem_filter.1 hp
    have h1 : (p : ℝ) < D.x₁ := Nat.lt_ceil.1 (Finset.mem_range.1 hr)
    exact ⟨hpr, h1, Nat.le_floor h1.le⟩
  -- harmonic bound
  have hHarm : ∑ c ∈ Finset.Icc 1 C, ((c : ℕ) : ℝ)⁻¹ ≤ 1 + D.logX₁ := by
    have h1 := harmonic_floor_le_one_add_log D.x₁ hx1
    rw [hlogx1] at h1
    have h2 : ((harmonic C : ℚ) : ℝ) = ∑ c ∈ Finset.Icc 1 C, ((c : ℕ) : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]; push_cast; rfl
    rw [← h2]; exact h1
  -- step 1: reduction to the non-split primes and N
  have hnn : ∀ p : ℕ, 0 ≤ Real.log p := fun p => Real.log_natCast_nonneg p
  have hloss0 : ∀ p : ℕ, 0 ≤ D.loss p := by
    intro p
    unfold Data.loss
    split_ifs <;> positivity
  have hstep1 : ∑ p ∈ U, D.allowedLoss p * Real.log p ≤
      ∑ p ∈ D.nonsplitPrimes, 3 * D.loss p * Real.log p
        + 4 * (D.m : ℝ) * D.f * D.b * Real.log D.N := by
    have hpt : ∀ p ∈ U, D.allowedLoss p * Real.log p ≤
        (if p ∈ D.nonsplitPrimes then 3 * D.loss p * Real.log p else 0)
        + (if p = D.N then 4 * (D.m : ℝ) * D.f * D.b * Real.log p else 0) := by
      intro p _
      unfold Data.allowedLoss
      by_cases h1 : p ∈ D.nonsplitPrimes
      · simp only [h1, ↓reduceIte]
        have : (0:ℝ) ≤ (if p = D.N then 4 * (D.m : ℝ) * D.f * D.b * Real.log p else 0) := by
          split_ifs
          · have := hnn p; positivity
          · exact le_refl _
        linarith
      · by_cases h2 : p = D.N
        · subst h2
          simp only [h1, ↓reduceIte, zero_add]
          exact le_refl _
        · simp only [h1, h2, ↓reduceIte, zero_add, zero_mul]; exact le_refl _
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2) ?_
      intro p _ _
      have := hloss0 p; have := hnn p; positivity
    · rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_refl _
      · have := hnn D.N; positivity
  -- step 2: pointwise bound on a non-split prime
  have hterm : ∀ p ∈ D.nonsplitPrimes, 3 * D.loss p * Real.log p ≤
      3 * K * ((p : ℝ)⁻¹ + ite (D.IsShortPrime p) ((D.m : ℝ) / p) 0) := by
    intro p hp
    obtain ⟨hpr, hpx, _⟩ := hns p hp
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hpr.pos
    have hlogp : Real.log p ≤ D.logX₁ := by
      rw [← hlogx1]; exact Real.log_le_log hp0 hpx.le
    have hs : (if D.IsShortPrime p then (D.m : ℝ) else 1) / p ≤
        (p : ℝ)⁻¹ + ite (D.IsShortPrime p) ((D.m : ℝ) / p) 0 := by
      by_cases h : D.IsShortPrime p
      · simp only [h, ↓reduceIte]
        have : 0 ≤ (p : ℝ)⁻¹ := by positivity
        linarith
      · simp only [h, ↓reduceIte, add_zero, one_div]; exact le_refl _
    have hs0 : 0 ≤ (if D.IsShortPrime p then (D.m : ℝ) else 1) / p := by
      split_ifs <;> positivity
    have hl : D.loss p = D.f * D.logB ^ 2 * ((D.a : ℝ) *
        ((if D.IsShortPrime p then (D.m : ℝ) else 1) / p)) := by
      unfold Data.loss; rw [Nat.cast_ite, Nat.cast_one]; ring
    calc 3 * D.loss p * Real.log p
        = 3 * (D.f * D.logB ^ 2 * D.a) * (((if D.IsShortPrime p then (D.m : ℝ) else 1) / p) * Real.log p) := by
          rw [hl]; ring
      _ ≤ 3 * (D.f * D.logB ^ 2 * D.a) * (((if D.IsShortPrime p then (D.m : ℝ) else 1) / p) * D.logX₁) := by
          gcongr
      _ ≤ 3 * (D.f * D.logB ^ 2 * D.a) * (((p : ℝ)⁻¹ + ite (D.IsShortPrime p) ((D.m : ℝ) / p) 0) * D.logX₁) := by
          gcongr
      _ = 3 * K * ((p : ℝ)⁻¹ + ite (D.IsShortPrime p) ((D.m : ℝ) / p) 0) := by
          rw [hK]; ring
  -- step 3: sums over the non-split primes
  have hsum1 : ∑ p ∈ D.nonsplitPrimes, ((p : ℕ) : ℝ)⁻¹ ≤ ∑ c ∈ Finset.Icc 1 C, ((c : ℕ) : ℝ)⁻¹ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro p hp
    obtain ⟨hpr, _, hpC⟩ := hns p hp
    exact Finset.mem_Icc.2 ⟨hpr.pos, hpC⟩
  have hshort : ∀ p ∈ D.nonsplitPrimes, D.IsShortPrime p →
      ∃ c ∈ Finset.Icc 1 C, (p + 1 = D.m * c ∨ p = D.m * c + 1) := by
    intro p hp hs
    obtain ⟨hpr, _, hpC⟩ := hns p hp
    have hp2 := hpr.two_le
    unfold Data.IsShortPrime at hs
    rcases hs with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · subst h0; simp at hc; omega
        · exact h0
      have hcm : c ≤ D.m * c := Nat.le_mul_of_pos_left c (by omega)
      exact ⟨c, Finset.mem_Icc.2 ⟨hc1, by omega⟩, Or.inr (by omega)⟩
    · have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · subst h0; simp at hc
        · exact h0
      have hcm : 2 * c ≤ D.m * c := Nat.mul_le_mul_right c (by omega)
      exact ⟨c, Finset.mem_Icc.2 ⟨hc1, by omega⟩, Or.inl hc⟩
  have hsum2 : ∑ p ∈ D.nonsplitPrimes, ite (D.IsShortPrime p) ((D.m : ℝ) / p) 0
      ≤ 3 * ∑ c ∈ Finset.Icc 1 C, ((c : ℕ) : ℝ)⁻¹ := by
    have hnnx : ∀ (p c : ℕ), 0 ≤ (ite (p + 1 = D.m * c) ((D.m : ℝ) / p) 0
        + ite (p = D.m * c + 1) ((D.m : ℝ) / p) 0) := fun p c =>
      add_nonneg (ite_nonneg (by positivity) (le_refl _)) (ite_nonneg (by positivity) (le_refl _))
    have hpt : ∀ p ∈ D.nonsplitPrimes, ite (D.IsShortPrime p) ((D.m : ℝ) / p) 0 ≤
        ∑ c ∈ Finset.Icc 1 C, (ite (p + 1 = D.m * c) ((D.m : ℝ) / p) 0
          + ite (p = D.m * c + 1) ((D.m : ℝ) / p) 0) := by
      intro p hp
      by_cases hs : D.IsShortPrime p
      · simp only [hs, ↓reduceIte]
        obtain ⟨c, hc, hcc⟩ := hshort p hp hs
        refine le_trans ?_ (Finset.single_le_sum (fun c' _ => hnnx p c') hc)
        have h1 : 0 ≤ ite (p + 1 = D.m * c) ((D.m : ℝ) / p) 0 := ite_nonneg (by positivity) (le_refl _)
        have h2 : 0 ≤ ite (p = D.m * c + 1) ((D.m : ℝ) / p) 0 := ite_nonneg (by positivity) (le_refl _)
        rcases hcc with h | h
        · have e1 : ite (p + 1 = D.m * c) ((D.m : ℝ) / p) 0 = (D.m : ℝ) / p :=
            if_pos h
          linarith
        · have e1 : ite (p = D.m * c + 1) ((D.m : ℝ) / p) 0 = (D.m : ℝ) / p :=
            if_pos h
          linarith
      · simp only [hs, ↓reduceIte]
        exact Finset.sum_nonneg (fun c _ => hnnx p c)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_comm]
    have hc : ∀ c ∈ Finset.Icc 1 C, ∑ p ∈ D.nonsplitPrimes, (ite (p + 1 = D.m * c) ((D.m : ℝ) / p) 0
        + ite (p = D.m * c + 1) ((D.m : ℝ) / p) 0) ≤ 3 * ((c : ℕ) : ℝ)⁻¹ := by
      intro c hcI
      have hc1 : 1 ≤ c := (Finset.mem_Icc.1 hcI).1
      have hc0 : (0 : ℝ) < c := Nat.cast_pos.2 hc1
      have hci : 0 < ((c : ℕ) : ℝ)⁻¹ := inv_pos.2 hc0
      rw [Finset.sum_add_distrib]
      have hA : ∑ p ∈ D.nonsplitPrimes, ite (p + 1 = D.m * c) ((D.m : ℝ) / p) 0 ≤ 2 * ((c : ℕ) : ℝ)⁻¹ := by
        calc ∑ p ∈ D.nonsplitPrimes, ite (p + 1 = D.m * c) ((D.m : ℝ) / p) 0
            ≤ ∑ p ∈ D.nonsplitPrimes, ite (p = D.m * c - 1) (2 * ((c : ℕ) : ℝ)⁻¹) 0 := by
              refine Finset.sum_le_sum (fun p hp => ?_)
              by_cases h : p + 1 = D.m * c
              · have hpe : p = D.m * c - 1 := by omega
                rw [if_pos h, if_pos hpe]
                subst hpe
                have hp1 : 2 ≤ D.m * c - 1 := by
                  have := (hns _ hp).1.two_le; exact this
                have hpR : ((D.m * c - 1 : ℕ) : ℝ) + 1 = (D.m : ℝ) * c := by
                  have : D.m * c - 1 + 1 = D.m * c := by omega
                  exact_mod_cast this
                have hp0 : (0 : ℝ) < ((D.m * c - 1 : ℕ) : ℝ) := by
                  have : (0 : ℕ) < D.m * c - 1 := by omega
                  exact_mod_cast this
                have hp1R : (1 : ℝ) ≤ ((D.m * c - 1 : ℕ) : ℝ) := by
                  have : (1 : ℕ) ≤ D.m * c - 1 := by omega
                  exact_mod_cast this
                rw [div_le_iff₀ hp0]
                have hmc : (D.m : ℝ) = (((D.m * c - 1 : ℕ) : ℝ) + 1) * ((c : ℕ) : ℝ)⁻¹ := by
                  rw [hpR]; field_simp
                rw [hmc]
                nlinarith [mul_le_mul_of_nonneg_right (show ((D.m * c - 1 : ℕ) : ℝ) + 1 ≤ 2 * ((D.m * c - 1 : ℕ) : ℝ) by linarith) hci.le]
              · simp only [h, ↓reduceIte]
                exact ite_nonneg (by positivity) (le_refl _)
          _ = ite (D.m * c - 1 ∈ D.nonsplitPrimes) (2 * ((c : ℕ) : ℝ)⁻¹) 0 := Finset.sum_ite_eq' _ _ _
          _ ≤ 2 * ((c : ℕ) : ℝ)⁻¹ := by
              split_ifs
              · exact le_refl _
              · positivity
      have hB : ∑ p ∈ D.nonsplitPrimes, ite (p = D.m * c + 1) ((D.m : ℝ) / p) 0 ≤ ((c : ℕ) : ℝ)⁻¹ := by
        calc ∑ p ∈ D.nonsplitPrimes, ite (p = D.m * c + 1) ((D.m : ℝ) / p) 0
            ≤ ∑ p ∈ D.nonsplitPrimes, ite (p = D.m * c + 1) (((c : ℕ) : ℝ)⁻¹) 0 := by
              refine Finset.sum_le_sum (fun p hp => ?_)
              by_cases h : p = D.m * c + 1
              · simp only [h, ↓reduceIte]
                have hp0 : (0 : ℝ) < ((D.m * c + 1 : ℕ) : ℝ) := by positivity
                rw [div_le_iff₀ hp0]
                have hpR : ((D.m * c + 1 : ℕ) : ℝ) = (D.m : ℝ) * c + 1 := by push_cast; ring
                rw [hpR]
                have hmc : (D.m : ℝ) = ((D.m : ℝ) * c) * ((c : ℕ) : ℝ)⁻¹ := by field_simp
                nlinarith [hci, mul_pos hci (show (0:ℝ) < (D.m:ℝ) * c by positivity)]
              · simp only [h, ↓reduceIte]
                exact le_refl _
          _ = ite (D.m * c + 1 ∈ D.nonsplitPrimes) (((c : ℕ) : ℝ)⁻¹) 0 := Finset.sum_ite_eq' _ _ _
          _ ≤ ((c : ℕ) : ℝ)⁻¹ := by
              split_ifs
              · exact le_refl _
              · exact hci.le
      linarith
    calc ∑ c ∈ Finset.Icc 1 C, ∑ p ∈ D.nonsplitPrimes, (ite (p + 1 = D.m * c) ((D.m : ℝ) / p) 0
        + ite (p = D.m * c + 1) ((D.m : ℝ) / p) 0)
        ≤ ∑ c ∈ Finset.Icc 1 C, 3 * ((c : ℕ) : ℝ)⁻¹ := Finset.sum_le_sum hc
      _ = 3 * ∑ c ∈ Finset.Icc 1 C, ((c : ℕ) : ℝ)⁻¹ := by rw [Finset.mul_sum]
  -- step 4: conclusion
  have hsum3 : ∑ p ∈ D.nonsplitPrimes, 3 * D.loss p * Real.log p ≤ 12 * K * (1 + D.logX₁) := by
    calc ∑ p ∈ D.nonsplitPrimes, 3 * D.loss p * Real.log p
        ≤ ∑ p ∈ D.nonsplitPrimes, 3 * K * ((p : ℝ)⁻¹ + ite (D.IsShortPrime p) ((D.m : ℝ) / p) 0) :=
          Finset.sum_le_sum hterm
      _ = 3 * K * (∑ p ∈ D.nonsplitPrimes, ((p : ℕ) : ℝ)⁻¹
            + ∑ p ∈ D.nonsplitPrimes, ite (D.IsShortPrime p) ((D.m : ℝ) / p) 0) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 3 * K * (∑ c ∈ Finset.Icc 1 C, ((c : ℕ) : ℝ)⁻¹ + 3 * ∑ c ∈ Finset.Icc 1 C, ((c : ℕ) : ℝ)⁻¹) := by
          gcongr
      _ = 12 * K * ∑ c ∈ Finset.Icc 1 C, ((c : ℕ) : ℝ)⁻¹ := by ring
      _ ≤ 12 * K * (1 + D.logX₁) := by gcongr
  have hbud : 12 * K * (1 + D.logX₁) + 4 * (D.m : ℝ) * D.f * D.b * Real.log D.N ≤ D.budget := by
    linarith
  linarith

end SizeSection

/-! ### Intégralité par la projection bonne : jauge, somme, scalaire, norme entière -/

theorem own_norm_le_one_of_isIntegral {l : ℕ} [Fact l.Prime] {R : Type*} [CommRing R] (ι : R →+* ℂ_[l]) {x : R}
    (h : IsIntegral ℤ x) : ‖ι x‖ ≤ 1 := by
  have h1 : IsIntegral ℤ (ι x) := by
    have h0 := RingHom.IsIntegralElem.map (g := ι) h
    rwa [RingHom.ext_int (ι.comp (algebraMap ℤ R)) (algebraMap ℤ ℂ_[l])] at h0
  have h2 : IsIntegral (NormedField.valuation (K := ℂ_[l])).integer (ι x) := h1.tower_top
  have h3 := ((Valuation.integer.integers (NormedField.valuation (K := ℂ_[l]))).mem_of_integral h2)
  have h4 : NormedField.valuation (K := ℂ_[l]) (ι x) ≤ 1 := h3
  have h5 : ‖ι x‖₊ ≤ 1 := h4
  exact_mod_cast h5
section
variable {E n : Type} [Field E] [CMType E] [Fintype n]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  {p : ℕ} [Fact p.Prime] (g : Gf E n)
variable [ι : PadicPlace p] {ξ : WeylIndexFam (fun _ => n) κ → ℂ} (c : ℂ) {α : Type*} {s : Finset α} {C : ℝ}
  {f : α → WeylIndexFam (fun _ => n) κ → ℂ}

theorem own_weylGauge_smul : weylGauge κ e g (c • ξ) = ‖ιₚ c‖ * weylGauge κ e g ξ := by
  unfold weylGauge
  have h1 : ιₚ ∘ (c • ξ) = ιₚ c • (ιₚ ∘ ξ) := funext fun i => map_mul _ _ _
  rw [h1, Matrix.mulVec_smul, norm_smul]

theorem own_weylGauge_sum_le : 0 ≤ C → (∀ a ∈ s, weylGauge κ e g (f a) ≤ C) →
    weylGauge κ e g (∑ a ∈ s, f a) ≤ C := by
  intro hC hf
  unfold weylGauge at hf ⊢
  have h1 : ιₚ ∘ (∑ a ∈ s, f a) = ∑ a ∈ s, (ιₚ ∘ f a) := by
    funext i; simp [Finset.sum_apply]
  rw [h1, Matrix.mulVec_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC hf
end

theorem own_goodProjTranslate_mem_integralForms {P} {D : Data P} {l} [Fact l.Prime] (j : PadicPlace l) {ϑ} {a : ℂ} {z}
    (h : a • D.iotaAtLevel ϑ z ∈ LevelPlaces.LevelForm.integralForms j) (s) :
    a • D.iotaAtLevel ϑ (D.goodProjTranslate s z).1 ∈ LevelPlaces.LevelForm.integralForms j := by
  intro g
  erw [weylGauge_smul, Data.iota_goodProjTranslate_apply, ← weylGauge_smul, Finset.smul_sum]
  refine own_weylGauge_sum_le g zero_le_one (fun t _ => ?_)
  rw [smul_comm, own_weylGauge_smul]
  have hc := D.isCentralProj_e₀.isChar.isIntegral t
  have hc' : ‖ιₚ ((Nat.card D.G : ℂ) * D.e₀.coeff t)‖ ≤ 1 := own_norm_le_one_of_isIntegral ιₚ hc
  have hk : (Data.groupLift ϑ (t * s) : Gf D.E (D.Y D.m)) ∈ integralAbove _ l :=
    Kf_le_localLevel (Data.groupLift ϑ (t * s)).2
  rw [← weylGauge_mul _ hk]
  have hw := h (g * (Data.groupLift ϑ (t * s) : _))
  have hw0 : 0 ≤ weylGauge D.columnsY (D.lastEntry D.m) (g * (Data.groupLift ϑ (t * s) : Gf D.E (D.Y D.m)))
      (a • ((Data.ι ϑ) z).1 (g * (Data.groupLift ϑ (t * s) : Gf D.E (D.Y D.m)))) := norm_nonneg _
  exact (mul_le_mul hc' hw (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))

/-! ### Théorème A -/

section MainSection
variable {P : Parameters} (D : Data P)

lemma own_norm_natCast_self (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have h1 : ‖(l : ℂ_[l])‖ = ‖(l : ℚ_[l])‖ := by
    have h' := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
    simpa using h'
  rw [h1]; exact Padic.norm_p
variable {P : Parameters} (D : Data P)

theorem own_short_forms : ∃ q > (0 : ℚ), ∃ B, B = (q : ℂ) • D.projectedPoincare ∧ (∃ S ⊆
  D.integralRamified, span ℂ S = ⊤ ∧ ∀ φ ∈ S, ∀ s σ, (D.Θ 1 (B s φ)).normSqAt σ ≤ exp (D.mainHeight
  - D.m * D.remainder + D.logB * D.budget)) ∧ ∀ (t : Finset D.G) n (y : Fin n → _), (∀ i, y i ∈
  Set.image2 (B ·) t D.integralRamified) → D.IndexLe y (#t * finrank ℂ D.Column * D.budget) := by
  have hTprime : ∀ l ∈ D.nonsplitPrimes ∪ {D.N}, l.Prime := by
    intro l hl
    rcases Finset.mem_union.1 hl with h | h
    · exact (Finset.mem_filter.1 h).2.1
    · rw [Finset.mem_singleton.1 h]; exact own_N_prime D
  have hgz : ∀ l ∉ D.nonsplitPrimes ∪ {D.N},
      ⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋ = 0 := by
    intro l hl
    have h1 : l ∉ D.nonsplitPrimes := fun h => hl (Finset.mem_union_left _ h)
    have h2 : l ≠ D.N := fun h => hl (Finset.mem_union_right _ (Finset.mem_singleton.2 h))
    have : D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0 = 0 := by
      rw [Data.allowedLoss, ite_eq_right_iff.2 (fun h => absurd h h1), ite_eq_right_iff.2 (fun h => absurd h h2), ite_eq_right_iff.2 (fun h => absurd h h1)]; ring
    rw [this]; exact Int.floor_zero
  obtain ⟨q, q0, e, v⟩ := own_exists_rat_log_eq_and_padic_norm_eq (D.nonsplitPrimes ∪ {D.N})
    (fun l => ⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋) hTprime hgz
  choose Ψ G S using D.seesaw.choose_spec
  have hq0 : (0 : ℝ) < q := by exact_mod_cast q0
  have hlog0 : ∀ l : ℕ, 0 ≤ Real.log (l : ℝ) := fun l => Real.log_natCast_nonneg l
  -- the exponent of q is paid by the allowed losses
  have hsumq : 2 * Real.log q + 2 * ∑ p ∈ D.nonsplitPrimes, D.gain p * Real.log p ≤ 2 * D.budget := by
    have h1 : ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
        ((⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋ : ℤ) : ℝ) * Real.log l
        ≤ ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
        (D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0) * Real.log l :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (Int.floor_le _) (hlog0 l)
    have h2 : ∑ l ∈ D.nonsplitPrimes ∪ {D.N},
        (D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0) * Real.log l
        = ∑ l ∈ D.nonsplitPrimes ∪ {D.N}, D.allowedLoss l * Real.log l
          - ∑ p ∈ D.nonsplitPrimes, D.gain p * Real.log p := by
      have h3 : ∑ l ∈ D.nonsplitPrimes ∪ {D.N}, ite (l ∈ D.nonsplitPrimes) (D.gain l) 0 * Real.log l
          = ∑ p ∈ D.nonsplitPrimes, D.gain p * Real.log p := by
        have h4 : ∀ l, ite (l ∈ D.nonsplitPrimes) (D.gain l) 0 * Real.log l
            = ite (l ∈ D.nonsplitPrimes) (D.gain l * Real.log l) 0 := by
          intro l; split_ifs <;> simp
        simp only [h4]
        rw [← Finset.sum_filter]
        congr 1
        ext l; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨Or.inl h, h⟩
      simp only [sub_mul, Finset.sum_sub_distrib, h3]
    have h5 := own_sum_allowedLoss_mul_log_le D (D.nonsplitPrimes ∪ {D.N})
    rw [e]
    linarith
  have hscale : D.x ^ 99 + 5 * D.budget ≤ D.logB * D.budget := by
    exact own_le_of_hasLogBound D
  have hh0 := own_heightPerRow_le D
  refine ⟨q, q0, _, rfl, ⟨{φ | IsShort (Real.exp D.budget) φ.1.1}, ?_, D.span_short_ramifiedColumns, ?_⟩, ?_⟩
  · intro φ k l _ _
    exact ⟨φ.1.2, k.1 l⟩
  · intro φ k s σ
    have hφ' : ((q : ℂ) • D.projectedPoincare) s φ = D.projectedPoincare s ((q : ℂ) • φ) :=
      (map_smul (D.projectedPoincare s) (q : ℂ) φ).symm
    -- shortness of the scaled column
    have hshort : ∀ g, weylNormSq (σ ∘ (((q : ℂ) • φ).1.1).1 g)
        ≤ Real.exp (2 * Real.log q + D.budget) := by
      intro g
      have h1 : weylNormSq (σ ∘ φ.1.1.1 g) ≤ Real.exp D.budget := k.2 σ g
      have h2 : weylNormSq (σ ∘ (((q : ℂ) • φ).1.1).1 g)
          = (q : ℝ) ^ 2 * weylNormSq (σ ∘ φ.1.1.1 g) := by
        have : (((q : ℂ) • φ).1.1).1 g = (q : ℂ) • φ.1.1.1 g := rfl
        rw [this, own_weylNormSq_comp_smul]
        simp
      rw [h2, two_mul, Real.exp_add, Real.exp_add, Real.exp_log hq0, ← sq]
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have hBm := fun g => D.weylNormSq_Bmu_le (G 1) (σ := σ) (φ := (q : ℂ) • φ)
      (B := 2 * Real.log q + D.budget) hshort g
    have hι : ∀ g, weylNormSq (σ ∘ (D.ι .one (D.poincare (D.scaledInclusion ((q : ℂ) • φ)))).1 g)
        ≤ Real.exp (2 * Real.log q + D.budget + D.heightPerRow
          + 2 * ∑ p ∈ D.nonsplitPrimes, D.gain p * Real.log p + D.budget) := by
      intro g
      have := S 1 ((q : ℂ) • φ)
      rw [show D.scaledInclusion ((q : ℂ) • φ) = (D.seesaw.choose.1 • D.ramifiedColumns.subtype) ((q : ℂ) • φ) from rfl]
      rw [this]
      exact hBm g
    have key := D.normSqAt_goodProjTranslate_le (σ := σ) (s := s) hι
    rw [hφ']
    refine key.trans (Real.exp_le_exp.2 ?_)
    linarith
  · intro t n y hy
    refine ⟨fun l => #t * finrank ℂ D.Column * (D.allowedLoss l * Real.log l), ?_, ?_⟩
    · intro U
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (own_sum_allowedLoss_mul_log_le D U) (by positivity)
    · intro l _ ι ϑ c
      obtain ⟨l', hl', S0, hIdx, hdiv⟩ := D.exists_indexDvd_Bmu_divisible (p := l)
        (β := ⌈ite (l ∈ D.nonsplitPrimes) (D.gain l) 0 - D.allowedLoss l⌉) (Int.ceil_lt_add_one _)
      have hint : ∀ (s : D.G) (φ : D.ramifiedColumns), (φ : D.Column) ∈ S0 →
          D.Θ ϑ (((q : ℂ) • D.projectedPoincare s) φ) ∈ integralForms ι := by
        intro s φ hS
        have hb := hdiv ϑ (Ψ ϑ) (G ϑ) c _ hS φ.2
        have hA : (q : ℂ) • D.iotaAtLevel ϑ (D.poincare (D.scaledInclusion φ)) ∈ integralForms ι := by
          intro g
          erw [weylGauge_smul, congr($(S ϑ φ).1 g)]
          have hbg := hb.2 g
          erw [weylGauge_smul] at hbg
          have hfl : ⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋
              = -⌈ite (l ∈ D.nonsplitPrimes) (D.gain l) 0 - D.allowedLoss l⌉ := by
            rw [← Int.floor_neg, neg_sub]
          have h1 : ‖ιₚ (((q : ℚ)) : ℂ)‖ = ‖(l : ℂ_[l])‖ ^ (-⌈ite (l ∈ D.nonsplitPrimes) (D.gain l) 0
              - D.allowedLoss l⌉) := by
            rw [map_ratCast, v l, hfl]
          have h2 : ‖ιₚ ((l : ℂ) ^ (-⌈ite (l ∈ D.nonsplitPrimes) (D.gain l) 0 - D.allowedLoss l⌉))‖
              = ‖(l : ℂ_[l])‖ ^ (-⌈ite (l ∈ D.nonsplitPrimes) (D.gain l) 0
              - D.allowedLoss l⌉) := by
            rw [map_zpow₀, map_natCast, norm_zpow]
          rw [h1]
          rw [h2, mul_one] at hbg
          exact hbg
        have hB := own_goodProjTranslate_mem_integralForms ι hA s
        have heq : D.Θ ϑ (((q : ℂ) • D.projectedPoincare s) φ) = (q : ℂ) •
            D.iotaAtLevel ϑ (D.goodProjTranslate s (D.poincare (D.scaledInclusion φ))).1 := by
          rw [LinearMap.smul_apply, map_smul (D.Θ ϑ)]
          rfl
        rw [heq]
        exact hB
      have hs : ∀ s : D.G, IndexDvd (D.integralColumns.comap
          (D.ramifiedColumns.subtype.restrictScalars embValRing))
          (((integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing)).comap
            (((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing)) ((l : embValRing) ^ l') :=
        fun s => hIdx.comap (D.ramifiedColumns.subtype.restrictScalars embValRing) le_rfl
          (fun φ _ h => hint s φ h)
      have hsup := own_IndexDvd_sup (N' := (integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing))
        (f := fun s => ((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing) hs t
      have hyspan : ∀ k, y k ∈ span embValRing
          (Set.image2 (fun s => ⇑(((q : ℂ) • D.projectedPoincare s).restrictScalars embValRing)) (t : Set D.G)
            ↑(D.integralColumns.comap (D.ramifiedColumns.subtype.restrictScalars embValRing)) ∪
           ↑((integralForms ι).comap ((D.Θ ϑ).restrictScalars embValRing))) := by
        intro k
        refine subset_span (Or.inl ?_)
        obtain ⟨s, hs', φ, hφ, hyk⟩ := hy k
        exact ⟨s, hs', φ, hφ l, hyk⟩
      obtain ⟨u, hdet, hu⟩ := hsup n y hyspan
      refine ⟨u, ?_, hu⟩
      have hd := (Valuation.valuationSubring.integers _).le_of_dvd hdet
      have hlp : l.Prime := Fact.out
      have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hlp.pos
      have hnl : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := own_norm_natCast_self l
      have hd' : ((l : ℝ)⁻¹) ^ (l' * #t) ≤ ‖ιₚ (u.det : ℂ)‖ := by
        have h1 : ‖ιₚ ((((l : embValRing) ^ l') ^ #t : embValRing) : ℂ)‖₊ ≤ ‖ιₚ (u.det : ℂ)‖₊ := hd
        have h2 : ‖ιₚ ((((l : embValRing) ^ l') ^ #t : embValRing) : ℂ)‖ = ((l : ℝ)⁻¹) ^ (l' * #t) := by
          have : ((((l : embValRing) ^ l') ^ #t : embValRing) : ℂ) = ((l : ℂ) ^ l') ^ #t := by
            push_cast; rfl
          rw [this, map_pow, map_pow, map_natCast, norm_pow, norm_pow, hnl, ← pow_mul]
        rw [← h2]
        exact_mod_cast h1
      have hpow : ((l : ℝ)⁻¹) ^ (l' * #t) = Real.exp (-((l' * #t : ℕ) * Real.log l)) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hl0, inv_pow]
      refine le_trans ?_ hd'
      rw [hpow]
      refine Real.exp_le_exp.2 ?_
      have hlog : 0 ≤ Real.log (l : ℝ) := hlog0 l
      have h3 : (l' : ℝ) * (#t : ℝ) * Real.log l ≤ (#t : ℝ) * (finrank ℂ D.Column : ℝ) * (D.allowedLoss l * Real.log l) := by
        have : (l' : ℝ) * (#t : ℝ) * Real.log l = (#t : ℝ) * ((l' : ℝ) * Real.log l) := by ring
        rw [this]
        have h4 : (l' : ℝ) * Real.log l ≤ (finrank ℂ D.Column : ℝ) * (D.allowedLoss l * Real.log l) := by
          have := mul_le_mul_of_nonneg_right hl' hlog
          nlinarith [this]
        exact (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (#t)))
      push_cast
      show -(((l' : ℝ) * (#t : ℝ)) * Real.log l) ≥ -((#t : ℝ) * (finrank ℂ D.Column : ℝ) * (D.allowedLoss l * Real.log l)) 
      linarith

end MainSection

end RHClosure

/-! ### Contrôles -/

assert_avoids RHClosure.own_IndexDvd_sup : IndexDvd.sup IndexDvd.map IndexDvd.trans IndexDvd.of_le
assert_avoids RHClosure.own_N_prime : Data.N_prime
assert_avoids RHClosure.own_log_N_mem_window : Data.log_N_mem_window
assert_avoids RHClosure.own_sum_allowedLoss_mul_log_le : Data.sum_allowedLoss_mul_log_le Data.N_prime Data.log_N_mem_window
assert_avoids RHClosure.own_goodProjTranslate_mem_integralForms : Data.goodProjTranslate_mem_integralForms
assert_avoids RHClosure.own_short_forms : Data.short_forms Data.sum_allowedLoss_mul_log_le IndexDvd.sup
  Data.goodProjTranslate_mem_integralForms exists_rat_log_eq_and_padic_norm_eq

#print axioms RHClosure.own_IndexDvd_sup
#print axioms RHClosure.own_N_prime
#print axioms RHClosure.own_log_N_mem_window
#print axioms RHClosure.own_sum_allowedLoss_mul_log_le
#print axioms RHClosure.own_goodProjTranslate_mem_integralForms
#print axioms RHClosure.own_short_forms

audit_external RHClosure.own_IndexDvd_sup
audit_external RHClosure.own_N_prime
audit_external RHClosure.own_log_N_mem_window
audit_external RHClosure.own_sum_allowedLoss_mul_log_le
audit_external RHClosure.own_goodProjTranslate_mem_integralForms
audit_external RHClosure.own_short_forms

section StatementChecks
set_option linter.unusedVariables false
open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm Data
example {P : Parameters} : (type_of% @RHClosure.own_short_forms) = (type_of% @Data.short_forms) := rfl
example {P : Parameters} : (type_of% @RHClosure.own_sum_allowedLoss_mul_log_le) = (type_of% @Data.sum_allowedLoss_mul_log_le) := rfl
example {P : Parameters} : (type_of% @RHClosure.own_N_prime) = (type_of% @Data.N_prime) := rfl
example {P : Parameters} : (type_of% @RHClosure.own_log_N_mem_window) = (type_of% @Data.log_N_mem_window) := rfl
universe u1 u2 u3 u4
example : (type_of% @RHClosure.own_IndexDvd_sup.{u1, u2, u3, u4}) = (type_of% @IndexDvd.sup.{u1, u2, u3, u4}) := rfl
example {P : Parameters} :
  (type_of% @RHClosure.own_goodProjTranslate_mem_integralForms) = (type_of% @Data.goodProjTranslate_mem_integralForms) := rfl
end StatementChecks
