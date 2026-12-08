import Bridge.StepBQ4
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-!
# E517 (BR4) : entrées externes de `bad_share_le` et de `Fits.exists_translate_finrank_comap_le`

Voir le commentaire final : tableau des nœuds obtenus et des lemmes externes restants.
-/

attribute [-instance] complexPlace instSecondCountableTopologyComplex_lib instContinuousAddComplex_lib
  instValuativeArcComplex
attribute [-instance] IsAICLocal.toIsDomain instIsAICLocal instIsAICOfIsAlgClosed
attribute [-instance] instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_lib

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace RHClosure

section TotientBound
open Finset Nat

/-- produit de (1 - 1/m) sur un ensemble fini d'entiers distincts ≥ 2 -/
theorem br4_prod_one_sub_inv_ge (S : Finset ℕ) (hS : ∀ m ∈ S, 2 ≤ m) :
    (1 : ℚ) / ((S.card : ℚ) + 1) ≤ ∏ m ∈ S, (1 - ((m : ℚ))⁻¹) := by
  induction S using Finset.induction_on_max with
  | empty => simp only [Finset.card_empty, Finset.prod_empty, Nat.cast_zero, zero_add, div_one, le_refl]
  | insert m S hlt ih =>
    have hm : m ∉ S := fun h => lt_irrefl _ (hlt m h)
    have hS' : ∀ x ∈ S, 2 ≤ x := fun x hx => hS x (mem_insert_of_mem hx)
    have hm2 : 2 ≤ m := hS m (mem_insert_self _ _)
    have hcard : S.card + 2 ≤ m := by
      have hsub : S ⊆ Finset.Ico 2 m := fun x hx =>
        Finset.mem_Ico.2 ⟨hS' x hx, hlt x hx⟩
      have := Finset.card_le_card hsub
      simp only [Nat.card_Ico] at this
      omega
    have ih' := ih hS'
    rw [Finset.prod_insert hm, Finset.card_insert_of_notMem hm]
    have hmq : (S.card : ℚ) + 2 ≤ m := by exact_mod_cast hcard
    have hmpos : (0 : ℚ) < m := by linarith [(Nat.cast_nonneg S.card : (0:ℚ) ≤ S.card)]
    have h1 : (1 : ℚ) / ((S.card : ℚ) + 1 + 1) ≤ (1 - ((m:ℚ))⁻¹) * (1 / ((S.card : ℚ) + 1)) := by
      have hc : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
      rw [div_le_iff₀ (by linarith)]
      have : (1 - ((m:ℚ))⁻¹) * (1 / ((S.card : ℚ) + 1)) * ((S.card : ℚ) + 1 + 1)
          = (m - 1) * ((S.card : ℚ) + 2) / (m * ((S.card : ℚ) + 1)) := by
        field_simp
        ring
      rw [this, le_div_iff₀ (by positivity)]
      nlinarith
    push_cast
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_left ih' ?_
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ m))

theorem own_le_totient_mul_log {n : ℕ} (h : 0 < n) :
    (n : ℝ) ≤ (Nat.totient n : ℝ) * (2 * Real.log n + 1) := by
  -- k = nombre de facteurs premiers distincts
  set k := n.primeFactors.card with hk
  have hprod_dvd : ∏ p ∈ n.primeFactors, p ∣ n := Nat.prod_primeFactors_dvd n
  have h2k : 2 ^ k ≤ n := by
    have : ∏ _p ∈ n.primeFactors, 2 ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    rw [Finset.prod_const] at this
    exact this.trans (Nat.le_of_dvd h hprod_dvd)
  have hlog : (k : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h2k)
  have hk2 : (k : ℝ) ≤ 2 * Real.log n := by
    have := Real.log_two_gt_d9
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith
  have hphi : (Nat.totient n : ℚ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors n
  have hlow := br4_prod_one_sub_inv_ge n.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hq : (n : ℚ) ≤ (Nat.totient n : ℚ) * ((k : ℚ) + 1) := by
    rw [hphi]
    have hn : (0 : ℚ) < n := by exact_mod_cast h
    have : (1 : ℚ) ≤ (∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹)) * ((k : ℚ) + 1) := by
      have := mul_le_mul_of_nonneg_right hlow (by positivity : (0:ℚ) ≤ (k : ℚ) + 1)
      rwa [one_div, inv_mul_cancel₀ (by positivity)] at this
    calc (n : ℚ) = n * 1 := (mul_one _).symm
      _ ≤ n * ((∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹)) * ((k : ℚ) + 1)) :=
          mul_le_mul_of_nonneg_left this hn.le
      _ = _ := by ring
  have hr : (n : ℝ) ≤ (Nat.totient n : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hq
  refine hr.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))


end TotientBound

section GroupAlgElem
theorem own_coeff_groupAlgElem {G : Type*} [Finite G] (f : G → ℂ) :
    (groupAlgElem f).coeff = Finsupp.equivFunOnFinite.symm f := rfl
end GroupAlgElem

section Star
open MonoidAlgebra
variable {G : Type*} [Group G] [Fintype G]

/-- involution de ℂ[G] : coefficient en `t` = conjugué du coefficient de `x` en `t⁻¹`. -/
noncomputable def br4_star (x : MonoidAlgebra ℂ G) : MonoidAlgebra ℂ G :=
  ⟨Finsupp.equivFunOnFinite.symm (fun t => starRingEnd ℂ (x.coeff t⁻¹))⟩

theorem br4_coeff_star (x : MonoidAlgebra ℂ G) (t : G) :
    (br4_star x).coeff t = starRingEnd ℂ (x.coeff t⁻¹) := rfl

theorem br4_coeff_mul (x y : MonoidAlgebra ℂ G) (t : G) :
    (x * y).coeff t = ∑ s, x.coeff s * y.coeff (s⁻¹ * t) := by
  rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun a => zero_mul _)]

theorem br4_star_mul (x y : MonoidAlgebra ℂ G) : br4_star (x * y) = br4_star y * br4_star x := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro t
  change (br4_star (x * y)).coeff t = (br4_star y * br4_star x).coeff t
  rw [br4_coeff_star, br4_coeff_mul, br4_coeff_mul, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ (fun s => ?_)
  simp only [Equiv.coe_mulLeft, br4_coeff_star, map_mul, inv_inv, mul_inv_rev, inv_mul_cancel_left]
  rw [mul_comm]


theorem br4_star_star (x : MonoidAlgebra ℂ G) : br4_star (br4_star x) = x := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro t
  change (br4_star (br4_star x)).coeff t = x.coeff t
  rw [br4_coeff_star, br4_coeff_star, inv_inv, Complex.conj_conj]

theorem br4_star_sub (x y : MonoidAlgebra ℂ G) : br4_star (x - y) = br4_star x - br4_star y := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro t
  change (br4_star (x - y)).coeff t = (br4_star x - br4_star y).coeff t
  rw [br4_coeff_star, coeff_sub]
  simp only [Finsupp.sub_apply, map_sub, br4_coeff_star, coeff_sub]

/-- positivité : `x* x = 0` entraîne `x = 0`. -/
theorem br4_eq_zero_of_star_mul_self (x : MonoidAlgebra ℂ G) (h : br4_star x * x = 0) : x = 0 := by
  have h1 : (br4_star x * x).coeff 1 = ∑ s, ((‖x.coeff s‖ ^ 2 : ℝ) : ℂ) := by
    rw [br4_coeff_mul]
    refine Fintype.sum_equiv (Equiv.inv G) _ _ (fun s => ?_)
    simp only [br4_coeff_star, Equiv.inv_apply, mul_one, Complex.ofReal_pow]
    rw [Complex.conj_mul']
  have h2 : ∑ s, ((‖x.coeff s‖ ^ 2 : ℝ) : ℂ) = 0 := by rw [← h1, h]; rfl
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h2
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => by positivity)).1 h2
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro s
  have := h3 s (Finset.mem_univ s)
  have h4 : ‖x.coeff s‖ = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 this
  exact norm_eq_zero.1 h4


theorem br4_coeff_mul_right (x y : MonoidAlgebra ℂ G) (t : G) :
    (x * y).coeff t = ∑ s, x.coeff (t * s⁻¹) * y.coeff s := by
  rw [coeff_mul_apply_right, Finsupp.sum_fintype _ _ (fun a => mul_zero _)]

theorem br4_commute_of_isClassFunction {e : MonoidAlgebra ℂ G} (h : IsClassFunction e.coeff)
    (x : MonoidAlgebra ℂ G) : Commute x e := by
  show x * e = e * x
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro t
  change (x * e).coeff t = (e * x).coeff t
  rw [br4_coeff_mul, br4_coeff_mul_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := h (t * s⁻¹) s⁻¹
  rw [show s⁻¹ * (t * s⁻¹) * s⁻¹⁻¹ = s⁻¹ * t by group] at this
  rw [this]; ring

/-- le conjugué d'un projecteur central idempotent. -/
theorem br4_cp_conj {e : MonoidAlgebra ℂ G} (he : IsCentralProj e) (t : G) :
    e.coeff t⁻¹ = starRingEnd ℂ (e.coeff t) := by
  set s := br4_star e with hs
  have hee : e * e = e := he.1.eq
  have hc : s * e = e * s := br4_commute_of_isClassFunction he.2 s
  have hss : s * s = s := by
    have := congrArg br4_star hee
    rwa [br4_star_mul] at this
  have hp1 : s * (e * s) = e * s := by rw [← mul_assoc, hc, mul_assoc, hss]
  have hp2 : e * s * e = e * s := by rw [mul_assoc, hc, ← mul_assoc, hee]
  have hp3 : e * s * (e * s) = e * s := by rw [← mul_assoc, hp2, mul_assoc, hss]
  have hstar_p : br4_star (e * s) = e * s := by
    rw [br4_star_mul, br4_star_star]
  have hX : br4_star (e - e * s) * (e - e * s) = 0 := by
    rw [br4_star_sub, hstar_p]
    have : (s - e * s) * (e - e * s) = s * e - s * (e * s) - e * s * e + e * s * (e * s) := by
      noncomm_ring
    rw [this, hc, hp1, hp2, hp3]
    abel
  have h0 := br4_eq_zero_of_star_mul_self _ hX
  have h1 : e = e * s := sub_eq_zero.1 h0
  have h2 : s = e * s := by
    have := congrArg br4_star h1
    rw [hstar_p] at this
    exact this
  have h3 : e = s := h1.trans h2.symm
  have h4 : e.coeff t = starRingEnd ℂ (e.coeff t⁻¹) := by
    conv_lhs => rw [h3]
    rfl
  rw [h4, Complex.conj_conj]

end Star

section SelfAdjoint
variable {G V} [Group G] [Fintype G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {e : MonoidAlgebra ℂ G}

theorem own_IsCentralProj_self_adjoint (ρ : Representation ℂ G V) (he : IsCentralProj e) (σ : ℂ ≃+* ℂ)
    (B : V →ₛₗ[(.comp ↑σ⁻¹ ((starRingEnd ℂ).comp σ) : ℂ →+* ℂ)] V →ₗ[ℂ] ℂ) (hρ : ∀ s x y, B (ρ s x)
    (ρ s y) = B x y) x y : B (ρ.asAlgebraHom e x) y = B x (ρ.asAlgebraHom e y) := by
  -- l'image de `e` par `σ` est encore un projecteur central
  have he' : IsCentralProj (MonoidAlgebra.mapRingHom G (σ : ℂ →+* ℂ) e) := by
    refine ⟨?_, ?_⟩
    · have := he.1.eq
      show _ * _ = _
      rw [← map_mul, this]
    · intro g z
      simp only [MonoidAlgebra.coeff_mapRingHom]
      rw [he.2 g z]
  -- coefficient : `σ (e t⁻¹) = conj (σ (e t))`, donc `τ (e t⁻¹) = e t`
  have hcoef : ∀ t : G, ((.comp ↑σ⁻¹ ((starRingEnd ℂ).comp σ) : ℂ →+* ℂ)) (e.coeff t⁻¹) = e.coeff t := by
    intro t
    have := br4_cp_conj he' t
    simp only [MonoidAlgebra.coeff_mapRingHom, RingHom.coe_coe] at this
    show (σ.symm : ℂ → ℂ) (starRingEnd ℂ (σ (e.coeff t⁻¹))) = e.coeff t
    rw [this, Complex.conj_conj]
    exact σ.symm_apply_apply _
  have hleft : B (ρ.asAlgebraHom e x) y = ∑ s, (.comp ↑σ⁻¹ ((starRingEnd ℂ).comp σ) : ℂ →+* ℂ) (e.coeff s)
      * B x (ρ s⁻¹ y) := by
    rw [bq4_asAlgebraHom_eq_sum]
    simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    have hmul : ρ s (ρ s⁻¹ y) = y := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    conv_lhs => rw [← hmul]
    exact hρ s x _
  have hright : B x (ρ.asAlgebraHom e y) = ∑ t, e.coeff t * B x (ρ t y) := by
    rw [bq4_asAlgebraHom_eq_sum]
    simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, smul_eq_mul]
  rw [hleft, hright]
  refine (Fintype.sum_equiv (Equiv.inv G) _ _ (fun s => ?_))
  simp only [Equiv.inv_apply]
  rw [← hcoef s⁻¹, inv_inv]


/-- contraction : la convolution par un projecteur central idempotent est une contraction de ℓ². -/
theorem own_IsCentralProj_sum_norm_conv_le (he : IsCentralProj e) {H} [Group H] [Fintype H] (φ : G →* H)
    (f : H → V) : ∑ s, ‖∑ t, e.coeff t • f ((φ t)⁻¹ * s)‖ ^ 2 ≤ ∑ s, ‖f s‖ ^ 2 := by
  classical
  -- l'espace ℓ²(H, V) et l'action de G par translation à gauche via φ
  let W := PiLp 2 (fun _ : H => V)
  let L : G → W ≃ₗᵢ[ℂ] W := fun t => LinearIsometryEquiv.piLpCongrLeft 2 ℂ V (Equiv.mulLeft (φ t))
  have hL : ∀ t (w : W) (s : H), L t w s = w ((φ t)⁻¹ * s) := fun t w s => rfl
  let ρ : Representation ℂ G W :=
    { toFun := fun t => (L t).toLinearEquiv.toLinearMap
      map_one' := by
        ext w s
        change w.ofLp ((φ 1)⁻¹ * s) = w.ofLp s
        rw [map_one, inv_one, one_mul]
      map_mul' := fun a b => by
        ext w s
        simp only [Module.End.mul_apply]
        change w ((φ (a * b))⁻¹ * s) = w ((φ b)⁻¹ * ((φ a)⁻¹ * s))
        rw [map_mul, mul_inv_rev, mul_assoc] }
  have hρ : ∀ t (w : W) (s : H), ρ t w s = w ((φ t)⁻¹ * s) := fun t w s => rfl
  have hρi : ∀ t x y, inner ℂ (ρ t x) (ρ t y) = inner ℂ x y := fun t x y => (L t).inner_map_map x y
  set w : W := WithLp.toLp 2 f with hw
  have happ : ∀ s, (ρ.asAlgebraHom e w) s = ∑ t, e.coeff t • f ((φ t)⁻¹ * s) := by
    intro s
    rw [bq4_asAlgebraHom_eq_sum]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, hρ t w s]
  -- projecteur auto-adjoint
  have hsa := own_IsCentralProj_self_adjoint ρ he 1 (innerₛₗ ℂ) hρi w (ρ.asAlgebraHom e w)
  have hidem : ρ.asAlgebraHom e (ρ.asAlgebraHom e w) = ρ.asAlgebraHom e w := by
    have := congrArg (fun a => ρ.asAlgebraHom a w) he.1.eq
    simpa only [map_mul, Module.End.mul_apply] using this
  rw [hidem] at hsa
  set u := ρ.asAlgebraHom e w with hu
  have hnorm : ‖u‖ ^ 2 = (inner ℂ w u).re := by
    rw [@norm_sq_eq_re_inner ℂ W _ _ _ u]
    exact congrArg Complex.re hsa
  have hle : ‖u‖ ≤ ‖w‖ := by
    by_contra hcon
    push Not at hcon
    have h1 : ‖u‖ ^ 2 ≤ ‖w‖ * ‖u‖ :=
      hnorm ▸ (Complex.re_le_norm _).trans (norm_inner_le_norm w u)
    nlinarith [norm_nonneg w, norm_nonneg u]
  have hsq : ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
  simp only [happ] at hsq
  exact hsq

end SelfAdjoint


section Split
open Filling
theorem own_amplitudeSum_split {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    (T : Set ↥(S.G E)) [StablyUnram E] [S.IsAdmissible] (U : Set ↥(S.G E)) [Side] :
    S.amplitudeSum T = S.amplitudeSum (T ∩ Uᶜ) + S.amplitudeSum (T ∩ U) := by
  classical
  funext c s c'
  -- on passe aux fonctions indicatrices sur tout le groupe
  set X : Set ↥(S.G E) := S.termsOver c s c' with hX
  set F : ↥(S.G E) → _ := fun γ => S.amplitude c c' γ with hF
  have hsum : Summable ((T ∩ X).indicator F) :=
    (summable_subtype_iff_indicator (f := F) (s := T ∩ X)).1 (summable_amplitude T c s c')
  have h1 : Summable (((T ∩ Uᶜ) ∩ X).indicator F) := by
    have := hsum.indicator ((T ∩ Uᶜ) ∩ X)
    convert this using 1
    ext γ
    simp only [Set.indicator_apply, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases hT : γ ∈ T <;> by_cases hU : γ ∈ U <;> by_cases hx : γ ∈ X <;> simp [hT, hU, hx]
  have h2 : Summable (((T ∩ U) ∩ X).indicator F) := by
    have := hsum.indicator ((T ∩ U) ∩ X)
    convert this using 1
    ext γ
    simp only [Set.indicator_apply, Set.mem_inter_iff]
    by_cases hT : γ ∈ T <;> by_cases hU : γ ∈ U <;> by_cases hx : γ ∈ X <;> simp [hT, hU, hx]
  have hdecomp : (T ∩ X).indicator F = ((T ∩ Uᶜ) ∩ X).indicator F + ((T ∩ U) ∩ X).indicator F := by
    ext γ
    simp only [Pi.add_apply, Set.indicator_apply, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases hT : γ ∈ T <;> by_cases hU : γ ∈ U <;> by_cases hx : γ ∈ X <;> simp [hT, hU, hx]
  unfold amplitudeSum
  simp only [Pi.add_apply]
  rw [tsum_subtype (T ∩ X) F, tsum_subtype ((T ∩ Uᶜ) ∩ X) F, tsum_subtype ((T ∩ U) ∩ X) F, hdecomp]
  exact h1.tsum_add h2


end Split

section Fill
open Module Classical Complex EuclideanSpace Finset Fint Fintype InnerProductSpace Matrix
  MeasureTheory IntegralPlace Real Matrix.Module Filling

variable {E} [Field E] [CMType E] {𝔰} {S : Filling E 𝔰} [ok :
  S.IsAdmissible] {V} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem br4_norm_sq_proj {G : Type*} [Group G] [Fintype G] {z : MonoidAlgebra ℂ G} (hz : IsCentralProj z)
    (ρ : Representation ℂ G V)
    (hρ : ∀ s x y, inner ℂ (ρ s x) (ρ s y) = inner ℂ x y) (w : V) :
    ‖ρ.asAlgebraHom z w‖ ^ 2 = (inner ℂ w (ρ.asAlgebraHom z w)).re := by
  have h1 := own_IsCentralProj_self_adjoint ρ hz 1 (innerₛₗ ℂ) hρ w (ρ.asAlgebraHom z w)
  have h2 : ρ.asAlgebraHom z (ρ.asAlgebraHom z w) = ρ.asAlgebraHom z w := by
    have := congrArg (fun a => ρ.asAlgebraHom a w) hz.1.eq
    simpa only [map_mul, Module.End.mul_apply] using this
  rw [h2] at h1
  rw [@norm_sq_eq_re_inner ℂ V _ _ _ (ρ.asAlgebraHom z w)]
  exact congrArg Complex.re h1

theorem own_Fits_exists_translate_finrank_comap_le_BR4 [WeilData E] {g c} [Module.Finite ℂ V] {ρ :
  Representation ℂ _ V} (hρ : ∀ s x y, ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) {Q :
  EuclideanSpace ℂ (_ × _) →ₗ[ℂ] V} (hQ : ∀ s x y, ⟪ρ s (Q (.single y 1)), Q (.single x 1)⟫_ℂ =
  ofReal c * S.amplitudeSum .univ x.1 s y.1 (x.2, y.2)) (hg : ∀ i, IsCentralProj (g i)) (hb : ∀ i,
  ((1 - g i).coeff 1).re ≤ (S.b ^ 8)⁻¹ / 2) (hc : 0 < c) (hD : finrank ℂ (ρ.asAlgebraHom
  (piTensorElem g)).range ≤ Nat.card S.GRes * S.besselDegree * mass E 𝔰.r) : IsSpread
  ((ρ.asAlgebraHom (piTensorElem g)).rangeRestrict ∘ₗ ρ · ∘ₗ Q) (19 / 2 * (S.b ^ 4)⁻¹) := by
  set R := ρ.asAlgebraHom (piTensorElem g) with hR
  intro F φ
  -- le scalaire de normalisation
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (c * S.unipCovolume)⁻¹ = t * t :=
    (isSquare_iff.2 (mul_pos hc S.unipCovolume_pos).le).inv
  let P : EuclideanSpace ℂ (S.Classes × S.BesselCoord) →ₗ[ℂ] V := (t : ℂ) • Q
  -- (1) valeurs des produits scalaires de P
  have hu : ∀ a b x y, inner ℂ (ρ b (P (EuclideanSpace.single y 1))) (ρ a (P (EuclideanSpace.single x 1))) =
      S.amplitudeSum .univ x.1 (a⁻¹ * b) y.1 (x.2, y.2) / S.unipCovolume := by
    intro a b x y
    have h1 : inner ℂ (ρ b (P (EuclideanSpace.single y 1))) (ρ a (P (EuclideanSpace.single x 1))) =
        inner ℂ (ρ (a⁻¹ * b) (P (EuclideanSpace.single y 1))) (P (EuclideanSpace.single x 1)) :=
      bq4_inner_rep ρ hρ a b _ _
    have h2 : inner ℂ (ρ (a⁻¹ * b) (P (EuclideanSpace.single y 1))) (P (EuclideanSpace.single x 1)) =
        ((t : ℂ) * t) * inner ℂ (ρ (a⁻¹ * b) (Q (EuclideanSpace.single y 1))) (Q (EuclideanSpace.single x 1)) := by
      simp only [P, LinearMap.smul_apply, map_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      ring
    have h3 : ((t : ℂ) * t) * (c : ℂ) = ((S.unipCovolume : ℝ) : ℂ)⁻¹ := by
      have := congrArg (fun r : ℝ => (r : ℂ)) ht
      simp only [Complex.ofReal_inv, Complex.ofReal_mul] at this
      have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have hu' : ((S.unipCovolume : ℝ) : ℂ) ≠ 0 := by exact_mod_cast S.unipCovolume_pos.ne'
      rw [← this]
      field_simp
    rw [h1, h2, hQ]
    calc ((t : ℂ) * t) * (c * (S.amplitudeSum Set.univ x.1 (a⁻¹ * b) y.1).ofLp (x.2, y.2))
        = (((t : ℂ) * t) * c) * (S.amplitudeSum Set.univ x.1 (a⁻¹ * b) y.1).ofLp (x.2, y.2) := by ring
      _ = _ := by rw [h3, inv_mul_eq_div]
  -- (2) borne de moyenne
  have hK : ∑ s : S.GRes, ∑ x : S.Classes × S.BesselCoord, ∑ y : S.Classes × S.BesselCoord,
      ‖inner ℂ (ρ s (P (EuclideanSpace.single y 1))) (P (EuclideanSpace.single x 1))‖ ^ 2 ≤
      (1 + 9 / S.b ^ 4) * S.mainEnergy := by
    let Θ : S.GRes → ℝ := fun s => ∑ x : S.Classes × S.BesselCoord, ∑ y : S.Classes × S.BesselCoord,
      ‖inner ℂ (ρ s (P (EuclideanSpace.single y 1))) (P (EuclideanSpace.single x 1))‖ ^ 2
    have hΘ : ∀ s, Θ s = ∑ c', ∑ c'', ‖S.amplitudeSum .univ c' s c''‖ ^ 2 / S.unipCovolume ^ 2 := by
      intro s
      have h1 : ∀ x y : S.Classes × S.BesselCoord,
          ‖inner ℂ (ρ s (P (EuclideanSpace.single y 1))) (P (EuclideanSpace.single x 1))‖ ^ 2 =
          ‖(S.amplitudeSum .univ x.1 s y.1).ofLp (x.2, y.2)‖ ^ 2 / S.unipCovolume ^ 2 := by
        intro x y
        have := hu 1 s x y
        rw [map_one, Module.End.one_apply, inv_one, one_mul] at this
        rw [this, norm_div, div_pow]
        congr 2
        rw [Complex.norm_real, Real.norm_of_nonneg S.unipCovolume_pos.le]
      simp only [Θ, h1]
      simp_rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type]
    have h0 : ∀ s, 0 ≤ Θ s := fun s => by
      rw [hΘ s]; positivity
    have hB : ∀ Ω : Set S.GRes, ∑ s with s ∈ Ω, Θ s ≤ energy (S.amplitudeSum .univ) Ω := by
      intro Ω
      refine le_of_eq ?_
      simp only [energy, hΘ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_comm]
    let bV : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V := stdOrthonormalBasis ℂ V
    have hK0 := sum_le_of_positive_type (S := S) (Θ := Θ) h0
      (fun a => dyadSum bV (fun x => ρ a (P (EuclideanSpace.single x 1))))
      (fun a b' => bq4_gram_dyad ρ hρ P bV a b') ∅ (fun _ => ⟨⊤, 1, one_ne_zero⟩) hB (fun _ _ w hw => absurd hw (Finset.notMem_empty w))
    simpa only [Finset.card_empty, pow_zero, mul_one] using hK0
  -- découpage des amplitudes
  have B := own_amplitudeSum_split (S := S) .univ (S.ratMiddle E).besselSᶜ
  have hsplit : ∀ c' s c'' (p : S.BesselCoord × S.BesselCoord),
      (S.amplitudeSum .univ c' s c'').ofLp p =
      (S.amplitudeSum (S.ratMiddle E).besselS c' s c'').ofLp p +
      (S.amplitudeSum (S.ratMiddle E).besselSᶜ c' s c'').ofLp p := by
    intro c' s c'' p
    have := congrFun (congrFun (congrFun B c') s) c''
    simp only [Set.univ_inter, compl_compl] at this
    rw [this]
    rfl
  -- (3) défaut d'isométrie de P
  have hε : ∑ x : S.Classes × S.BesselCoord, ‖(P.adjoint ∘ₗ P - 1) (EuclideanSpace.single x 1)‖ ≤
      (S.b ^ 4)⁻¹ * S.columnDim := by
    have hvec : ∀ x y : S.Classes × S.BesselCoord, ((P.adjoint ∘ₗ P - 1) (EuclideanSpace.single x 1)).ofLp y =
        (S.amplitudeSum (S.ratMiddle E).besselSᶜ x.1 1 y.1).ofLp (x.2, y.2) / S.unipCovolume := by
      intro x y
      have h1 : ((P.adjoint ∘ₗ P) (EuclideanSpace.single x 1)).ofLp y =
          S.amplitudeSum .univ x.1 1 y.1 (x.2, y.2) / S.unipCovolume := by
        have e1 : ((P.adjoint ∘ₗ P) (EuclideanSpace.single x 1)).ofLp y =
            inner ℂ (EuclideanSpace.single y (1 : ℂ)) ((P.adjoint ∘ₗ P) (EuclideanSpace.single x 1)) := by
          rw [EuclideanSpace.inner_single_left]; simp
        rw [e1, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
        have := hu 1 1 x y
        simp only [map_one, Module.End.one_apply, inv_one, mul_one] at this
        exact this
      have h2 : (S.amplitudeSum (S.ratMiddle E).besselS x.1 1 y.1).ofLp (x.2, y.2) =
          if x.1 = y.1 ∧ x.2 = y.2 then S.unipCovolume else 0 := by
        have := amplitudeSum_besselS_one (S := S) (c := x.1) (c' := y.1) x.2 y.2
        exact this
      rw [LinearMap.sub_apply, PiLp.sub_apply, h1, hsplit, h2]
      have hu0 : ((S.unipCovolume : ℝ) : ℂ) ≠ 0 := by exact_mod_cast S.unipCovolume_pos.ne'
      rw [Module.End.one_apply, PiLp.single_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [and_self, if_true]
        field_simp
        ring
      · have hn : ¬ (x.1 = y.1 ∧ x.2 = y.2) := fun h => hxy (Prod.ext h.1 h.2)
        have hn' : ¬ (y = x) := fun h => hxy h.symm
        simp only [hn, hn', if_false, Complex.ofReal_zero, zero_add, sub_zero]
    have h1 : IsCentralProj (1 - 0 : MonoidAlgebra ℂ ((w : S.chosenPlaces 0) → GL 𝔰.BesselIndex (ResField w.1))) :=
      bq4_isCentralProj_one_sub ⟨IsIdempotentElem.zero, fun g x => by simp⟩
    have hnorm := Filling.sum_norm_amplitudeSum_le (S := S) 0 h1
    have hcoef : ∀ t, (1 - 0 : MonoidAlgebra ℂ ((w : S.chosenPlaces 0) → GL 𝔰.BesselIndex (ResField w.1))).coeff t =
        if t = 1 then 1 else 0 := by
      intro t
      rw [sub_zero, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp only [eq_comm]
    refine le_trans (le_of_eq ?_) hnorm
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    ext y
    rw [hvec]
    simp only [hcoef, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, inv_one,
      Pi.mulSingle_one]
  -- (4) énergie du complément du projecteur
  have hE : ∑ x : S.Classes × S.BesselCoord, ‖P (EuclideanSpace.single x 1) -
      R (P (EuclideanSpace.single x 1))‖ ^ 2 ≤ 4 * ((S.b ^ 4)⁻¹ * S.columnDim) := by
    have hT : ∀ i : Fin 2, (∑ x : S.Classes × S.BesselCoord, inner ℂ (P (EuclideanSpace.single x 1))
        (ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i (1 - g i))) (P (EuclideanSpace.single x 1)))).re ≤
        2 * ((S.b ^ 4)⁻¹ * S.columnDim) := by
      intro i
      have o' : IsCentralProj (1 - g i) := bq4_isCentralProj_one_sub (hg i)
      have hre := S.re_trace_besselS_le o' (hb i)
      have hnorm := Filling.sum_norm_amplitudeSum_le (S := S) i o'
      -- (i) l'opérateur est une combinaison de translations dans le i-ème facteur
      have hop : ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i (1 - g i))) =
          ∑ t, (1 - g i).coeff t • ρ (Pi.mulSingle i t) := by
        exact bq4_asAlgebraHom_piTensorElem_mulSingle ρ i (1 - g i)
      -- (ii) valeur d'un terme diagonal
      have hdiag : ∀ (x : S.Classes × S.BesselCoord) (σ : S.GRes),
          inner ℂ (P (EuclideanSpace.single x 1)) (ρ σ (P (EuclideanSpace.single x 1))) =
          S.amplitudeSum .univ x.1 σ⁻¹ x.1 (x.2, x.2) / S.unipCovolume := by
        intro x σ
        have := hu σ 1 x x
        simp only [map_one, Module.End.one_apply, mul_one] at this
        exact this
      have htr : (∑ x : S.Classes × S.BesselCoord, inner ℂ (P (EuclideanSpace.single x 1))
          (ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i (1 - g i))) (P (EuclideanSpace.single x 1)))) =
          ∑ x : S.Classes × S.BesselCoord, ∑ t, (1 - g i).coeff t *
            (S.amplitudeSum .univ x.1 (Pi.mulSingle i t : S.GRes)⁻¹ x.1 (x.2, x.2) / S.unipCovolume) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hop, LinearMap.sum_apply, inner_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hs : ∀ (a : ℂ) (f : Module.End ℂ V) (v : V), (a • f) v = a • f v := fun _ _ _ => rfl
        rw [hs, inner_smul_right, hdiag]
      -- (iii) découpage de la somme d'amplitudes en partie de Bessel et complément
      have hsplit2 : ∀ x : S.Classes × S.BesselCoord, ∀ t : (w : S.chosenPlaces i) → GL 𝔰.BesselIndex (ResField w.1),
          (1 - g i).coeff t * (S.amplitudeSum .univ x.1 (Pi.mulSingle i t : S.GRes)⁻¹ x.1 (x.2, x.2) / S.unipCovolume) =
          (1 - g i).coeff t * ((S.amplitudeSum (S.ratMiddle E).besselS x.1 (Pi.mulSingle i t : S.GRes)⁻¹ x.1).ofLp
              (x.2, x.2) / S.unipCovolume) +
          (1 - g i).coeff t * ((S.amplitudeSum (S.ratMiddle E).besselSᶜ x.1 (Pi.mulSingle i t : S.GRes)⁻¹ x.1).ofLp
              (x.2, x.2) / S.unipCovolume) := by
        intro x t
        rw [hsplit, add_div, mul_add]
      have hTS : (∑ x : S.Classes × S.BesselCoord, ∑ t, (1 - g i).coeff t *
          ((S.amplitudeSum (S.ratMiddle E).besselS x.1 (Pi.mulSingle i t : S.GRes)⁻¹ x.1).ofLp (x.2, x.2) /
            S.unipCovolume)) =
          ∑ t, (1 - g i).coeff t * ∑ y : S.Classes × S.BesselCoord,
            (S.amplitudeSum (S.ratMiddle E).besselS y.1 (Pi.mulSingle i t : S.GRes)⁻¹ y.1).ofLp (y.2, y.2) /
              S.unipCovolume := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
      have hTC : ‖∑ x : S.Classes × S.BesselCoord, ∑ t, (1 - g i).coeff t *
          ((S.amplitudeSum (S.ratMiddle E).besselSᶜ x.1 (Pi.mulSingle i t : S.GRes)⁻¹ x.1).ofLp (x.2, x.2) /
            S.unipCovolume)‖ ≤ (S.b ^ 4)⁻¹ * S.columnDim := by
        refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun x _ => ?_) hnorm)
        exact PiLp.norm_apply_le (WithLp.toLp 2 fun b : S.Classes × S.BesselCoord => ∑ t, (1 - g i).coeff t *
          ((S.amplitudeSum (S.ratMiddle E).besselSᶜ x.1 (Pi.mulSingle i t : S.GRes)⁻¹ b.1).ofLp (x.2, b.2) /
            S.unipCovolume)) x
      rw [htr]
      simp only [hsplit2, Finset.sum_add_distrib, hTS]
      rw [Complex.add_re]
      have h1 := Complex.re_le_norm (∑ x : S.Classes × S.BesselCoord, ∑ t, (1 - g i).coeff t *
          ((S.amplitudeSum (S.ratMiddle E).besselSᶜ x.1 (Pi.mulSingle i t : S.GRes)⁻¹ x.1).ofLp (x.2, x.2) /
            S.unipCovolume))
      linarith
    -- assemblage : 1 - e = ∑ᵢ Mᵢ - Π
    have G0 : IsCentralProj (piTensorElem g) := bq4_isCentralProj_piTensorElem hg
    have o : ∀ i, IsCentralProj (1 - g i) := fun i => bq4_isCentralProj_one_sub (hg i)
    have Gp : IsCentralProj (piTensorElem (fun i => 1 - g i)) := bq4_isCentralProj_piTensorElem o
    have hid := bq4_alg_identity g
    have hdecomp : ρ.asAlgebraHom (1 - piTensorElem g) =
        ∑ i, ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i (1 - g i))) -
          ρ.asAlgebraHom (piTensorElem (fun i => 1 - g i)) := by
      have : (1 - piTensorElem g) = ∑ i, piTensorElem (Pi.mulSingle i (1 - g i)) -
          piTensorElem (fun i => 1 - g i) := by
        rw [hid]; abel
      rw [this, map_sub, map_sum]
    have hdiff : ∀ w : V, w - R w = ρ.asAlgebraHom (1 - piTensorElem g) w := by
      intro w
      rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply]
    have hpt : ∀ x : S.Classes × S.BesselCoord,
        ‖P (EuclideanSpace.single x 1) - R (P (EuclideanSpace.single x 1))‖ ^ 2 =
        ∑ i, (inner ℂ (P (EuclideanSpace.single x 1))
          (ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i (1 - g i))) (P (EuclideanSpace.single x 1)))).re -
        ‖ρ.asAlgebraHom (piTensorElem (fun i => 1 - g i)) (P (EuclideanSpace.single x 1))‖ ^ 2 := by
      intro x
      rw [hdiff, br4_norm_sq_proj (bq4_isCentralProj_one_sub G0) ρ hρ, br4_norm_sq_proj Gp ρ hρ, hdecomp,
        LinearMap.sub_apply, LinearMap.sum_apply, inner_sub_right, inner_sum, Complex.sub_re,
        Complex.re_sum]
    have hsumE : ∑ x : S.Classes × S.BesselCoord, ‖P (EuclideanSpace.single x 1) -
        R (P (EuclideanSpace.single x 1))‖ ^ 2 =
        ∑ i, (∑ x : S.Classes × S.BesselCoord, inner ℂ (P (EuclideanSpace.single x 1))
          (ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i (1 - g i))) (P (EuclideanSpace.single x 1)))).re -
        ∑ x : S.Classes × S.BesselCoord, ‖ρ.asAlgebraHom (piTensorElem (fun i => 1 - g i))
          (P (EuclideanSpace.single x 1))‖ ^ 2 := by
      simp only [hpt, Finset.sum_sub_distrib, Complex.re_sum]
      rw [Finset.sum_comm]
    rw [hsumE]
    have hz : 0 ≤ ∑ x : S.Classes × S.BesselCoord, ‖ρ.asAlgebraHom (piTensorElem (fun i => 1 - g i))
        (P (EuclideanSpace.single x 1))‖ ^ 2 := by positivity
    have hT2 := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) => hT i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hT2
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hT2
    linarith
  -- (5) commutation de R avec les translations
  have G0 : IsCentralProj (piTensorElem g) := bq4_isCentralProj_piTensorElem hg
  have hcomm : ∀ (s : S.GRes) (v : V), R (ρ s v) = ρ s (R v) := by
    intro s v
    have h1 := bq4_commute_single G0 s
    have h2 := congrArg (fun a => ρ.asAlgebraHom a v) h1.eq
    exact (by simpa only [map_mul, Module.End.mul_apply, Representation.asAlgebraHom_single, one_smul] using h2 :
      ρ s (R v) = R (ρ s v)).symm
  -- (6) sous-espaces et application du lemme de moyenne
  let A : Submodule ℂ V := F.map (LinearMap.range R).subtype
  let U : S.GRes → Submodule ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) := fun s =>
    F.comap (R.rangeRestrict ∘ₗ ρ s ∘ₗ Q)
  have hU : ∀ s, ∀ v ∈ U s, R (ρ s (P v)) ∈ A := by
    intro s v hv
    refine ⟨(t : ℂ) • (R.rangeRestrict (ρ s (Q v))), F.smul_mem _ hv, ?_⟩
    simp [P, map_smul]
  obtain ⟨s, hs⟩ := bq4_exists_translate_le ρ hρ P R hcomm A U hU hε hE hK
  refine ⟨s, ?_⟩
  have hb0 : (0 : ℝ) < S.b ^ 4 := by
    have := S.thousand_le_b
    positivity
  have hNpos : (0 : ℝ) < Fintype.card S.GRes := by exact_mod_cast Fintype.card_pos
  have hDeq : (finrank ℂ (EuclideanSpace ℂ (S.Classes × S.BesselCoord)) : ℝ) = S.columnDim := by
    rw [finrank_euclideanSpace, Fintype.card_prod]
    simp only [Filling.columnDim, Nat.cast_mul]
  have hAF : finrank ℂ A = finrank ℂ F := Submodule.finrank_map_subtype_eq (LinearMap.range R) F
  have hφ0 : 0 ≤ φ := by positivity
  have hdimA : (finrank ℂ A : ℝ) = φ * (finrank ℂ (LinearMap.range R) : ℝ) := by
    rw [hAF]
    by_cases hR0 : finrank ℂ (LinearMap.range R) = 0
    · have : finrank ℂ F = 0 := Nat.le_zero.mp (hR0 ▸ Submodule.finrank_le F)
      rw [this, hR0]; simp
    · have : (finrank ℂ (LinearMap.range R) : ℝ) ≠ 0 := by exact_mod_cast hR0
      simp only [φ]
      field_simp
  have hD' : (finrank ℂ (LinearMap.range R) : ℝ) ≤ Fintype.card S.GRes * (S.besselDegree * mass E 𝔰.r) := by
    have := hD
    rw [Nat.card_eq_fintype_card, mul_assoc] at this
    exact this
  have hnum := bq4_numeric (Fintype.card S.GRes) (S.columnDim) (1 + 9 / S.b ^ 4) φ
    (finrank ℂ (LinearMap.range R)) (finrank ℂ A) (S.besselDegree * mass E 𝔰.r) hNpos (by positivity)
    (by positivity) hφ0 (by positivity) hdimA hD'
  have hme : S.mainEnergy = (S.columnDim : ℝ) ^ 2 / (S.besselDegree * mass E 𝔰.r) := rfl
  rw [hme] at hs
  have e9 : 9 / S.b ^ 4 = 9 * (S.b ^ 4)⁻¹ := by rw [div_eq_mul_inv]
  rw [hDeq]
  calc (finrank ℂ (U s) : ℝ) ≤ _ := hs
    _ ≤ (S.b ^ 4)⁻¹ * S.columnDim + 4 * ((S.b ^ 4)⁻¹ * S.columnDim) +
        S.columnDim * (1 + 9 / S.b ^ 4 + φ) / 2 := by gcongr
    _ = ((1 + φ) / 2 + 19 / 2 * (S.b ^ 4)⁻¹) * S.columnDim := by rw [e9]; ring


end Fill

section BadShare
open Polynomial Finset
variable {k : Type*} [Field k] [Finite k]

section Final
open ComplexOrder

theorem br4_term_lower {ι : Type*} [Fintype ι] {k : ι → Type*} [∀ w, Field (k w)] [∀ w, Finite (k w)]
    {n : Type*} [Fintype n] {q r : ℕ} (hq : ∀ w, Nat.card (k w) = q) (hr : Fintype.card n = r) (hrq : r ≤ q)
    (c : ∀ w, (k w)[X]) (hc : ∀ w, IsLabel r (c w)) :
    ∏ _w : ι, ((1 - (r : ℝ) / q) / (q : ℝ) ^ r) ≤ ((tupleIdem n c).coeff 1).re := by
  classical
  have key : (((∏ _w : ι, ((1 - (r : ℝ) / q) / (q : ℝ) ^ r) : ℝ)) : ℂ) ≤ (tupleIdem n c).coeff 1 := by
    have e : (tupleIdem n c).coeff 1 = ∏ w, (labelIdem n (c w)).coeff 1 := rfl
    rw [e, Complex.ofReal_prod]
    refine Finset.prod_le_prod₀ (fun w _ => ?_) (fun w _ => ?_)
    · have hq0 : (0:ℝ) < q := by
        have h1 : 1 < Nat.card (k w) := Finite.one_lt_card
        rw [hq w] at h1
        exact_mod_cast (by omega : 0 < q)
      have : (0:ℝ) ≤ (1 - (r : ℝ) / q) / (q : ℝ) ^ r := by
        apply div_nonneg _ (by positivity)
        rw [sub_nonneg, div_le_one hq0]; exact_mod_cast hrq
      exact_mod_cast this
    · have hl := (labelChar_degree_bounds (AlgebraicClosure (k w)) (hr ▸ hc w : IsLabel (Fintype.card n) (c w))
        (T := faithfulChar (k w))).2
      rw [hq w, hr] at hl
      refine hl.trans_eq ?_
      unfold labelIdem
      rw [if_pos (hr ▸ hc w), own_coeff_groupAlgElem]
      rfl
  have := (Complex.le_def.1 key).1
  rwa [Complex.ofReal_re] at this

theorem own_bad_share_le_BR4 {n : Type*} {ι : Type*} [Fintype n] [Fintype ι] {k : ι → Type*}
    [∀ w, Field (k w)] [∀ w, Finite (k w)] {q M r f : ℕ} [NeZero M] (ε L : ℝ)
    (hq : ∀ w, Nat.card (k w) = q) (hr : Fintype.card n = r) (hf : Fintype.card ι = f)
    (hn : 1 < r) (h2 : r < q) (hε : ε ≤ 1) (hs : (1 + M + 2 * r) / q ≤ ε)
    (hL : 2 * r * (2 * (r * Real.log q) + 1) * L ≤ f) :
    ((1 - ∑ c ∈ goodTuples M r, tupleIdem (k := k) n c).coeff 1).re ≤ f * ε + Real.exp (-L) := by
  classical
  have h1 : 1 < q := hn.trans h2
  have hqR : (1:ℝ) < q := by exact_mod_cast h1
  have hrR : (1:ℝ) < r := by exact_mod_cast hn
  have hrqR : (r:ℝ) < q := by exact_mod_cast h2
  set m : ℝ := (1 - (r:ℝ) / q) / (q:ℝ) ^ r with hm
  have hm0 : 0 ≤ m := by
    apply div_nonneg _ (by positivity)
    rw [sub_nonneg, div_le_one (by linarith)]; exact hrqR.le
  set D : ℝ := 2 * r * (2 * (r * Real.log q) + 1) with hD
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hqR.le
  have hD1 : 1 ≤ D := by
    have : 1 ≤ (2 * (r * Real.log q) + 1) := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ r) hlogq]
    rw [hD]; nlinarith
  have hLf : L ≤ f := by
    have hf0 : (0:ℝ) ≤ f := Nat.cast_nonneg _
    by_contra hlt
    push Not at hlt
    nlinarith
  -- allowed labels, primitive labels, non-primitive labels
  set A : ∀ w : ι, Finset (k w)[X] := fun w => monicsOfDegree (k w) r with hA
  set U : ∀ w : ι, Finset (k w)[X] := fun w => A w \ bq4Bad (k w) M r with hU
  set Qn : ∀ w : ι, Finset (k w)[X] := fun w => (A w).filter fun c => ¬ IsPrimitiveLabel r c with hQn
  have hAcard : ∀ w, ((A w).card : ℝ) = (q:ℝ) ^ r := by
    intro w
    have := bq4_card_monics (k := k w) r
    rw [hq w] at this
    simp only [hA]; exact_mod_cast this
  have hpow : (q:ℝ) ^ r = q * (q:ℝ) ^ (r - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hQp : (0:ℝ) < (q:ℝ) ^ (r - 1) := by positivity
  have hUb : ∀ w, 1 - ε ≤ ((U w).card : ℝ) * m := by
    intro w
    have hb := bq4_bad_card (k := k w) M r (by omega)
    rw [hq w] at hb
    have hsd : (A w).card - (bq4Bad (k w) M r).card ≤ (U w).card := Finset.le_card_sdiff _ _
    have hcU : (q:ℝ) ^ r - (1 + M + r) * (q:ℝ) ^ (r - 1) ≤ ((U w).card : ℝ) := by
      have h3 : (A w).card ≤ (U w).card + (bq4Bad (k w) M r).card := by omega
      have h4 : ((A w).card : ℝ) ≤ ((U w).card : ℝ) + ((bq4Bad (k w) M r).card : ℝ) := by exact_mod_cast h3
      have h5 : ((bq4Bad (k w) M r).card : ℝ) ≤ (1 + M + r) * (q:ℝ) ^ (r - 1) := by exact_mod_cast hb
      rw [hAcard w] at h4
      linarith
    have e1 : ((q:ℝ) ^ r - (1 + M + r) * (q:ℝ) ^ (r - 1)) * m = (1 - (1 + M + r) / q) * (1 - r / q) := by
      rw [hm, hpow]; field_simp
    have hab : (1 + M + 2 * r : ℝ) / q = (1 + M + r) / q + r / q := by rw [← add_div]; ring_nf
    have h5 : 0 ≤ ((1 + M + r : ℝ) / q) * (r / q) := by positivity
    calc 1 - ε ≤ (1 - (1 + M + r) / q) * (1 - r / q) := by nlinarith
      _ = _ := e1.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hcU hm0
  have hQb : ∀ w, ((Qn w).card : ℝ) * m ≤ 1 - L / f := by
    intro w
    have hfpos : (0:ℝ) < f := by
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨w⟩
      rw [hf] at this; exact_mod_cast this
    set Pn : ℕ := ((A w).filter fun c => IsPrimitiveLabel r c).card with hPn
    have hsplit : Pn + (Qn w).card = (A w).card := Finset.card_filter_add_card_filter_not _
    have hQr : ((Qn w).card : ℝ) = (q:ℝ) ^ r - Pn := by
      have : ((Pn : ℝ)) + ((Qn w).card : ℝ) = ((A w).card : ℝ) := by exact_mod_cast hsplit
      rw [hAcard w] at this; linarith
    have hqr1 : (2:ℝ) ≤ (q:ℝ) ^ r := by
      calc (2:ℝ) ≤ q := by exact_mod_cast h1
        _ = (q:ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q:ℝ) ^ r := pow_le_pow_right₀ hqR.le (by omega)
    have htot : Nat.totient (q ^ r - 1) ≤ r * Pn := by
      have := bq4_card_primitive (k := k w) hn
      rw [hq w] at this
      exact this
    have hN : ((q ^ r - 1 : ℕ) : ℝ) = (q:ℝ) ^ r - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; push_cast; ring
    have hNpos : 0 < q ^ r - 1 := by
      have : 2 ≤ q ^ r := by exact_mod_cast hqr1
      omega
    have hlt := own_le_totient_mul_log hNpos
    have hlog : Real.log ((q ^ r - 1 : ℕ) : ℝ) ≤ r * Real.log q := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by rw [hN]; linarith) ?_
      rw [hN]; push_cast; linarith
    have hDP : (q:ℝ) ^ r ≤ D * Pn := by
      have h6 : ((Nat.totient (q ^ r - 1) : ℕ) : ℝ) ≤ r * Pn := by exact_mod_cast htot
      have h7 : (2 * Real.log ((q ^ r - 1 : ℕ) : ℝ) + 1) ≤ 2 * (r * Real.log q) + 1 := by linarith
      have h8 : 0 ≤ 2 * Real.log ((q ^ r - 1 : ℕ) : ℝ) + 1 := by
        have : 0 ≤ Real.log ((q ^ r - 1 : ℕ) : ℝ) := Real.log_nonneg (by rw [hN]; linarith)
        linarith
      have h9 : ((q ^ r - 1 : ℕ) : ℝ) ≤ (r * Pn) * (2 * (r * Real.log q) + 1) :=
        hlt.trans (mul_le_mul h6 h7 h8 (by positivity))
      rw [hN] at h9
      rw [hD]; nlinarith
    have hLD : L / f ≤ 1 / D := by
      rw [div_le_div_iff₀ hfpos (by linarith)]; linarith
    have hDP' : 1 / D ≤ Pn / (q:ℝ) ^ r := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hPle : (Pn : ℝ) ≤ (q:ℝ) ^ r := by
      have : (Pn : ℝ) ≤ ((A w).card : ℝ) := by exact_mod_cast (by omega : Pn ≤ (A w).card)
      rwa [hAcard w] at this
    have hmle : m ≤ 1 / (q:ℝ) ^ r := by
      rw [hm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (0:ℝ) ≤ r / q := by positivity
      linarith
    rw [hQr]
    calc ((q:ℝ) ^ r - Pn) * m ≤ ((q:ℝ) ^ r - Pn) * (1 / (q:ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hmle (by linarith)
      _ = 1 - Pn / (q:ℝ) ^ r := by field_simp
      _ ≤ 1 - L / f := by linarith
  -- l'assemblage
  set G : Finset (∀ w, (k w)[X]) := goodTuples M r with hG
  have hmem : ∀ c ∈ G, ∀ w, IsLabel r (c w) := by
    intro c hc w
    have hc' := hc
    simp only [hG, goodTuples, Finset.mem_filter] at hc'
    exact (hc'.2.1 w).1
  have hcoef : ((1 - ∑ c ∈ G, tupleIdem (k := k) n c).coeff 1).re = 1 - ∑ c ∈ G, ((tupleIdem n c).coeff 1).re := by
    have e : (1 - ∑ c ∈ G, tupleIdem (k := k) n c).coeff 1 = 1 - ∑ c ∈ G, (tupleIdem n c).coeff 1 := by
      rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply,
        bq4_coeff_one_gen, if_pos rfl]
    rw [e, Complex.sub_re, Complex.one_re, Complex.re_sum]
  have hlow : ∀ c ∈ G, m ^ f ≤ ((tupleIdem n c).coeff 1).re := by
    intro c hc
    have := br4_term_lower hq hr h2.le c (hmem c hc)
    rwa [Finset.prod_const, Finset.card_univ, hf] at this
  have hsum : (G.card : ℝ) * m ^ f ≤ ∑ c ∈ G, ((tupleIdem n c).coeff 1).re := by
    have := Finset.card_nsmul_le_sum G (fun c => ((tupleIdem n c).coeff 1).re) (m ^ f) hlow
    rwa [nsmul_eq_mul] at this
  have hsub : Fintype.piFinset U ⊆ G ∪ Fintype.piFinset Qn := by
    intro c hc
    rw [Fintype.mem_piFinset] at hc
    by_cases hex : ∃ w, IsPrimitiveLabel r (c w)
    · refine mem_union_left _ ?_
      simp only [hG, goodTuples, Finset.mem_filter]
      refine ⟨Fintype.mem_piFinset.2 fun w => (mem_sdiff.1 (hc w)).1, fun w => ?_, hex⟩
      obtain ⟨hcw, hnb⟩ := mem_sdiff.1 (hc w)
      exact bq4_label_of_not_bad (by omega) hcw hnb
    · refine mem_union_right _ (Fintype.mem_piFinset.2 fun w => ?_)
      exact mem_filter.2 ⟨(mem_sdiff.1 (hc w)).1, fun hp => hex ⟨w, hp⟩⟩
  have hcard : ∏ w, ((U w).card : ℝ) ≤ (G.card : ℝ) + ∏ w, ((Qn w).card : ℝ) := by
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rw [Fintype.card_piFinset, Fintype.card_piFinset] at h
    exact_mod_cast h
  have hpU : (1 - ε) ^ f ≤ ∏ w, (((U w).card : ℝ) * m) := by
    have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset ι)) (f := fun _ => 1 - ε)
      (g := fun w => ((U w).card : ℝ) * m) (fun _ _ => by linarith) (fun w _ => hUb w)
    rwa [Finset.prod_const, Finset.card_univ, hf] at this
  have hpQ : ∏ w, (((Qn w).card : ℝ) * m) ≤ (1 - L / f) ^ f := by
    have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset ι)) (f := fun w => ((Qn w).card : ℝ) * m)
      (g := fun _ => 1 - L / f) (fun w _ => by positivity) (fun w _ => hQb w)
    rwa [Finset.prod_const, Finset.card_univ, hf] at this
  have hpU' : ∏ w, (((U w).card : ℝ) * m) = (∏ w, ((U w).card : ℝ)) * m ^ f := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hf]
  have hpQ' : ∏ w, (((Qn w).card : ℝ) * m) = (∏ w, ((Qn w).card : ℝ)) * m ^ f := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hf]
  have hbern : 1 - f * ε ≤ (1 - ε) ^ f := by
    have := one_add_mul_sub_le_pow (a := 1 - ε) (by linarith) f
    linarith
  have hexp : (1 - L / f) ^ f ≤ Real.exp (-L) := Real.one_sub_div_pow_le_exp_neg hLf
  have hmf : 0 ≤ m ^ f := pow_nonneg hm0 f
  have hfin : (∏ w, ((U w).card : ℝ)) * m ^ f ≤ (G.card : ℝ) * m ^ f + (∏ w, ((Qn w).card : ℝ)) * m ^ f := by
    have := mul_le_mul_of_nonneg_right hcard hmf
    linarith
  rw [hcoef]
  linarith
end Final
end BadShare
section DetSum
open Module InnerProductSpace Finset EuclideanSpace Complex Matrix WithLp Fintype AddChar Submodule
  OrthonormalBasis LinearMap
variable {G H k n m} [Group G] [Fintype G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Field k]
  [Fintype n] [Fintype m]

/-- somme d'un caractère additif primitif sur un espace de fonctions : orthogonalité de Fourier. -/
theorem br4_sum_char_dot {R a : Type*} [CommRing R] [Fintype R] [Fintype a] [DecidableEq a] [DecidableEq R]
    (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (z : a → R) :
    ∑ x : a → R, ψ (z ⬝ᵥ x) = if z = 0 then (Fintype.card (a → R) : ℂ) else 0 := by
  have h1 : ∀ x : a → R, ψ (z ⬝ᵥ x) = ∏ i, ψ (x i * z i) := by
    intro x
    have key : ∀ (t : Finset a) (f : a → R), ψ (∑ i ∈ t, f i) = ∏ i ∈ t, ψ (f i) := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp
      | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]
    rw [dotProduct, key]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i (t : R) => ψ (t * z i))]
  have h2 : ∀ i, ∑ t : R, ψ (t * z i) = if z i = 0 then (Fintype.card R : ℂ) else 0 := by
    intro i
    rw [AddChar.sum_mulShift (z i) hψ]
    split_ifs <;> simp
  simp_rw [h2]
  by_cases hz : z = 0
  · subst hz
    simp [Fintype.card_fun]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    rw [if_neg hz]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- le vecteur de ℓ²(k^n ; H) associé à une famille `c a : k^n → ℂ` de coefficients et à `u`. -/
noncomputable def br4Vec (c : G → (n → k) → ℂ) (u : G → H) : PiLp 2 (fun _ : (n → k) => H) :=
  ∑ a, WithLp.toLp 2 (fun ζ => c a ζ • u a)

theorem br4_inner_term [Fintype k] (c d : (n → k) → ℂ) (x y : H) :
    inner ℂ (WithLp.toLp 2 (fun ζ : n → k => c ζ • x) : PiLp 2 (fun _ : (n → k) => H))
      (WithLp.toLp 2 (fun ζ => d ζ • y)) = (∑ ζ, starRingEnd ℂ (c ζ) * d ζ) * inner ℂ x y := by
  rw [PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  simp only [inner_smul_left, inner_smul_right]
  ring


theorem br4_inner_vec [Fintype k] (c d : G → (n → k) → ℂ) (u : G → H) (f : G → ℂ)
    (hf : ∀ a b, (∑ ζ, starRingEnd ℂ (c a ζ) * d b ζ) * inner ℂ (u a) (u b) = f (a⁻¹ * b)) :
    inner ℂ (br4Vec c u) (br4Vec d u) = (Fintype.card G : ℂ) * ∑ s, f s := by
  unfold br4Vec
  exact own_inner_sum_sum_eq_card_mul (u := fun a => (WithLp.toLp 2 (fun ζ => c a ζ • u a) :
      PiLp 2 (fun _ : (n → k) => H)))
    (v := fun a => (WithLp.toLp 2 (fun ζ => d a ζ • u a) : PiLp 2 (fun _ : (n → k) => H))) f
    (fun a b => by rw [br4_inner_term]; exact hf a b)

/-- norme d'un vecteur de ℓ² : la somme sur les stabilisateurs. -/
theorem br4_norm_fixer [Fintype k] (π : G →* GL n k) (σ : MulAut (GL n k)) (Θ : G → ℝ)
    (u : G → H) (hu : ∀ a b, inner ℂ (u a) (u b) = (Θ (a⁻¹ * b) : ℂ))
    (c₀ : (n → k) → (n → k) → ℂ)
    (hc₀ : ∀ x y, ∑ ζ, starRingEnd ℂ (c₀ x ζ) * c₀ y ζ = if x = y then 1 else 0) (x : n → k) :
    ‖br4Vec (fun a => c₀ (σ (π a) • x)) u‖ ^ 2 =
      Fintype.card G * ∑ s with x = σ (π s) • x, Θ s := by
  classical
  have h1 := br4_inner_vec (fun a => c₀ (σ (π a) • x)) (fun a => c₀ (σ (π a) • x)) u
    (fun s => if x = σ (π s) • x then (Θ s : ℂ) else 0) (fun a b => by
      have this : σ (π a) • x = σ (π b) • x ↔ x = σ (π (a⁻¹ * b)) • x := by
        rw [map_mul, map_mul, map_inv, map_inv, mul_smul, eq_inv_smul_iff]
      by_cases h : x = σ (π (a⁻¹ * b)) • x
      · rw [hc₀, if_pos (this.2 h), hu, if_pos h]; ring
      · rw [hc₀, if_neg (fun hh => h (this.1 hh)), if_neg h]; ring)
  have h2 : ‖br4Vec (fun a => c₀ (σ (π a) • x)) u‖ ^ 2 = (inner ℂ (br4Vec (fun a => c₀ (σ (π a) • x)) u)
      (br4Vec (fun a => c₀ (σ (π a) • x)) u)).re := by
    rw [@norm_sq_eq_re_inner ℂ]; rfl
  have h3 : (∑ s, if x = σ (π s) • x then (Θ s : ℂ) else 0) =
      ((∑ s with x = σ (π s) • x, Θ s : ℝ) : ℂ) := by
    rw [Finset.sum_filter]; push_cast
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  rw [h2, h1, h3, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]


/-- base canonique de ℓ²(k^n) -/
noncomputable def br4Std [DecidableEq (n → k)] (x : n → k) : (n → k) → ℂ := fun ζ => if ζ = x then 1 else 0

/-- vecteur de Fourier normalisé -/
noncomputable def br4Four [Fintype k] (ψ : AddChar k ℂ) (r : ℝ) (x : n → k) : (n → k) → ℂ :=
  fun ζ => ψ (-(x ⬝ᵥ ζ)) / (r : ℂ)

theorem br4_std_orthonormal [Fintype k] [DecidableEq (n → k)] (x y : n → k) :
    ∑ ζ, starRingEnd ℂ (br4Std x ζ) * br4Std y ζ = if x = y then 1 else 0 := by
  unfold br4Std
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun ζ _ => ?_
    by_cases h1 : ζ = x
    · have : ζ ≠ y := fun h2 => h (h1.symm.trans h2)
      simp [this]
    · simp [h1]

theorem br4_four_orthonormal [Fintype k] [DecidableEq (n → k)] (ψ : AddChar k ℂ) (hψ : ψ.IsPrimitive)
    (r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = Fintype.card (n → k)) (x y : n → k) :
    ∑ ζ, starRingEnd ℂ (br4Four ψ r x ζ) * br4Four ψ r y ζ = if x = y then 1 else 0 := by
  unfold br4Four
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e1 : ∀ ζ, starRingEnd ℂ (ψ (-(x ⬝ᵥ ζ)) / (r : ℂ)) * (ψ (-(y ⬝ᵥ ζ)) / (r : ℂ)) =
      ψ ((x - y) ⬝ᵥ ζ) / (r : ℂ) ^ 2 := by
    intro ζ
    rw [map_div₀, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, neg_neg, div_mul_div_comm,
      ← AddChar.map_add_eq_mul, sub_dotProduct, ← sq]
    congr 2
    ring
  simp_rw [e1]
  rw [← Finset.sum_div, br4_sum_char_dot ψ hψ]
  by_cases h : x = y
  · subst h
    simp only [sub_self, if_true]
    rw [← Complex.ofReal_pow, hr2]
    have : ((Fintype.card (n → k) : ℝ) : ℂ) ≠ 0 := by
      rw [← hr2]; exact_mod_cast (pow_pos hr 2).ne'
    push_cast
    exact div_self (by exact_mod_cast Fintype.card_ne_zero)
  · have : x - y ≠ 0 := sub_ne_zero.2 h
    simp [this, h]


theorem br4_dot_invTranspose (g h : GL n k) (x x' : n → k) :
    ((invTransposeGL g) • x) ⬝ᵥ (h • x') = x ⬝ᵥ ((g⁻¹ * h) • x') := by
  classical
  have e1 : ∀ (a : GL n k) (v : n → k), a • v = a.1 *ᵥ v := fun a v => rfl
  have e2 : (invTransposeGL g).1 = (g⁻¹.1)ᵀ := rfl
  rw [e1, e1, e1, e2, Units.val_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
    Matrix.dotProduct_mulVec x]

theorem br4_cross [Fintype k] [DecidableEq (n → k)] (π : G →* GL n k) (Θ : G → ℝ) (u : G → H)
    (hu : ∀ a b, inner ℂ (u a) (u b) = (Θ (a⁻¹ * b) : ℂ)) (ψ : AddChar k ℂ) (r : ℝ) (x x' : n → k) :
    inner ℂ (br4Vec (fun a => br4Four ψ r (invTransposeGL (π a) • x)) u)
      (br4Vec (fun a => br4Std (π a • x')) u) =
      (Fintype.card G : ℂ) * ∑ s, ψ (x ⬝ᵥ (π s • x')) / (r : ℂ) * (Θ s : ℂ) := by
  refine br4_inner_vec _ _ u _ (fun a b => ?_)
  have h1 : ∑ ζ, starRingEnd ℂ (br4Four ψ r (invTransposeGL (π a) • x) ζ) * br4Std (π b • x') ζ =
      ψ (x ⬝ᵥ (π (a⁻¹ * b) • x')) / (r : ℂ) := by
    unfold br4Std br4Four
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [map_div₀, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, neg_neg, br4_dot_invTranspose, map_mul, map_inv]
  rw [h1, hu]


theorem br4_dot_M (A A' : Matrix n m k) (P : Matrix n n k) (y v : m → k) :
    (A *ᵥ y) ⬝ᵥ (P *ᵥ (A' *ᵥ v)) = y ⬝ᵥ ((Aᵀ * P * A') *ᵥ v) := by
  classical
  have h1 : (Aᵀ * P * A') *ᵥ v = Aᵀ *ᵥ (P *ᵥ (A' *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [h1, Matrix.dotProduct_mulVec y, Matrix.vecMul_transpose]

/-- le noyau à gauche d'une matrice carrée singulière a au moins `q` éléments. -/
theorem br4_card_left_kernel [Fintype k] [DecidableEq (m → k)] [DecidableEq m] (M : Matrix m m k)
    (hM : M.det = 0) : Fintype.card k ≤ #{y : m → k | y ᵥ* M = 0} := by
  obtain ⟨y₀, hy₀, hy₀M⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hM
  rw [← Finset.card_univ (α := k)]
  refine Finset.card_le_card_of_injOn (fun c : k => c • y₀) (fun c _ => ?_) (fun c _ d _ hcd => ?_)
  · simp [Matrix.smul_vecMul, hy₀M]
  · exact smul_left_injective k hy₀ hcd

theorem br4_sum_vec [Fintype k] (ψ : AddChar k ℂ) (hψ : ψ.IsPrimitive) [DecidableEq (m → k)] (M : Matrix m m k)
    (y : m → k) : ∑ v : m → k, ψ (y ⬝ᵥ (M *ᵥ v)) =
      if y ᵥ* M = 0 then (Fintype.card (m → k) : ℂ) else 0 := by
  have : ∀ v : m → k, y ⬝ᵥ (M *ᵥ v) = (y ᵥ* M) ⬝ᵥ v := fun v => Matrix.dotProduct_mulVec _ _ _
  simp_rw [this]
  rw [br4_sum_char_dot ψ hψ]
  split_ifs <;> simp


open Classical in
theorem own_card_mul_sum_det_le {u : G → H} [Fintype k] (π : G →* GL n k) (A : Bool → Matrix n m k)
    {Θ : G → ℝ} (h0 : ∀ s, 0 ≤ Θ s) (hu : ∀ a b, inner ℂ (u a) (u b) = (Θ (a⁻¹ * b) : ℂ)) (Y : ℝ)
    (hY : 0 ≤ Y)
    (h : ∀ b : Bool, ∀ v : m → k, v ≠ 0 → ∑ s with A b *ᵥ v = (bif b then invTransposeGL else 1) (π s) • A b *ᵥ v, Θ s ≤ Y) :
    (Fintype.card k : ℝ) * ∑ s with ((A true)ᵀ * (π s).1 * A false).det = 0, Θ s ≤
      2 * univ.sum Θ + (Fintype.card k : ℝ) ^ Fintype.card m * √((Fintype.card k : ℝ) ^ Fintype.card n) * Y := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : AddChar k ℂ, ψ.IsPrimitive :=
    ⟨_, AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k⟩
  set r : ℝ := √((Fintype.card k : ℝ) ^ Fintype.card n) with hr_def
  have hkpos : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hrpos : 0 < r := Real.sqrt_pos.2 (pow_pos hkpos _)
  have hr2 : r ^ 2 = Fintype.card (n → k) := by
    rw [hr_def, Real.sq_sqrt (pow_nonneg hkpos.le _), Fintype.card_fun]; push_cast; rfl
  set T : ℝ := univ.sum Θ with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun s _ => h0 s
  -- le terme de phase
  let W : (m → k) → (m → k) → G → ℂ := fun y v s =>
    ψ ((A true *ᵥ y) ⬝ᵥ (π s • (A false *ᵥ v))) * (Θ s : ℂ)
  have hW : ∀ y v s, W y v s = ψ (y ⬝ᵥ (((A true)ᵀ * (π s).1 * A false) *ᵥ v)) * (Θ s : ℂ) := by
    intro y v s
    simp only [W]
    rw [← br4_dot_M]
    rfl
  -- (1) borne pour chaque couple (y, v)
  have hbound : ∀ y v : m → k, (∑ s, W y v s).re ≤
      (if y = 0 then T else 0) + (if v = 0 then T else 0) + r * Y := by
    intro y v
    have hrY : 0 ≤ r * Y := mul_nonneg hrpos.le hY
    by_cases hy : y = 0
    · have : ∑ s, W y v s = (T : ℂ) := by
        simp only [W, hy, Matrix.mulVec_zero, zero_dotProduct, AddChar.map_zero_eq_one, one_mul, hT]
        push_cast; rfl
      rw [this, Complex.ofReal_re, if_pos hy]
      have : 0 ≤ (if v = 0 then T else 0) := by split_ifs <;> linarith
      linarith
    by_cases hv : v = 0
    · have : ∑ s, W y v s = (T : ℂ) := by
        simp only [W, hv, Matrix.mulVec_zero, smul_zero, dotProduct_zero, AddChar.map_zero_eq_one, one_mul, hT]
        push_cast; rfl
      rw [this, Complex.ofReal_re, if_pos hv]
      have : 0 ≤ (if y = 0 then T else 0) := by split_ifs <;> linarith
      linarith
    -- y ≠ 0, v ≠ 0
    rw [if_neg hy, if_neg hv, zero_add, zero_add]
    set x : n → k := A true *ᵥ y
    set x' : n → k := A false *ᵥ v
    have hN1 := br4_norm_fixer π invTransposeGL Θ u hu (br4Four ψ r) (br4_four_orthonormal ψ hψ r hrpos hr2) x
    have hN2 := br4_norm_fixer π (1 : MulAut (GL n k)) Θ u hu
      (c₀ := br4Std) (br4_std_orthonormal (n := n) (k := k)) x'
    have hf1 := h true y hy
    have hf2 := h false v hv
    simp only [cond_true] at hf1
    simp only [cond_false] at hf2
    have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have hX : ‖br4Vec (fun a => br4Four ψ r (invTransposeGL (π a) • x)) u‖ ^ 2 ≤ Fintype.card G * Y := by
      rw [hN1]; exact mul_le_mul_of_nonneg_left hf1 hGpos.le
    have hX' : ‖br4Vec (fun a => br4Std (π a • x')) u‖ ^ 2 ≤ Fintype.card G * Y := by
      have := hN2
      simp only [MulAut.one_apply] at this
      rw [this]; exact mul_le_mul_of_nonneg_left hf2 hGpos.le
    have hcross := br4_cross π Θ u hu ψ r x x'
    set Ψ₁ := br4Vec (fun a => br4Four ψ r (invTransposeGL (π a) • x)) u
    set Ψ₂ := br4Vec (fun a => br4Std (π a • x')) u
    have hre : (inner ℂ Ψ₁ Ψ₂).re ≤ Fintype.card G * Y := by
      have h1 : (inner ℂ Ψ₁ Ψ₂).re ≤ ‖Ψ₁‖ * ‖Ψ₂‖ := re_inner_le_norm (𝕜 := ℂ) Ψ₁ Ψ₂
      nlinarith [sq_nonneg (‖Ψ₁‖ - ‖Ψ₂‖), norm_nonneg Ψ₁, norm_nonneg Ψ₂]
    rw [hcross] at hre
    have hsumW : ∑ s, W y v s = (r : ℂ) * ∑ s, ψ (x ⬝ᵥ (π s • x')) / (r : ℂ) * (Θ s : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
      simp only [W]
      field_simp
      exact mul_comm _ _
    rw [hsumW]
    have hre2 : ((Fintype.card G : ℂ) * ∑ s, ψ (x ⬝ᵥ (π s • x')) / (r : ℂ) * (Θ s : ℂ)).re =
        Fintype.card G * (∑ s, ψ (x ⬝ᵥ (π s • x')) / (r : ℂ) * (Θ s : ℂ)).re := by
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    rw [hre2] at hre
    have hre3 : (∑ s, ψ (x ⬝ᵥ (π s • x')) / (r : ℂ) * (Θ s : ℂ)).re ≤ Y :=
      le_of_mul_le_mul_left hre hGpos
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left hre3 hrpos.le
  -- (2) comptage de Fourier
  set Cm : ℝ := (Fintype.card (m → k) : ℝ) with hCm_def
  have hCm : Cm = (Fintype.card k : ℝ) ^ Fintype.card m := by
    rw [hCm_def, Fintype.card_fun]; push_cast; rfl
  have hCpos : 0 < Cm := by rw [hCm]; positivity
  let M : G → Matrix m m k := fun s => (A true)ᵀ * (π s).1 * A false
  let N : G → ℕ := fun s => #{y : m → k | y ᵥ* M s = 0}
  have hcount : ∀ s, ∑ y : m → k, ∑ v : m → k, ψ (y ⬝ᵥ ((M s) *ᵥ v)) = (Cm : ℂ) * (N s : ℂ) := by
    intro s
    simp_rw [br4_sum_vec ψ hψ]
    rw [← Finset.sum_filter]
    simp [N, hCm_def]
    ring
  have hlow : ∀ s, (if (M s).det = 0 then (Fintype.card k : ℝ) else 0) ≤ (N s : ℝ) := by
    intro s
    split_ifs with hd
    · exact_mod_cast br4_card_left_kernel (M s) hd
    · exact Nat.cast_nonneg _
  -- (3) assemblage
  have hZ : ((∑ y : m → k, ∑ v : m → k, ∑ s, W y v s) : ℂ) = ∑ s, (Cm : ℂ) * (N s : ℂ) * (Θ s : ℂ) := by
    have e1 : ∀ y : m → k, ∑ v : m → k, ∑ s, W y v s = ∑ s, ∑ v : m → k, W y v s :=
      fun y => Finset.sum_comm
    simp_rw [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hcount s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => hW y v s
  have hZre : (∑ y : m → k, ∑ v : m → k, ∑ s, W y v s).re = Cm * ∑ s, (N s : ℝ) * Θ s := by
    rw [hZ, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : (Cm : ℂ) * (N s : ℂ) * (Θ s : ℂ) = ((Cm * N s * Θ s : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]; ring
  have hZle : (∑ y : m → k, ∑ v : m → k, ∑ s, W y v s).re ≤ Cm * T + Cm * T + Cm * Cm * (r * Y) := by
    have e : (∑ y : m → k, ∑ v : m → k, ∑ s, W y v s).re = ∑ y : m → k, ∑ v : m → k, (∑ s, W y v s).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.re_sum]
    rw [e]
    have sa : ∑ y : m → k, ∑ v : m → k, (if y = 0 then T else 0) = Cm * T := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_ite_eq' Finset.univ (0 : m → k) (fun _ => T)]
      simp [hCm_def]
    have sb : ∑ y : m → k, ∑ v : m → k, (if v = 0 then T else 0) = Cm * T := by
      simp only [Finset.sum_ite_eq' Finset.univ (0 : m → k) (fun _ => T), Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hCm_def]
    have sc : ∑ y : m → k, ∑ v : m → k, (r * Y) = Cm * Cm * (r * Y) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hCm_def]; ring
    calc ∑ y : m → k, ∑ v : m → k, (∑ s, W y v s).re
        ≤ ∑ y : m → k, ∑ v : m → k, ((if y = 0 then T else 0) + (if v = 0 then T else 0) + r * Y) :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun v _ => hbound y v
      _ = Cm * T + Cm * T + Cm * Cm * (r * Y) := by
          simp only [Finset.sum_add_distrib, sa, sb, sc]
  -- conclusion
  have h4 : (Fintype.card k : ℝ) * ∑ s with ((A true)ᵀ * (π s).1 * A false).det = 0, Θ s ≤
      ∑ s, (N s : ℝ) * Θ s := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun s _ => ?_
    have := hlow s
    by_cases hd : ((A true)ᵀ * (π s).1 * A false).det = 0
    · have hd' : (M s).det = 0 := hd
      rw [if_pos hd'] at this
      rw [if_pos hd]
      exact mul_le_mul_of_nonneg_right this (h0 s)
    · have hd' : ¬ (M s).det = 0 := hd
      rw [if_neg hd]
      exact mul_nonneg (Nat.cast_nonneg _) (h0 s)
  have h5 : Cm * ∑ s, (N s : ℝ) * Θ s ≤ Cm * T + Cm * T + Cm * Cm * (r * Y) := hZre ▸ hZle
  have h6 : ∑ s, (N s : ℝ) * Θ s ≤ 2 * T + Cm * r * Y := by
    have : Cm * (∑ s, (N s : ℝ) * Θ s) ≤ Cm * (2 * T + Cm * r * Y) := by nlinarith
    exact le_of_mul_le_mul_left this hCpos
  rw [hCm] at h6
  exact h4.trans h6

end DetSum

end RHClosure

example : (type_of% @RHClosure.own_le_totient_mul_log) = (type_of% @le_totient_mul_log) := rfl
example : (type_of% @RHClosure.own_IsCentralProj_self_adjoint.{0, 0}) =
    (type_of% @IsCentralProj.self_adjoint.{0, 0}) := rfl
example : (type_of% @RHClosure.own_IsCentralProj_sum_norm_conv_le.{0, 0, 0}) =
    (type_of% @IsCentralProj.sum_norm_conv_le.{0, 0, 0}) := rfl
example : (type_of% @RHClosure.own_coeff_groupAlgElem.{0}) = (type_of% @coeff_groupAlgElem.{0}) := rfl
example : (type_of% @RHClosure.own_amplitudeSum_split) = (type_of% @Filling.amplitudeSum_split) := rfl
example : (type_of% @RHClosure.own_Fits_exists_translate_finrank_comap_le_BR4.{0}) =
    (type_of% @Filling.Fits.exists_translate_finrank_comap_le.{0}) := rfl
example : (type_of% @RHClosure.own_bad_share_le_BR4.{0, 0, 0}) = (type_of% @bad_share_le.{0, 0, 0}) := rfl

assert_avoids RHClosure.own_le_totient_mul_log : le_totient_mul_log
audit_external RHClosure.own_le_totient_mul_log
#print axioms RHClosure.own_le_totient_mul_log

assert_avoids RHClosure.own_IsCentralProj_self_adjoint : IsCentralProj.self_adjoint
audit_external RHClosure.own_IsCentralProj_self_adjoint
#print axioms RHClosure.own_IsCentralProj_self_adjoint

assert_avoids RHClosure.own_IsCentralProj_sum_norm_conv_le : IsCentralProj.sum_norm_conv_le
audit_external RHClosure.own_IsCentralProj_sum_norm_conv_le
#print axioms RHClosure.own_IsCentralProj_sum_norm_conv_le

assert_avoids RHClosure.own_coeff_groupAlgElem : coeff_groupAlgElem
audit_external RHClosure.own_coeff_groupAlgElem
#print axioms RHClosure.own_coeff_groupAlgElem

assert_avoids RHClosure.own_amplitudeSum_split : Filling.amplitudeSum_split
audit_external RHClosure.own_amplitudeSum_split
#print axioms RHClosure.own_amplitudeSum_split

assert_avoids RHClosure.own_Fits_exists_translate_finrank_comap_le_BR4 : Filling.Fits.exists_translate_finrank_comap_le
audit_external RHClosure.own_Fits_exists_translate_finrank_comap_le_BR4
#print axioms RHClosure.own_Fits_exists_translate_finrank_comap_le_BR4

assert_avoids RHClosure.own_bad_share_le_BR4 : bad_share_le
audit_external RHClosure.own_bad_share_le_BR4
#print axioms RHClosure.own_bad_share_le_BR4

example : (type_of% @RHClosure.own_card_mul_sum_det_le.{0, 0, 0, 0, 0}) =
    (type_of% @card_mul_sum_det_le.{0, 0, 0, 0, 0}) := rfl
assert_avoids RHClosure.own_card_mul_sum_det_le : card_mul_sum_det_le
assert_avoids RHClosure.own_card_mul_sum_det_le : sum_addChar_dotProduct
audit_external RHClosure.own_card_mul_sum_det_le
#print axioms RHClosure.own_card_mul_sum_det_le

/-!
## Bilan E517 (BR4)

Obtenus (dérivation propre, énoncé identique vérifié par `type_of%` ... `rfl`) :
`own_le_totient_mul_log`, `own_IsCentralProj_self_adjoint`, `own_IsCentralProj_sum_norm_conv_le`,
`own_coeff_groupAlgElem` (trivial : `rfl`), `own_amplitudeSum_split` (un seul appel externe : `summable_amplitude`),
`own_card_mul_sum_det_le` (somme de Gauss sur `k^m`, produit tensoriel remplacé par `ℓ²(k^n ; H)`),
et deux copies de nos modules BQ4 recâblées : `own_Fits_exists_translate_finrank_comap_le_BR4`,
`own_bad_share_le_BR4`.

Restent externes (fichier:ligne, longueur) :
* `Filling.summable_amplitude`        New/Filling/AmplitudeSums.lean:110 (2 l.) + `amplitudeAbs_lt_top_and_cut_le` :64-98 (35 l.) : estimation des noyaux de Bessel.
* `Filling.amplitudeSum_besselS_one`  New/Filling/AmplitudeSums.lean:198 (~17 l.) : orthonormalité des fonctions de Bessel, découpe.
* `Filling.re_trace_besselS_le`       New/Filling/Moments.lean:40 (61 l.) : mesure de Haar sur niveaux unitaires, phases, `exists_isFillingLevel`.
* `Filling.energy_fixingSet_le`       New/Filling/Moments.lean:105 (80 l.) : crible, énergie des liens, système fini de Bessel.
* `Filling.energy_compl_besselS_le`   New/Filling/Moments.lean:189 (29 l.).
* `Filling.sum_le_of_positive_type`   New/Filling/Moments.lean:226 (32 l.) : récurrence sur les places ; la part finie `card_mul_sum_det_le` est refaite ici, reste la structure `leadingMinor` / `idOrInvAdjoint` / `frameImage`.
* `Filling.sum_norm_amplitudeSum_le`  New/Filling/Moments.lean:262 (35 l.) : invariance unitaire de Bessel (`amplitudeSum_move`, `besselSys`).
* `labelChar_degree_bounds`           Lib/LocalGL/Green/LabelDegree.lean:35 (23 l.) + théorie de Green (`faithfulChar_injective`, Lib/General/Algebra/FaithfulChar.lean:9).
-/
