import Bridge.StepBV7
import RHV6Fresh.Terminal.CollectiveContactAccumulation

/-!
# E522 BW1 : limite quantitative au raccord, constantes liées à la Tour (Tour active)

Définitions du pré-enregistrement E522 §1 et contradiction par l'inégalité triangulaire sur `t = S − O`.
La Tour `K : RHV6Fresh.OffCarrier` reste une hypothèse active dans tout le module.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

open RHV6Fresh

/-- Moitié S : la somme lissée sur les premiers, au premier partagé, est bornée par `a` fois l'amplitude de la Tour miroir. -/
def JunctionLimitS (K : RHV6Fresh.OffCarrier) (a : ℝ) : Prop :=
  ‖RHV6Fresh.smoothedRemainder (sharedPrime K)‖ ≤ a * (mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift))

/-- Moitié O : la somme des termes des autres zéros, au premier partagé, est bornée par `b` fois l'amplitude. -/
def JunctionLimitO (K : RHV6Fresh.OffCarrier) (b : ℝ) : Prop :=
  ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K)‖ ≤
    b * (mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift))

/-- Limite quantitative au raccord, constantes liées à la Tour. -/
def JunctionLimit (K : RHV6Fresh.OffCarrier) : Prop :=
  ∃ a b : ℝ, a + b < 1 ∧
    ‖RHV6Fresh.smoothedRemainder (sharedPrime K)‖ ≤ a * (mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift)) ∧
    ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K)‖ ≤
      b * (mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift))

theorem junctionLimit_iff (K : RHV6Fresh.OffCarrier) :
    JunctionLimit K ↔ ∃ a b : ℝ, a + b < 1 ∧ JunctionLimitS K a ∧ JunctionLimitO K b :=
  Iff.rfl

/-- Le test : la limite au raccord produit la contradiction (lecture exacte de la Tour au raccord). -/
theorem junction_contradiction (K : RHV6Fresh.OffCarrier) (h : JunctionLimit K) : False := by
  obtain ⟨a, b, hab, hS, hO⟩ := h
  have ht := RHClosure.mirror_term_norm_at_sharedPrime K
  have heq : nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K) =
      RHV6Fresh.smoothedRemainder (sharedPrime K) -
        RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K) :=
    RHV6Fresh.imposed_contribution_eq (RHV6Fresh.mirrorMember K.zero) (one_lt_sharedPrime K)
  have h2 := norm_sub_le (RHV6Fresh.smoothedRemainder (sharedPrime K))
    (RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K))
  rw [← heq, ht] at h2
  have hpos : 0 < mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift) :=
    mul_pos (mirrorWeight_pos K) (Real.rpow_pos_of_pos (lt_trans zero_lt_one (one_lt_sharedPrime K)) _)
  nlinarith

/-! ## B. Moitié S avec la contrainte -/

/-- **B1.** Le plafond de `S` en un premier partagé, exposant `1/2 + ε`, constante UNIVERSELLE (indépendante de la Tour),
par `own_ceiling_at_meetings`. -/
theorem junction_S_ceiling_universal : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ K : RHV6Fresh.OffCarrier,
    ‖RHV6Fresh.smoothedRemainder (sharedPrime K)‖ ≤ C * sharedPrime K ^ (1 / 2 + ε) := by
  intro ε hε
  obtain ⟨C, hC⟩ := own_ceiling_at_meetings ε hε
  exact ⟨C, fun K => hC (K.n)⟩

/-- La constante d'un plafond de `S` est positive ou nulle. -/
theorem ceiling_const_nonneg {C ε : ℝ}
    (h : ∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ (1 / 2 + ε)) : 0 ≤ C := by
  have h2 := h 2 (by norm_num)
  have hp : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 + ε) := Real.rpow_pos_of_pos (by norm_num) _
  exact (mul_nonneg_iff_of_pos_right hp).mp ((norm_nonneg _).trans h2)

/-- **B2.** Énoncé exact : si `C` plafonne `S` à l'exposant `1/2 + δ/2` et si `(C/(a·w))^(2/δ) < p` (seuil de BV7),
alors la moitié S vaut avec la constante `a > 0`. -/
theorem junctionLimitS_of_threshold (K : RHV6Fresh.OffCarrier) {a C : ℝ} (ha : 0 < a)
    (hC : ∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ (1 / 2 + K.radialShift / 2))
    (hth : ceilingThreshold (a * mirrorWeight K) K.radialShift C < sharedPrime K) :
    JunctionLimitS K a := by
  have hC0 : 0 ≤ C := ceiling_const_nonneg (ε := K.radialShift / 2) hC
  have h := (amplitude_gt_ceiling_iff_threshold (w := a * mirrorWeight K) (δ := K.radialShift) (K := C)
    (x := sharedPrime K) (mul_pos ha (mirrorWeight_pos K)) K.radialShift_pos hC0 (one_lt_sharedPrime K)).mpr hth
  unfold JunctionLimitS
  have := hC _ (one_lt_sharedPrime K)
  nlinarith

/-- Forme `(C/(a w))^(2/δ)` explicite du seuil. -/
theorem ceilingThreshold_mul_eq (w δ a C : ℝ) :
    ceilingThreshold (a * w) δ C = (C / (a * w)) ^ (2 / δ) := rfl

/-- **Inégalité manquante n° 1 (NON supposée).** Pour le premier partagé de la même Tour : il existe une constante
de plafond `C ≥ 0` de `S` à l'exposant `1/2 + δ/2` telle que `(C/(a·w))^(2/δ) < p`. Tout est compilé sauf la
dernière inégalité, qui relie `p = sharedPrime K` à `w = mirrorWeight K`, `δ = K.radialShift` et à la constante `C`. -/
def MissingThresholdAtJunction (K : RHV6Fresh.OffCarrier) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    (∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ (1 / 2 + K.radialShift / 2)) ∧
    (C / (a * mirrorWeight K)) ^ (2 / K.radialShift) < sharedPrime K

theorem junctionLimitS_of_missing (K : RHV6Fresh.OffCarrier) {a : ℝ} (ha : 0 < a)
    (h : MissingThresholdAtJunction K a) : JunctionLimitS K a := by
  obtain ⟨C, _, hC, hth⟩ := h
  exact junctionLimitS_of_threshold K ha hC hth

/-- Le plafond de `S` à l'exposant `1/2 + δ/2` existe pour chaque Tour (partie compilée de la donnée de
`MissingThresholdAtJunction`) : seule l'inégalité de seuil manque. -/
theorem exists_ceiling_for_junction (K : RHV6Fresh.OffCarrier) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ (1 / 2 + K.radialShift / 2) := by
  obtain ⟨C, hC⟩ := own_ceiling (K.radialShift / 2) (by linarith [K.radialShift_pos])
  exact ⟨C, ceiling_const_nonneg hC, hC⟩

/-- Contrapartie : si la moitié O vaut avec `b < 1` et si `C` plafonne `S`, alors `p` est AU PLUS le seuil
`(C/((1-b) w))^(2/δ)` : la moitié O avec `b < 1` est incompatible avec une inégalité de seuil stricte pour `a = 1 - b`. -/
theorem junctionO_forces_prime_below_threshold (K : RHV6Fresh.OffCarrier) {b C : ℝ} (hb : b < 1)
    (hC : ∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ (1 / 2 + K.radialShift / 2))
    (hO : JunctionLimitO K b) :
    sharedPrime K ≤ ceilingThreshold ((1 - b) * mirrorWeight K) K.radialShift C := by
  by_contra hcon
  push Not at hcon
  have hC0 : 0 ≤ C := ceiling_const_nonneg (ε := K.radialShift / 2) hC
  have h := (amplitude_gt_ceiling_iff_threshold (w := (1 - b) * mirrorWeight K) (δ := K.radialShift) (K := C)
    (x := sharedPrime K) (mul_pos (by linarith) (mirrorWeight_pos K)) K.radialShift_pos hC0
    (one_lt_sharedPrime K)).mpr hcon
  have ht := RHClosure.mirror_term_norm_at_sharedPrime K
  have heq : nontrivialZeroResidueTerm (sharedPrime K) (mirrorIndex K) =
      RHV6Fresh.smoothedRemainder (sharedPrime K) -
        RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K) :=
    RHV6Fresh.imposed_contribution_eq (RHV6Fresh.mirrorMember K.zero) (one_lt_sharedPrime K)
  have h2 := norm_sub_le (RHV6Fresh.smoothedRemainder (sharedPrime K))
    (RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K))
  rw [← heq, ht] at h2
  have h3 := hC _ (one_lt_sharedPrime K)
  unfold JunctionLimitO at hO
  nlinarith

/-! ## C. Moitié O avec la contrainte -/

/-- Le terme de l'indice conjugué a même poids que celui de l'indice. -/
theorem indexWeight_conjugateIndex (σ : RHV6Fresh.ExplicitIndex) :
    RHV6Fresh.indexWeight (RHV6Fresh.conjugateIndex σ) = RHV6Fresh.indexWeight σ := by
  unfold RHV6Fresh.indexWeight
  rw [RHV6Fresh.conjugateIndex_val, zetaZeroMultiplicity_conj σ.2.1, Complex.norm_conj]
  have : ‖(starRingEnd ℂ) (σ : ℂ) + 1‖ = ‖(σ : ℂ) + 1‖ := by
    rw [show (starRingEnd ℂ) (σ : ℂ) + 1 = (starRingEnd ℂ) ((σ : ℂ) + 1) by simp, Complex.norm_conj]
  rw [this]

/-- **C3.** Le terme de l'indice conjugué du miroir a la même norme `w · x^(1/2+δ)` que celui du miroir. -/
theorem conj_term_norm_eq (K : RHV6Fresh.OffCarrier) {x : ℝ} (hx : 0 < x) :
    ‖nontrivialZeroResidueTerm x (RHV6Fresh.conjugateIndex (mirrorIndex K))‖ =
      mirrorWeight K * x ^ (1 / 2 + K.radialShift) := by
  rw [RHV6Fresh.norm_residueTerm_eq _ hx, indexWeight_conjugateIndex, RHV6Fresh.conjugateIndex_val,
    Complex.conj_re, mirrorIndex_re]
  rfl

/-- L'indice conjugué du miroir est un AUTRE indice (hauteur du miroir `> 0`), donc il figure dans `othersSum`. -/
theorem conj_mirror_ne (K : RHV6Fresh.OffCarrier) :
    RHV6Fresh.conjugateIndex (mirrorIndex K) ≠ mirrorIndex K := by
  intro h
  have hh := congrArg (fun σ : RHV6Fresh.ExplicitIndex => (σ : ℂ).im) h
  simp only [RHV6Fresh.conjugateIndex_val, Complex.conj_im] at hh
  have hpos : 0 < ((mirrorIndex K : RHV6Fresh.ExplicitIndex) : ℂ).im := by
    have := (RHV6Fresh.mirrorMember K.zero).2
    unfold mirrorIndex RHV6Fresh.memberIndex
    exact this
  linarith

theorem summable_norm_others (K : RHV6Fresh.OffCarrier) {x : ℝ} (hx : 1 < x) :
    Summable fun σ : RHV6Fresh.ExplicitIndex =>
      ‖if σ = mirrorIndex K then (0 : ℂ) else nontrivialZeroResidueTerm x σ‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun σ => by split_ifs <;> simp)
    (nontrivial_zero_residue_series_summable hx).norm

/-- **C2.** Majoration terme à terme : `‖O(x)‖ ≤ Σ' σ, ‖terme de σ (σ ≠ miroir)‖`, sommabilité compilée. -/
theorem othersSum_norm_le_tsum_norm (K : RHV6Fresh.OffCarrier) {x : ℝ} (hx : 1 < x) :
    ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) x‖ ≤
      ∑' σ : RHV6Fresh.ExplicitIndex,
        ‖if σ = mirrorIndex K then (0 : ℂ) else nontrivialZeroResidueTerm x σ‖ := by
  unfold RHV6Fresh.othersSum
  convert norm_tsum_le_tsum_norm (summable_norm_others K hx)
  rfl

/-- **C3 (suite).** Le majorant terme à terme est au moins `w · x^(1/2+δ)` : le terme du conjugué du miroir, de même
norme que celui du miroir, en fait partie. Donc toute borne de `‖O(x)‖` obtenue par les normes des termes donne
une constante `b ≥ 1` (relativement à l'amplitude `w · x^(1/2+δ)`) et ne peut pas fournir `JunctionLimitO K b` avec `b < 1`. -/
theorem tsum_norm_others_ge_amplitude (K : RHV6Fresh.OffCarrier) {x : ℝ} (hx : 1 < x) :
    mirrorWeight K * x ^ (1 / 2 + K.radialShift) ≤
      ∑' σ : RHV6Fresh.ExplicitIndex,
        ‖if σ = mirrorIndex K then (0 : ℂ) else nontrivialZeroResidueTerm x σ‖ := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hs : Summable fun σ : RHV6Fresh.ExplicitIndex =>
      ‖if σ = mirrorIndex K then (0 : ℂ) else nontrivialZeroResidueTerm x σ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun σ => by split_ifs <;> simp)
      (nontrivial_zero_residue_series_summable hx).norm
  have h1 := hs.le_tsum (RHV6Fresh.conjugateIndex (mirrorIndex K)) (fun _ _ => norm_nonneg _)
  rw [if_neg (conj_mirror_ne K), conj_term_norm_eq K hx0] at h1
  exact h1

/-- **C4.** Inégalité manquante n° 2 (NON supposée) : la moitié O avec une constante `b` complémentaire de `a`. -/
def MissingOthersBoundAtJunction (K : RHV6Fresh.OffCarrier) (a : ℝ) : Prop :=
  ∃ b : ℝ, a + b < 1 ∧
    ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K)‖ ≤
      b * (mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift))

/-- **C5.** Le plafond donne la minoration (autre sens) : `‖O(p)‖ ≥ w p^(1/2+δ) − C p^(1/2+δ/2)` (StepN N3). -/
theorem junction_others_lower (K : RHV6Fresh.OffCarrier) :
    ∃ C : ℝ, mirrorWeight K * sharedPrime K ^ (1 / 2 + K.radialShift) -
        C * sharedPrime K ^ (1 / 2 + K.radialShift / 2) ≤
      ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) (sharedPrime K)‖ :=
  others_at_sharedPrime_under_ceiling K

/-- Les deux manques ensemble donnent `JunctionLimit` ; réciproquement `JunctionLimit` donne le second manque. -/
theorem junctionLimit_of_missing (K : RHV6Fresh.OffCarrier) {a : ℝ} (ha : 0 < a)
    (h1 : MissingThresholdAtJunction K a) (h2 : MissingOthersBoundAtJunction K a) : JunctionLimit K := by
  obtain ⟨b, hab, hO⟩ := h2
  exact ⟨a, b, hab, junctionLimitS_of_missing K ha h1, hO⟩

/-! ## D. Variante en aval -/

/-- **D.** Rencontre `m ≥ K.n` au-delà du seuil : au premier `q = p_{m+1}`, la moitié S vaut avec `a = 1/2`
(constantes `w`, `δ` de la même Tour), et la moitié O est minorée par `w/2 · q^(1/2+δ)`. Aucune contradiction : `q`
n'est pas le premier partagé de la Tour sauf `m = K.n`. -/
theorem junction_downstream (K : RHV6Fresh.OffCarrier) :
    ∃ m : ℕ, K.n ≤ m ∧
      ‖RHV6Fresh.smoothedRemainder ((fnPrimeAtRank (m + 1) : ℕ) : ℝ)‖ ≤
        1 / 2 * (mirrorWeight K * ((fnPrimeAtRank (m + 1) : ℕ) : ℝ) ^ (1 / 2 + K.radialShift)) ∧
      1 / 2 * (mirrorWeight K * ((fnPrimeAtRank (m + 1) : ℕ) : ℝ) ^ (1 / 2 + K.radialShift)) <
        ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember K.zero) ((fnPrimeAtRank (m + 1) : ℕ) : ℝ)‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_ceiling_for_junction K
  have hw := mirrorWeight_pos K
  have hδ := K.radialShift_pos
  have hev : ∀ᶠ n : ℕ in atTop, ceilingThreshold ((1 / 2) * mirrorWeight K) K.radialShift C <
      (fnPrimeAtRank n : ℝ) := primes_tendsto_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨n, hn, hn2⟩ := (hev.and (eventually_ge_atTop (K.n + 1))).exists
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hq1 : 1 < ((fnPrimeAtRank (m + 1) : ℕ) : ℝ) :=
    Nat.one_lt_cast.mpr (thm_primeAtRank_isPrime (m + 1)).one_lt
  have h := (amplitude_gt_ceiling_iff_threshold (w := (1 / 2) * mirrorWeight K) (δ := K.radialShift) (K := C)
    (x := ((fnPrimeAtRank (m + 1) : ℕ) : ℝ)) (by positivity) hδ hC0 hq1).mpr hn
  have hS := hC _ hq1
  have hO := others_ge_amplitude_sub_ceiling K hq1 hS
  refine ⟨m, by omega, ?_, ?_⟩
  · nlinarith
  · nlinarith

end RHClosure

#print axioms RHClosure.junction_S_ceiling_universal
#print axioms RHClosure.junctionLimitS_of_threshold
#print axioms RHClosure.junctionLimitS_of_missing
#print axioms RHClosure.junctionO_forces_prime_below_threshold
#print axioms RHClosure.conj_term_norm_eq
#print axioms RHClosure.conj_mirror_ne
#print axioms RHClosure.othersSum_norm_le_tsum_norm
#print axioms RHClosure.tsum_norm_others_ge_amplitude
#print axioms RHClosure.junction_others_lower
#print axioms RHClosure.junctionLimit_of_missing
#print axioms RHClosure.junction_downstream
assert_avoids RHClosure.junction_contradiction : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.junctionLimitS_of_threshold : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.junctionLimitS_of_missing : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.junctionO_forces_prime_below_threshold : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.conj_term_norm_eq : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.conj_mirror_ne : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.othersSum_norm_le_tsum_norm : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.tsum_norm_others_ge_amplitude : New.grh riemannHypothesis RiemannHypothesis
assert_avoids RHClosure.junctionLimit_of_missing : New.grh riemannHypothesis RiemannHypothesis
