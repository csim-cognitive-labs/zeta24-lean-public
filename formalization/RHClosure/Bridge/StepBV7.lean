import Bridge.StepBV4
import RHV6Fresh.Terminal.TentBreakObligation
import RHV6Fresh.Terminal.PairWordInversion
import RHV6Fresh.Terminal.PairMeetingImposition
import RHV6Fresh.Terminal.ContactsFromGapsInversion

/-!
# E521 BV7 : lectures locales de la paire `(β,T)`, `(1-β,T)` au premier partagé, en objets de contact

Objets de contact de la Tour : `contactRealValue`, `lastContactBefore`, `cellFraction`, poids de tente de la
cassure `breakTentWeight`. Aucun porteur OFF, aucun terme de la somme `ψ` lissée.

* G1 (iii) : pour `β ∈ (0,1)`, `T > 0`, équivalence de lectures locales de la paire avec `β = 1/2`.
* G2 (i) : pour tout zéro réel et tout rang, ces lectures valent au premier `fnPrimeAtRank (n+1)`.
* G3 (ii) : propriété `ContactLocalAtSharedPrime` en objets de contact, équivalente à l'hypothèse de Riemann
  et à `LocalAtSharedPrime` (BV4) ; puis théorème.
* G4 (iii) : seuil explicite au-delà duquel l'amplitude d'une Tour de position `1/2 + δ` dépasse un plafond
  `K · x^(1/2 + δ/2)`, et conséquence par l'inégalité triangulaire, sans porteur.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

open RHV6Fresh

/-! ## G1 -/

/-- Lecture locale de la paire en `x` : mêmes mots, même poids de tente, même amplitude de cassure. -/
def PairReadingAt (β T x : ℝ) : Prop :=
  lastContactBefore (1 - β) T x = lastContactBefore β T x ∧
  breakTentWeight (1 - β) T x = breakTentWeight β T x ∧
  |contactRealValue (1 - β) T (lastContactBefore (1 - β) T x)| =
    |contactRealValue β T (lastContactBefore β T x)|

/-- Sur la ligne, la lecture locale vaut en tout `x` (sens immédiat : `1 - β = β`). -/
theorem pairReadingAt_of_half {T : ℝ} (x : ℝ) : PairReadingAt (1 / 2) T x := by
  unfold PairReadingAt
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  exact ⟨rfl, rfl, rfl⟩

/-- Un premier assez grand : pour tout `N` il existe `n` tel que `fnPrimeAtRank n ≥ N`. -/
theorem exists_prime_rank_ge (N : ℝ) : ∃ n : ℕ, N ≤ (fnPrimeAtRank n : ℝ) :=
  (primes_tendsto_atTop.eventually (eventually_ge_atTop N)).exists

/-- Égalité des amplitudes de cassure sur tous les premiers ⟹ ligne (contenu : rapport `p^(2β-1)` non borné). -/
theorem half_of_amp_eq_primes {β T : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hT : 0 < T)
    (h : ∀ n : ℕ, |contactRealValue (1 - β) T (lastContactBefore (1 - β) T (fnPrimeAtRank n : ℝ))| =
      |contactRealValue β T (lastContactBefore β T (fnPrimeAtRank n : ℝ))|) : β = 1 / 2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hu := pair_break_ratio_unbounded (β := 1 - β) (T := T) (by linarith) (by linarith) hT 1
    obtain ⟨N, hN⟩ := eventually_atTop.mp hu
    obtain ⟨n, hn⟩ := exists_prime_rank_ge N
    have h1 := hN _ hn
    rw [sub_sub_cancel, h n, div_self] at h1
    · exact lt_irrefl _ h1
    · exact (abs_pos.mpr (contactRealValue_ne_zero hβ _)).ne'
  · have hu := pair_break_ratio_unbounded hgt hβ1 hT 1
    obtain ⟨N, hN⟩ := eventually_atTop.mp hu
    obtain ⟨n, hn⟩ := exists_prime_rank_ge N
    have h1 := hN _ hn
    rw [← h n, div_self] at h1
    · exact lt_irrefl _ h1
    · exact (abs_pos.mpr (contactRealValue_ne_zero (by linarith) _)).ne'

/-- **G1.** Lectures locales exactes de la paire `(β,T)`, `(1-β,T)`, toutes équivalentes à `β = 1/2`.
1. `β = 1/2` ;
2. mêmes mots aux contacts sur tous les premiers (`pair_words_eq_iff`) ;
3. même poids de tente en un point `x > 1` (en particulier en un premier) (`pair_breakTentWeight_eq_iff`) ;
4. même poids de tente en tout `x > 0` ;
5. même amplitude de cassure sur tous les premiers (rapport `p^(1-2β)` non borné, `pair_break_ratio_unbounded`) ;
6. lecture locale complète `PairReadingAt` sur tous les premiers. -/
theorem pair_local_readings_iff_line {β T : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hT : 0 < T) :
    List.TFAE
      [ β = 1 / 2,
        ∀ n : ℕ, lastContactBefore (1 - β) T (fnPrimeAtRank n : ℝ) = lastContactBefore β T (fnPrimeAtRank n : ℝ),
        ∃ x : ℝ, 1 < x ∧ breakTentWeight (1 - β) T x = breakTentWeight β T x,
        ∀ x : ℝ, 0 < x → breakTentWeight (1 - β) T x = breakTentWeight β T x,
        ∀ n : ℕ, |contactRealValue (1 - β) T (lastContactBefore (1 - β) T (fnPrimeAtRank n : ℝ))| =
          |contactRealValue β T (lastContactBefore β T (fnPrimeAtRank n : ℝ))|,
        ∀ n : ℕ, PairReadingAt β T (fnPrimeAtRank n : ℝ) ] := by
  tfae_have 1 → 2 := fun h => (pair_words_eq_iff hβ hβ1 hT).mpr h
  tfae_have 1 → 4 := fun h x hx => (pair_breakTentWeight_eq_iff hβ hβ1 hT hx).mpr h
  tfae_have 4 → 3 := fun h => ⟨2, by norm_num, h 2 (by norm_num)⟩
  tfae_have 3 → 1 := fun ⟨x, hx, h⟩ => (pair_breakTentWeight_eq_iff hβ hβ1 hT (by linarith)).mp h
  tfae_have 2 → 1 := fun h => (pair_words_eq_iff hβ hβ1 hT).mp h
  tfae_have 1 → 5 := fun h n => by subst h; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  tfae_have 5 → 1 := fun h => half_of_amp_eq_primes hβ hβ1 hT h
  tfae_have 1 → 6 := fun h n => by subst h; exact pairReadingAt_of_half _
  tfae_have 6 → 5 := fun h n => (h n).2.2
  tfae_finish

/-! ## G2 : zéros réels -/

/-- Lecture locale de la paire d'un zéro réel en `x`. -/
def ZeroPairReadingAt (z : TrueZero) (x : ℝ) : Prop :=
  PairReadingAt (rZeroRadialPosition z.1) (rZeroHeight z.1) x

/-- La paire de contacts du miroir d'un zéro est `(1 - β, T)` : la lecture en objets de la Tour miroir. -/
theorem zeroPairReadingAt_mirror (z : TrueZero) (x : ℝ) :
    ZeroPairReadingAt z x ↔
      (lastContactBefore (rZeroRadialPosition (mirrorMember z).1) (rZeroHeight (mirrorMember z).1) x =
          lastContactBefore (rZeroRadialPosition z.1) (rZeroHeight z.1) x ∧
        breakTentWeight (rZeroRadialPosition (mirrorMember z).1) (rZeroHeight (mirrorMember z).1) x =
          breakTentWeight (rZeroRadialPosition z.1) (rZeroHeight z.1) x ∧
        |contactRealValue (rZeroRadialPosition (mirrorMember z).1) (rZeroHeight (mirrorMember z).1)
            (lastContactBefore (rZeroRadialPosition (mirrorMember z).1) (rZeroHeight (mirrorMember z).1) x)| =
          |contactRealValue (rZeroRadialPosition z.1) (rZeroHeight z.1)
            (lastContactBefore (rZeroRadialPosition z.1) (rZeroHeight z.1) x)|) := by
  rw [mirrorMember_radial, mirrorMember_ordinate]
  exact Iff.rfl

/-- **G2.** Pour tout zéro réel `z` et tout rang `n`, la lecture locale de la paire vaut au premier partagé
`p_{n+1}` (et en tout `x`). Théorème par `trueZero_on_line` (contrainte posée). -/
theorem zero_pairReading (z : TrueZero) (x : ℝ) : ZeroPairReadingAt z x := by
  have h := trueZero_on_line z
  unfold ZeroPairReadingAt
  rw [h]
  exact pairReadingAt_of_half x

theorem zero_pairReading_at_sharedPrime (z : TrueZero) (n : ℕ) : ZeroPairReadingAt z (primeAt n) :=
  zero_pairReading z _

/-- Amplitude de cassure exacte d'un zéro réel au premier partagé `p = p_{n+1}` :
`p^(1/2) · exp(−π · fraction / (2T)) / ‖⟨1/2, T⟩‖`. -/
theorem zero_break_amplitude_at_sharedPrime (z : TrueZero) (n : ℕ) :
    |contactRealValue (rZeroRadialPosition z.1) (rZeroHeight z.1)
        (lastContactBefore (rZeroRadialPosition z.1) (rZeroHeight z.1) (primeAt n))| =
      primeAt n ^ (1 / 2 : ℝ) *
        Real.exp (-(Real.pi * cellFraction (1 / 2) (rZeroHeight z.1) (primeAt n) / (2 * rZeroHeight z.1))) /
          ‖(⟨1 / 2, rZeroHeight z.1⟩ : ℂ)‖ := by
  have hx : 0 < primeAt n := lt_trans zero_lt_one (one_lt_primeAt n)
  have h := trueZero_on_line z
  rw [h, break_amplitude_exact (by norm_num) (zero_height_pos z) hx]
  congr 3
  ring

/-- Les lectures de G1, appliquées au zéro réel `z` (par `trueZero_on_line`) : mêmes mots sur tous les premiers. -/
theorem zero_words_eq_primes (z : TrueZero) (n : ℕ) :
    lastContactBefore (1 - rZeroRadialPosition z.1) (rZeroHeight z.1) (fnPrimeAtRank n : ℝ) =
      lastContactBefore (rZeroRadialPosition z.1) (rZeroHeight z.1) (fnPrimeAtRank n : ℝ) :=
  (pair_words_eq_iff (zero_radial_pos z) (zero_radial_lt_one z) (zero_height_pos z)).mpr (trueZero_on_line z) n

/-- Même poids de tente que le miroir, en tout `x > 0`. -/
theorem zero_tent_eq (z : TrueZero) {x : ℝ} (hx : 0 < x) :
    breakTentWeight (1 - rZeroRadialPosition z.1) (rZeroHeight z.1) x =
      breakTentWeight (rZeroRadialPosition z.1) (rZeroHeight z.1) x :=
  (pair_breakTentWeight_eq_iff (zero_radial_pos z) (zero_radial_lt_one z) (zero_height_pos z) hx).mpr
    (trueZero_on_line z)

/-- Même amplitude de cassure que le miroir sur tous les premiers. -/
theorem zero_amp_eq_primes (z : TrueZero) (n : ℕ) :
    |contactRealValue (1 - rZeroRadialPosition z.1) (rZeroHeight z.1)
        (lastContactBefore (1 - rZeroRadialPosition z.1) (rZeroHeight z.1) (fnPrimeAtRank n : ℝ))| =
      |contactRealValue (rZeroRadialPosition z.1) (rZeroHeight z.1)
        (lastContactBefore (rZeroRadialPosition z.1) (rZeroHeight z.1) (fnPrimeAtRank n : ℝ))| :=
  by rw [trueZero_on_line z, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

/-! ## G3 -/

/-- **Propriété locale en objets de contact.** Pour tout zéro réel et tout rang `n`, la lecture locale de la
paire (mêmes mots, même poids de tente, même amplitude de cassure) au premier partagé `p_{n+1}`. -/
def ContactLocalAtSharedPrime : Prop := ∀ (z : TrueZero) (n : ℕ), ZeroPairReadingAt z (primeAt n)

/-- Variante à un seul rang. -/
def ContactLocalAtOneSharedPrime : Prop := ∃ n : ℕ, ∀ z : TrueZero, ZeroPairReadingAt z (primeAt n)

/-- Sens contenu : la lecture locale à un seul premier (poids de tente) force `β = 1/2`. -/
theorem half_of_zeroPairReading (z : TrueZero) {x : ℝ} (hx : 1 < x) (h : ZeroPairReadingAt z x) :
    rZeroRadialPosition z.1 = 1 / 2 :=
  (pair_breakTentWeight_eq_iff (zero_radial_pos z) (zero_radial_lt_one z) (zero_height_pos z)
    (lt_trans zero_lt_one hx)).mp h.2.1

theorem riemannHypothesis_of_contactLocalAtOne (h : ContactLocalAtOneSharedPrime) : RiemannHypothesis := by
  obtain ⟨n, hn⟩ := h
  refine riemannHypothesis_iff_noLowerSide.mpr fun z hlow => ?_
  have := half_of_zeroPairReading z (one_lt_primeAt n) (hn z)
  linarith

theorem contactLocalAtOne_of_local (h : ContactLocalAtSharedPrime) : ContactLocalAtOneSharedPrime :=
  ⟨0, fun z => h z 0⟩

/-- Sens immédiat : la lecture locale vaut sur la ligne (par `1 - β = β`). -/
theorem contactLocal_of_riemannHypothesis (h : RiemannHypothesis) : ContactLocalAtSharedPrime := by
  intro z n
  unfold ZeroPairReadingAt
  rw [thm_zeroRadialPosition_half_of_riemannHypothesis h z.1]
  exact pairReadingAt_of_half _

theorem contactLocalAtSharedPrime_iff_riemannHypothesis : ContactLocalAtSharedPrime ↔ RiemannHypothesis :=
  ⟨fun h => riemannHypothesis_of_contactLocalAtOne (contactLocalAtOne_of_local h),
    contactLocal_of_riemannHypothesis⟩

theorem contactLocalAtOne_iff_riemannHypothesis : ContactLocalAtOneSharedPrime ↔ RiemannHypothesis :=
  ⟨riemannHypothesis_of_contactLocalAtOne,
    fun h => contactLocalAtOne_of_local (contactLocal_of_riemannHypothesis h)⟩

theorem contactLocalAtSharedPrime_iff_localAtSharedPrime : ContactLocalAtSharedPrime ↔ LocalAtSharedPrime :=
  contactLocalAtSharedPrime_iff_riemannHypothesis.trans localAtSharedPrime_iff_riemannHypothesis.symm

theorem contactLocalAtSharedPrime : ContactLocalAtSharedPrime := fun z n => zero_pairReading_at_sharedPrime z n

/-! ## G4 -/

/-- Seuil explicite : au-delà de `x* = (K/w)^(2/δ)` l'amplitude `w x^(1/2+δ)` dépasse `K x^(1/2+δ/2)`. -/
noncomputable def ceilingThreshold (w δ K : ℝ) : ℝ := (K / w) ^ (2 / δ)

theorem rpow_split {x : ℝ} (hx : 0 < x) (δ : ℝ) :
    x ^ (1 / 2 + δ) = x ^ (1 / 2 + δ / 2) * x ^ (δ / 2) := by
  rw [← Real.rpow_add hx]; congr 1; ring

/-- `w x^(1/2+δ) > K x^(1/2+δ/2) ⟺ x^(δ/2) > K/w`. -/
theorem amplitude_gt_ceiling_iff {w δ K x : ℝ} (hw : 0 < w) (hx : 1 < x) :
    K * x ^ (1 / 2 + δ / 2) < w * x ^ (1 / 2 + δ) ↔ K / w < x ^ (δ / 2) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hp : 0 < x ^ (1 / 2 + δ / 2) := Real.rpow_pos_of_pos hx0 _
  rw [rpow_split hx0 δ, div_lt_iff₀ hw]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- `x^(δ/2) > K/w ⟺ x > x*`, pour `δ > 0`, `K ≥ 0`, `w > 0`, `x > 1`. -/
theorem rpow_gt_iff_gt_threshold {w δ K x : ℝ} (hw : 0 < w) (hδ : 0 < δ) (hK : 0 ≤ K) (hx : 1 < x) :
    K / w < x ^ (δ / 2) ↔ ceilingThreshold w δ K < x := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have ha : 0 ≤ K / w := div_nonneg hK hw.le
  have hq : 0 < 2 / δ := by positivity
  unfold ceilingThreshold
  rw [← Real.rpow_lt_rpow_iff (z := 2 / δ) ha (Real.rpow_nonneg hx0.le _) hq,
    ← Real.rpow_mul hx0.le]
  have : δ / 2 * (2 / δ) = 1 := by field_simp
  rw [this, Real.rpow_one]

/-- **G4a.** Pour `x > 1`, `x* < x` ⟺ l'amplitude de la Tour dépasse seule le plafond. -/
theorem amplitude_gt_ceiling_iff_threshold {w δ K x : ℝ} (hw : 0 < w) (hδ : 0 < δ) (hK : 0 ≤ K) (hx : 1 < x) :
    K * x ^ (1 / 2 + δ / 2) < w * x ^ (1 / 2 + δ) ↔ ceilingThreshold w δ K < x :=
  (amplitude_gt_ceiling_iff hw hx).trans (rpow_gt_iff_gt_threshold hw hδ hK hx)

/-- **G4b.** Sans porteur : `t = S − O`, `‖t x‖ = w x^(1/2+δ)`, `‖S x‖ ≤ K x^(1/2+δ/2)` ⟹
`‖O x‖ ≥ w x^(1/2+δ) − K x^(1/2+δ/2)`, strictement positif au-delà du seuil. Aucune borne sur `O`
n'est supposée ni conclue : c'est l'excédent que les autres termes devraient porter. -/
theorem others_ge_amplitude_sub_ceiling_param {w δ K x : ℝ} (S O t : ℝ → ℂ)
    (hw : 0 < w) (hδ : 0 < δ) (hK : 0 ≤ K) (hx : 1 < x)
    (hSO : t x = S x - O x) (ht : ‖t x‖ = w * x ^ (1 / 2 + δ))
    (hS : ‖S x‖ ≤ K * x ^ (1 / 2 + δ / 2)) :
    w * x ^ (1 / 2 + δ) - K * x ^ (1 / 2 + δ / 2) ≤ ‖O x‖ ∧
      (ceilingThreshold w δ K < x → 0 < w * x ^ (1 / 2 + δ) - K * x ^ (1 / 2 + δ / 2) ∧
        0 < ‖O x‖) := by
  have h1 : ‖t x‖ ≤ ‖S x‖ + ‖O x‖ := by rw [hSO]; exact norm_sub_le _ _
  have h2 : w * x ^ (1 / 2 + δ) - K * x ^ (1 / 2 + δ / 2) ≤ ‖O x‖ := by linarith
  refine ⟨h2, fun hth => ?_⟩
  have := (amplitude_gt_ceiling_iff_threshold hw hδ hK hx).mpr hth
  exact ⟨by linarith, by linarith⟩

/-- Il existe des premiers partagés au-delà de tout seuil. -/
theorem exists_sharedPrime_above (N : ℝ) : ∃ n : ℕ, N < primeAt n := by
  obtain ⟨n, hn⟩ := (primes_tendsto_atTop.eventually (eventually_gt_atTop N)).exists
  refine ⟨n, lt_of_lt_of_le hn ?_⟩
  unfold primeAt
  exact_mod_cast (thm_primeAtRank_strictMono (Nat.lt_succ_self n)).le

end RHClosure

#print axioms RHClosure.pair_local_readings_iff_line
#print axioms RHClosure.half_of_amp_eq_primes
#print axioms RHClosure.zero_pairReading_at_sharedPrime
#print axioms RHClosure.zero_break_amplitude_at_sharedPrime
#print axioms RHClosure.zero_words_eq_primes
#print axioms RHClosure.zero_tent_eq
#print axioms RHClosure.zero_amp_eq_primes
#print axioms RHClosure.contactLocalAtSharedPrime_iff_riemannHypothesis
#print axioms RHClosure.contactLocalAtOne_iff_riemannHypothesis
#print axioms RHClosure.contactLocalAtSharedPrime_iff_localAtSharedPrime
#print axioms RHClosure.contactLocalAtSharedPrime
#print axioms RHClosure.amplitude_gt_ceiling_iff_threshold
#print axioms RHClosure.others_ge_amplitude_sub_ceiling_param
#print axioms RHClosure.exists_sharedPrime_above
