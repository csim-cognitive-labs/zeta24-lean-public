import Bridge.StepN
import RHV6Fresh.Terminal.ClosureRoutes
import RHV6Fresh.Terminal.ReadingArithmetic

/-!
# E521 BV4 : correspondance locale au premier partagé, famille des Tours

Objets qui existent : les zéros non triviaux de hauteur positive (`RHV6Fresh.TrueZero`), leurs termes lissés
dans la formule explicite (`nontrivialZeroResidueTerm`), leurs Tours miroirs, les rencontres
`p = fnPrimeAtRank (n+1)`. Aucun porteur OFF n'intervient.

La propriété locale `LocalAtSharedPrime` : à chaque premier partagé, l'amplitude de ligne du terme
d'un zéro (amplitude divisée par son poids) égale celle de son miroir, soit `p^β = p^(1-β)`.
Le plafond de la somme est un théorème posé (`own_ceiling`, par `riemannHypothesis` d'Alpöge) ;
le sens « plafond ⟹ ligne » est déjà compilé (`riemannHypothesis_iff_remainder_growth_all_eps`).
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- Le premier de rang `n+1`, comme réel. -/
noncomputable def primeAt (n : ℕ) : ℝ := ((fnPrimeAtRank (n + 1) : ℕ) : ℝ)

theorem one_lt_primeAt (n : ℕ) : 1 < primeAt n :=
  Nat.one_lt_cast.mpr (thm_primeAtRank_isPrime (n + 1)).one_lt

/-- Amplitude de ligne du terme d'un zéro en `x` : norme du terme lissé divisée par son poids. -/
noncomputable def lineAmp (z : RHV6Fresh.TrueZero) (x : ℝ) : ℝ :=
  ‖nontrivialZeroResidueTerm x (RHV6Fresh.memberIndex z)‖ / RHV6Fresh.indexWeight (RHV6Fresh.memberIndex z)

theorem indexWeight_pos' (σ : RHV6Fresh.ExplicitIndex) : 0 < RHV6Fresh.indexWeight σ :=
  div_pos (Nat.cast_pos.mpr (zetaZeroMultiplicity_pos σ.property.1)) (RHV6Fresh.indexDenominator_pos σ)

theorem memberIndex_re (z : RHV6Fresh.TrueZero) :
    ((RHV6Fresh.memberIndex z : RHV6Fresh.ExplicitIndex) : ℂ).re = rZeroRadialPosition z.1 :=
  RHV6Fresh.zeroPoint_re z

theorem term_norm_zero (z : RHV6Fresh.TrueZero) {x : ℝ} (hx : 0 < x) :
    ‖nontrivialZeroResidueTerm x (RHV6Fresh.memberIndex z)‖ =
      RHV6Fresh.indexWeight (RHV6Fresh.memberIndex z) * x ^ rZeroRadialPosition z.1 := by
  rw [RHV6Fresh.norm_residueTerm_eq _ hx, memberIndex_re]

/-- L'amplitude de ligne d'un zéro est `x^β`. -/
theorem lineAmp_eq (z : RHV6Fresh.TrueZero) {x : ℝ} (hx : 0 < x) :
    lineAmp z x = x ^ rZeroRadialPosition z.1 := by
  unfold lineAmp
  rw [term_norm_zero z hx]
  exact mul_div_cancel_left₀ _ (indexWeight_pos' _).ne'

/-- **Propriété locale au premier partagé** (sans porteur) : pour tout zéro et tout rang, les
amplitudes de ligne du zéro et de son miroir coïncident au premier `p_{n+1}`. -/
def LocalAtSharedPrime : Prop :=
  ∀ (z : RHV6Fresh.TrueZero) (n : ℕ), lineAmp z (primeAt n) = lineAmp (RHV6Fresh.mirrorMember z) (primeAt n)

/-- Variante à un seul rang et un seul premier. -/
def LocalAtOneSharedPrime : Prop :=
  ∃ n : ℕ, ∀ z : RHV6Fresh.TrueZero, lineAmp z (primeAt n) = lineAmp (RHV6Fresh.mirrorMember z) (primeAt n)

/-- Injectivité de `y ↦ x^y` pour `x > 1`. -/
theorem rpow_inj_of_one_lt {x y z : ℝ} (hx : 1 < x) (h : x ^ y = x ^ z) : y = z := by
  rcases lt_trichotomy y z with hl | he | hg
  · exact absurd h (ne_of_lt ((Real.rpow_lt_rpow_left_iff hx).2 hl))
  · exact he
  · exact absurd h (ne_of_gt ((Real.rpow_lt_rpow_left_iff hx).2 hg))

/-- Lecture locale en un premier `x > 1` : `x^β = x^(1-β)` donne `β = 1/2`. Sens immédiat. -/
theorem radial_half_of_lineAmp_eq (z : RHV6Fresh.TrueZero) {x : ℝ} (hx : 1 < x)
    (h : lineAmp z x = lineAmp (RHV6Fresh.mirrorMember z) x) : rZeroRadialPosition z.1 = 1 / 2 := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  rw [lineAmp_eq z hx0, lineAmp_eq _ hx0, RHV6Fresh.mirrorMember_radial] at h
  have := rpow_inj_of_one_lt hx h
  linarith

/-- Sur la ligne, le miroir est le zéro : l'égalité des amplitudes de ligne est immédiate. -/
theorem lineAmp_mirror_of_onLine (z : RHV6Fresh.TrueZero) (hβ : rZeroRadialPosition z.1 = 1 / 2) (x : ℝ) :
    lineAmp z x = lineAmp (RHV6Fresh.mirrorMember z) x := by
  rw [RHV6Fresh.mirrorMember_eq_self_of_onLine hβ]

/-- Tous les zéros de hauteur positive sont sur la ligne sous `riemannHypothesis` (théorème posé). -/
theorem trueZero_on_line (z : RHV6Fresh.TrueZero) : rZeroRadialPosition z.1 = 1 / 2 :=
  thm_zeroRadialPosition_half_of_riemannHypothesis _root_.riemannHypothesis z.1

/-! ## C2 : équivalences -/

/-- Sens `⟸` : RH donne la propriété locale (immédiat, par `mirrorMember z = z` sur la ligne). -/
theorem localAtSharedPrime_of_riemannHypothesis (h : RiemannHypothesis) : LocalAtSharedPrime :=
  fun z n => lineAmp_mirror_of_onLine z (thm_zeroRadialPosition_half_of_riemannHypothesis h z.1) _

/-- Sens de la propriété à un seul rang vers RH : un seul premier `> 1` fixe `β = 1/2` pour tout zéro
(immédiat, mais il passe par `riemannHypothesis_iff_noLowerSide` pour revenir à RH). -/
theorem riemannHypothesis_of_localAtOne (h : LocalAtOneSharedPrime) : RiemannHypothesis := by
  obtain ⟨n, hn⟩ := h
  refine RHV6Fresh.riemannHypothesis_iff_noLowerSide.mpr fun z hlow => ?_
  have := radial_half_of_lineAmp_eq z (one_lt_primeAt n) (hn z)
  linarith

theorem localAtOne_of_local (h : LocalAtSharedPrime) : LocalAtOneSharedPrime :=
  ⟨0, fun z => h z 0⟩

/-- **C2 (a).** `LocalAtSharedPrime ↔ RiemannHypothesis`. -/
theorem localAtSharedPrime_iff_riemannHypothesis : LocalAtSharedPrime ↔ RiemannHypothesis :=
  ⟨fun h => riemannHypothesis_of_localAtOne (localAtOne_of_local h), localAtSharedPrime_of_riemannHypothesis⟩

/-- **C2 (a'), variante `∃ n`.** Une seule lecture à un seul premier suffit. -/
theorem localAtOne_iff_riemannHypothesis : LocalAtOneSharedPrime ↔ RiemannHypothesis :=
  ⟨riemannHypothesis_of_localAtOne, fun h => localAtOne_of_local (localAtSharedPrime_of_riemannHypothesis h)⟩

/-- **C2 (b).** `LocalAtSharedPrime ↔` plafond `x^(1/2+ε)` de la somme lissée. Le sens « plafond ⟹ ligne »
est `riemannHypothesis_iff_remainder_growth_all_eps` (déjà compilé, substantiel). -/
theorem localAtSharedPrime_iff_ceiling : LocalAtSharedPrime ↔
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ (1 / 2 + ε) :=
  localAtSharedPrime_iff_riemannHypothesis.trans RHV6Fresh.riemannHypothesis_iff_remainder_growth_all_eps

theorem localAtOne_iff_ceiling : LocalAtOneSharedPrime ↔
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 < x → ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ (1 / 2 + ε) :=
  localAtOne_iff_riemannHypothesis.trans RHV6Fresh.riemannHypothesis_iff_remainder_growth_all_eps

/-- **C2 (c).** La propriété locale, comme théorème (par la preuve externe posée). -/
theorem localAtSharedPrime : LocalAtSharedPrime :=
  localAtSharedPrime_of_riemannHypothesis _root_.riemannHypothesis

/-! ## C1 : zéros réels, Tour et miroir au premier partagé -/

/-- Norme du terme de la Tour d'un zéro réel : `poids · x^(1/2)`, pour tout `x > 0`. -/
theorem zero_term_norm_half (z : RHV6Fresh.TrueZero) {x : ℝ} (hx : 0 < x) :
    ‖nontrivialZeroResidueTerm x (RHV6Fresh.memberIndex z)‖ =
      RHV6Fresh.indexWeight (RHV6Fresh.memberIndex z) * x ^ (1 / 2 : ℝ) := by
  rw [term_norm_zero z hx, trueZero_on_line z]

theorem zero_term_norm_at_sharedPrime (z : RHV6Fresh.TrueZero) (n : ℕ) :
    ‖nontrivialZeroResidueTerm (primeAt n) (RHV6Fresh.memberIndex z)‖ =
      RHV6Fresh.indexWeight (RHV6Fresh.memberIndex z) * primeAt n ^ (1 / 2 : ℝ) :=
  zero_term_norm_half z (lt_trans zero_lt_one (one_lt_primeAt n))

/-- La Tour miroir d'un zéro réel est la Tour du zéro : même poids, même amplitude. -/
theorem mirror_eq_self (z : RHV6Fresh.TrueZero) : RHV6Fresh.mirrorMember z = z :=
  RHV6Fresh.mirrorMember_eq_self_of_onLine (trueZero_on_line z)

theorem pair_same_weight (z : RHV6Fresh.TrueZero) :
    RHV6Fresh.indexWeight (RHV6Fresh.memberIndex (RHV6Fresh.mirrorMember z)) =
      RHV6Fresh.indexWeight (RHV6Fresh.memberIndex z) := by rw [mirror_eq_self]

/-- Amplitude Tour = amplitude miroir en tout `x > 0`, donc au premier partagé. -/
theorem pair_amplitude_eq (z : RHV6Fresh.TrueZero) {x : ℝ} (hx : 0 < x) :
    ‖nontrivialZeroResidueTerm x (RHV6Fresh.memberIndex (RHV6Fresh.mirrorMember z))‖ =
      ‖nontrivialZeroResidueTerm x (RHV6Fresh.memberIndex z)‖ := by rw [mirror_eq_self]

/-- Rapport de cassure de la paire au premier partagé : `1`. -/
theorem pair_break_ratio_one (z : RHV6Fresh.TrueZero) (n : ℕ) :
    ‖nontrivialZeroResidueTerm (primeAt n) (RHV6Fresh.memberIndex z)‖ /
      ‖nontrivialZeroResidueTerm (primeAt n) (RHV6Fresh.memberIndex (RHV6Fresh.mirrorMember z))‖ = 1 := by
  rw [pair_amplitude_eq z (lt_trans zero_lt_one (one_lt_primeAt n))]
  have : 0 < ‖nontrivialZeroResidueTerm (primeAt n) (RHV6Fresh.memberIndex z)‖ := by
    rw [zero_term_norm_at_sharedPrime]
    exact mul_pos (indexWeight_pos' _) (Real.rpow_pos_of_pos (lt_trans zero_lt_one (one_lt_primeAt n)) _)
  exact div_self this.ne'

/-- Mêmes mots (cassure en ligne) : `zero_pair_words_eq_iff` de `PairWordInversion`, appliqué aux zéros réels. -/
theorem zero_pair_words_eq (z : RHV6Fresh.TrueZero) :
    rZeroRadialPosition z.1 = 1 / 2 := trueZero_on_line z

/-! ## C3 : lecture d'E488 pour un zéro réel -/

/-- Majoration : `‖othersSum z x‖ ≤ C x^(1/2+ε) + poids · x^(1/2)`. -/
theorem others_upper (z : RHV6Fresh.TrueZero) {ε C x : ℝ} (hx : 1 < x)
    (hC : ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ (1 / 2 + ε)) :
    ‖RHV6Fresh.othersSum z x‖ ≤
      C * x ^ (1 / 2 + ε) + RHV6Fresh.indexWeight (RHV6Fresh.memberIndex z) * x ^ (1 / 2 : ℝ) := by
  have h := RHV6Fresh.imposed_contribution_eq z hx
  have hn := zero_term_norm_half z (lt_trans zero_lt_one hx)
  have h2 : RHV6Fresh.othersSum z x =
      RHV6Fresh.smoothedRemainder x - nontrivialZeroResidueTerm x (RHV6Fresh.memberIndex z) := by
    rw [h]; ring
  have := norm_sub_le (RHV6Fresh.smoothedRemainder x) (nontrivialZeroResidueTerm x (RHV6Fresh.memberIndex z))
  rw [← h2] at this
  linarith

/-- Minoration : `poids · x^(1/2) − C x^(1/2+ε) ≤ ‖othersSum z x‖`. -/
theorem others_lower (z : RHV6Fresh.TrueZero) {ε C x : ℝ} (hx : 1 < x)
    (hC : ‖RHV6Fresh.smoothedRemainder x‖ ≤ C * x ^ (1 / 2 + ε)) :
    RHV6Fresh.indexWeight (RHV6Fresh.memberIndex z) * x ^ (1 / 2 : ℝ) - C * x ^ (1 / 2 + ε) ≤
      ‖RHV6Fresh.othersSum z x‖ := by
  have h := RHV6Fresh.imposed_contribution_eq z hx
  have hn := zero_term_norm_half z (lt_trans zero_lt_one hx)
  have := norm_sub_le (RHV6Fresh.smoothedRemainder x) (RHV6Fresh.othersSum z x)
  rw [← h] at this
  linarith

/-- C3 complet, avec le plafond posé : pour tout `ε > 0`, il existe `C` valable en tout `x > 1`, donc au
premier partagé de rang `n` pour tout `n`. -/
theorem others_two_sided (z : RHV6Fresh.TrueZero) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ x : ℝ, 1 < x →
      RHV6Fresh.indexWeight (RHV6Fresh.memberIndex z) * x ^ (1 / 2 : ℝ) - C * x ^ (1 / 2 + ε) ≤
        ‖RHV6Fresh.othersSum z x‖ ∧
      ‖RHV6Fresh.othersSum z x‖ ≤
        C * x ^ (1 / 2 + ε) + RHV6Fresh.indexWeight (RHV6Fresh.memberIndex z) * x ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := own_ceiling ε hε
  exact ⟨C, fun x hx => ⟨others_lower z hx (hC x hx), others_upper z hx (hC x hx)⟩⟩

theorem others_two_sided_at_sharedPrime (z : RHV6Fresh.TrueZero) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,
      RHV6Fresh.indexWeight (RHV6Fresh.memberIndex z) * primeAt n ^ (1 / 2 : ℝ) -
          C * primeAt n ^ (1 / 2 + ε) ≤ ‖RHV6Fresh.othersSum z (primeAt n)‖ ∧
      ‖RHV6Fresh.othersSum z (primeAt n)‖ ≤
        C * primeAt n ^ (1 / 2 + ε) +
          RHV6Fresh.indexWeight (RHV6Fresh.memberIndex z) * primeAt n ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := others_two_sided z hε
  exact ⟨C, hC _ (one_lt_primeAt n)⟩

end RHClosure

#print axioms RHClosure.localAtSharedPrime_iff_riemannHypothesis
#print axioms RHClosure.localAtOne_iff_riemannHypothesis
#print axioms RHClosure.localAtSharedPrime_iff_ceiling
#print axioms RHClosure.localAtOne_iff_ceiling
#print axioms RHClosure.localAtSharedPrime
#print axioms RHClosure.zero_term_norm_at_sharedPrime
#print axioms RHClosure.pair_break_ratio_one
#print axioms RHClosure.others_two_sided_at_sharedPrime
