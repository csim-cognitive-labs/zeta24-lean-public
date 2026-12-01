import Bridge.StepL
import Bridge.StepK
import RHV6Fresh.Terminal.OffCarrier
import RHV6Fresh.Terminal.ExplicitFormulaLink
import RHV6Fresh.Terminal.RemainderRegime
import RHV6Fresh.Terminal.HeightPacket
import RHV6Fresh.Terminal.GeneratedFrequency

/-!
# E488 : amplitude exacte de la Tour miroir du porteur au premier partagé

Amplitude exacte de la Tour miroir du porteur au premier partagé, contre le plafond de la somme ;
aucune contradiction n'est tirée au premier partagé. N1, N2, N5 sont sans la preuve externe ;
N3, N4 appellent `riemannHypothesis` par `own_ceiling`. La taille de fenêtre `[t, t²]`,
`t = 10⁶ log M_n`, est celle d'Alpöge avec Claude.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

/-- Le zéro miroir du porteur, comme indice de la somme explicite. -/
noncomputable def mirrorIndex (C : RHV6Fresh.OffCarrier) : RHV6Fresh.ExplicitIndex :=
  RHV6Fresh.memberIndex (RHV6Fresh.mirrorMember C.zero)

/-- Le poids de la Tour miroir. -/
noncomputable def mirrorWeight (C : RHV6Fresh.OffCarrier) : ℝ := RHV6Fresh.indexWeight (mirrorIndex C)

/-- Le premier partagé du porteur. -/
noncomputable def sharedPrime (C : RHV6Fresh.OffCarrier) : ℝ := ((fnPrimeAtRank (C.n + 1) : ℕ) : ℝ)

theorem mirrorWeight_pos (C : RHV6Fresh.OffCarrier) : 0 < mirrorWeight C := by
  unfold mirrorWeight RHV6Fresh.indexWeight
  exact div_pos (Nat.cast_pos.mpr (zetaZeroMultiplicity_pos (mirrorIndex C).property.1))
    (RHV6Fresh.indexDenominator_pos (mirrorIndex C))

theorem one_lt_sharedPrime (C : RHV6Fresh.OffCarrier) : 1 < sharedPrime C :=
  Nat.one_lt_cast.mpr (thm_primeAtRank_isPrime (C.n + 1)).one_lt

theorem mirrorIndex_re (C : RHV6Fresh.OffCarrier) :
    ((mirrorIndex C : RHV6Fresh.ExplicitIndex) : ℂ).re = 1 / 2 + C.radialShift := by
  rw [← C.mirror_radial_eq]
  exact RHV6Fresh.zeroPoint_re _

/-- **N1.** -/
theorem mirror_term_norm (C : RHV6Fresh.OffCarrier) {x : ℝ} (hx : 0 < x) :
    ‖nontrivialZeroResidueTerm x (mirrorIndex C)‖ = mirrorWeight C * x ^ (1 / 2 + C.radialShift) := by
  rw [RHV6Fresh.norm_residueTerm_eq (mirrorIndex C) hx, mirrorIndex_re]
  rfl

theorem mirror_term_norm_at_sharedPrime (C : RHV6Fresh.OffCarrier) :
    ‖nontrivialZeroResidueTerm (sharedPrime C) (mirrorIndex C)‖ =
      mirrorWeight C * sharedPrime C ^ (1 / 2 + C.radialShift) :=
  mirror_term_norm C (lt_trans zero_lt_one (one_lt_sharedPrime C))

/-- **N2.** -/
theorem others_ge_amplitude_sub_ceiling (C : RHV6Fresh.OffCarrier) {x K θ : ℝ} (hx : 1 < x)
    (hceil : ‖RHV6Fresh.smoothedRemainder x‖ ≤ K * x ^ θ) :
    mirrorWeight C * x ^ (1 / 2 + C.radialShift) - K * x ^ θ ≤
      ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember C.zero) x‖ := by
  have h : nontrivialZeroResidueTerm x (mirrorIndex C) =
      RHV6Fresh.smoothedRemainder x - RHV6Fresh.othersSum (RHV6Fresh.mirrorMember C.zero) x :=
    RHV6Fresh.imposed_contribution_eq (RHV6Fresh.mirrorMember C.zero) hx
  have h1 := mirror_term_norm C (lt_trans zero_lt_one hx)
  have h2 := norm_sub_le (RHV6Fresh.smoothedRemainder x)
    (RHV6Fresh.othersSum (RHV6Fresh.mirrorMember C.zero) x)
  rw [← h] at h2
  linarith

/-- **N3.** -/
theorem others_at_meetings_under_ceiling (C : RHV6Fresh.OffCarrier) :
    ∃ K : ℝ, ∀ x : ℝ, 1 < x →
      mirrorWeight C * x ^ (1 / 2 + C.radialShift) - K * x ^ (1 / 2 + C.radialShift / 2) ≤
        ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember C.zero) x‖ := by
  obtain ⟨K, hK⟩ := own_ceiling (C.radialShift / 2) (by linarith [C.radialShift_pos])
  exact ⟨K, fun x hx => others_ge_amplitude_sub_ceiling C hx (hK x hx)⟩

theorem others_at_sharedPrime_under_ceiling (C : RHV6Fresh.OffCarrier) :
    ∃ K : ℝ, mirrorWeight C * sharedPrime C ^ (1 / 2 + C.radialShift) -
        K * sharedPrime C ^ (1 / 2 + C.radialShift / 2) ≤
      ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember C.zero) (sharedPrime C)‖ := by
  obtain ⟨K, hK⟩ := others_at_meetings_under_ceiling C
  exact ⟨K, hK _ (one_lt_sharedPrime C)⟩

/-- **N4.** -/
theorem others_ge_half_amplitude (C : RHV6Fresh.OffCarrier) :
    ∃ K : ℝ, ∀ x : ℝ, 1 < x → 2 * K ≤ mirrorWeight C * x ^ (C.radialShift / 2) →
      mirrorWeight C / 2 * x ^ (1 / 2 + C.radialShift) ≤
        ‖RHV6Fresh.othersSum (RHV6Fresh.mirrorMember C.zero) x‖ := by
  obtain ⟨K, hK⟩ := others_at_meetings_under_ceiling C
  refine ⟨K, fun x hx h2K => ?_⟩
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have h3 := hK x hx
  have hsplit : x ^ (1 / 2 + C.radialShift) =
      x ^ (1 / 2 + C.radialShift / 2) * x ^ (C.radialShift / 2) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have ha : 0 ≤ x ^ (1 / 2 + C.radialShift / 2) := Real.rpow_nonneg hx0.le _
  have key : 0 ≤ x ^ (1 / 2 + C.radialShift / 2) *
      (mirrorWeight C * x ^ (C.radialShift / 2) - 2 * K) :=
    mul_nonneg ha (sub_nonneg.2 h2K)
  rw [hsplit] at h3 ⊢
  nlinarith [key, h3]

/-- **N5.** -/
theorem phase_in_window {T φ t : ℝ} (hT : 0 < T) (hlen : 2 * Real.pi ≤ T * (t ^ 2 - t)) :
    ∃ u ∈ Set.Icc t (t ^ 2), Real.cos (T * u - φ) = 1 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌈(T * t - φ) / (2 * Real.pi)⌉ with hk
  have h1 : (T * t - φ) / (2 * Real.pi) ≤ (k : ℝ) := Int.le_ceil _
  have h2 : (k : ℝ) < (T * t - φ) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
  have h1' : T * t - φ ≤ (k : ℝ) * (2 * Real.pi) := by
    have := (div_le_iff₀ hpi).1 h1
    linarith
  have h2' : (k : ℝ) * (2 * Real.pi) < T * t - φ + 2 * Real.pi := by
    have h2a : (k : ℝ) - 1 < (T * t - φ) / (2 * Real.pi) := by linarith
    have := (lt_div_iff₀ hpi).1 h2a
    nlinarith
  refine ⟨(φ + (k : ℝ) * (2 * Real.pi)) / T, ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ hT]; nlinarith
  · rw [div_le_iff₀ hT]; nlinarith
  · have : T * ((φ + (k : ℝ) * (2 * Real.pi)) / T) - φ = (k : ℝ) * (2 * Real.pi) := by
      field_simp; ring
    rw [this]
    exact Real.cos_int_mul_two_pi k

theorem mirror_phase_in_alpoge_window (C : RHV6Fresh.OffCarrier) (φ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ u ∈ Set.Icc (alpogeT n) (alpogeT n ^ 2),
      Real.cos (rZeroHeight (RHV6Fresh.mirrorMember C.zero).1 * u - φ) = 1 := by
  have hT : 0 < rZeroHeight (RHV6Fresh.mirrorMember C.zero).1 := (RHV6Fresh.mirrorMember C.zero).2
  filter_upwards [alpogeT_tendsto.eventually_ge_atTop
    (max 2 (2 * Real.pi / rZeroHeight (RHV6Fresh.mirrorMember C.zero).1))] with n hn
  have h2 : 2 ≤ alpogeT n := le_trans (le_max_left _ _) hn
  have h3 : 2 * Real.pi / rZeroHeight (RHV6Fresh.mirrorMember C.zero).1 ≤ alpogeT n :=
    le_trans (le_max_right _ _) hn
  have h4 : 2 * Real.pi ≤ alpogeT n * rZeroHeight (RHV6Fresh.mirrorMember C.zero).1 :=
    (div_le_iff₀ hT).1 h3
  refine phase_in_window hT ?_
  nlinarith [mul_nonneg hT.le (by nlinarith : 0 ≤ alpogeT n ^ 2 - 2 * alpogeT n)]

end RHClosure

assert_avoids RHClosure.mirror_term_norm_at_sharedPrime : New.grh riemannHypothesis
assert_avoids RHClosure.others_ge_amplitude_sub_ceiling : New.grh riemannHypothesis
assert_avoids RHClosure.mirror_phase_in_alpoge_window : New.grh riemannHypothesis
#print axioms RHClosure.mirror_term_norm_at_sharedPrime
#print axioms RHClosure.others_ge_amplitude_sub_ceiling
#print axioms RHClosure.others_at_sharedPrime_under_ceiling
#print axioms RHClosure.others_ge_half_amplitude
#print axioms RHClosure.mirror_phase_in_alpoge_window
