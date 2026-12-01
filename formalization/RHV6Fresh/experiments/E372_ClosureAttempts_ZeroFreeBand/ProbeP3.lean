/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.OnRegimeStabilityPackage
import RHV6Fresh.Terminal.ZeroFreeRegionBand
import RHV6Fresh.Terminal.CascadeContinuation
import RHV6Fresh.Terminal.AuthenticPassageProfile
import RHV6Fresh.Terminal.HorizontalExclusion
import RHV6Fresh.Terminal.InterlacingLink
import RHV6Fresh.Terminal.GeneratedFrequency
import RHV6Fresh.Terminal.LocalPrimeGapSynchronization
import RHV6Fresh.Terminal.FiniteRadialRigidity
import RHV6Fresh.Terminal.ArithmeticReading
import RHV6Fresh.Terminal.RemainderRepresentation
import RHV6Fresh.Terminal.PrimeTransitionDecomposition
import RHV6Fresh.Terminal.CountingDeficit
import RHV6Fresh.Terminal.OnLineBetaEqPrevious
import RHV6Fresh.Terminal.GrammarWeightedG4
import RHV6Fresh.Terminal.GrammarDwellDecomposition
import RHV6Fresh.Terminal.ArrivalFiberHypotheses
import RHV6Fresh.Terminal.RemainderExponent
import RHV6Fresh.Terminal.AnchorStructure
import RHV6Fresh.Terminal.BoxCountHeight
import RHV6Fresh.Terminal.ZetaBox.Final
import RHV6Fresh.Terminal.ZetaBox22.Final
import RHV6Fresh.Terminal.ZetaBox28.Final

namespace RHV6Fresh
open RHV3Lean Complex

/-- Ancre reconstruite (copie de la preuve de `low_member_above_28` pour N(15)=1), sans l'ouvert du build. -/
theorem probe_anchor : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2 := by
  obtain ⟨hZ₁₀, hZ₂₀, hW₁₀, hW₂₀⟩ := ZB.Cert.zeta_box_certificate
  have h15 : upperCountWithMultiplicity 15 = 1 :=
    upperCount_of_zeta_boxes (σ₀ := 1 / 4) (t₁ := 1) (T₀ := 15) (T := 15) (K := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hZ₁₀ hZ₂₀ hW₁₀ hW₂₀ hZ₁₀ hZ₂₀
      (by rw [hW₁₀]; norm_num) hW₂₀
  exact anchor_of_count_one h15

-- Contexte commun (copie mot pour mot des premières lignes de authentic_engaged_cascade_forbids_insertion).

open RHV6Fresh.FiniteRadialRigidity

/-- Famille `{rupture, miroir}` : coefficient, exposant, fréquence (après normalisation par `x^{1/2}`, `u = log x`). -/
noncomputable def pairCoeff (z : TrueZero) : ℂ :=
  -(zetaZeroMultiplicity (zeroPoint z) : ℂ) / (zeroPoint z * (zeroPoint z + 1))

theorem pairCoeff_ne_zero (z : TrueZero) : pairCoeff z ≠ 0 := by
  unfold pairCoeff
  have hm : (zetaZeroMultiplicity (zeroPoint z) : ℂ) ≠ 0 := by
    have : 0 < zetaZeroMultiplicity (zeroPoint z) := by
      first | exact zetaZeroMultiplicity_pos z.1.2.1 | exact zetaZeroMultiplicity_pos z.1.2
    exact_mod_cast this.ne'
  exact div_ne_zero (neg_ne_zero.mpr hm) (mul_ne_zero (zeroPoint_ne_zero z) (zeroPoint_add_one_ne_zero z))

theorem residueTerm_exp (z : TrueZero) (u : ℝ) :
    nontrivialZeroResidueTerm (Real.exp u) (memberIndex z) * Complex.exp (-(u / 2 : ℝ)) =
      pairCoeff z * Complex.exp ((((rZeroRadialPosition z.1 - 1 / 2 : ℝ) : ℂ) + (rZeroHeight z.1 : ℂ) * Complex.I) * u) := by
  rw [residueTerm_eq_zeroTerm]
  unfold zeroTerm pairCoeff
  have hx : ((Real.exp u : ℝ) : ℂ) ^ zeroPoint z = Complex.exp (zeroPoint z * u) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'), ← Complex.ofReal_log (Real.exp_pos u).le,
      Real.log_exp]
    ring_nf
  rw [hx]
  have hρ : zeroPoint z = ((rZeroRadialPosition z.1 : ℝ) : ℂ) + (rZeroHeight z.1 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [zeroPoint_re, zeroPoint_im]
  have h1 : Complex.exp (zeroPoint z * u) * Complex.exp (-(u / 2 : ℝ)) =
      Complex.exp ((((rZeroRadialPosition z.1 - 1 / 2 : ℝ) : ℂ) + (rZeroHeight z.1 : ℂ) * Complex.I) * u) := by
    rw [← Complex.exp_add]; congr 1; rw [hρ]; push_cast; ring
  have hne : zeroPoint z + 1 ≠ 0 := zeroPoint_add_one_ne_zero z
  have hne' : zeroPoint z ≠ 0 := zeroPoint_ne_zero z
  calc _ = (-(zetaZeroMultiplicity (zeroPoint z) : ℂ) / (zeroPoint z * (zeroPoint z + 1))) *
        (Complex.exp (zeroPoint z * u) * Complex.exp (-(u / 2 : ℝ))) := by field_simp
    _ = _ := by rw [h1]

theorem probeP3 (hNot : ¬ RiemannHypothesis) : False := by
  obtain ⟨n, hLow, hHist⟩ := exists_first_regime_break hNot
  obtain ⟨_hn1, _hE0, _hOn0, hLater, hV0, _hHistW, _⟩ :=
    first_regime_break_profile probe_anchor hLow hHist
  have hJ : (canonicalPassage (n - 1)).zLaterMember = (canonicalPassage n).zEarlierMember := hLater
  have hβ : rZeroRadialPosition (canonicalPassage (n - 1)).zLaterMember < 1 / 2 := hLater ▸ hLow
  have hEq : 0 < rZeroHeight (canonicalPassage n).zEarlierMember := (canonicalMember n).2
  have hLq : 0 < rZeroHeight (canonicalPassage n).zLaterMember := (canonicalMember (n + 1)).2
  have hFreeze := low_arrival_freezes_cascade hJ hV0 hβ hEq hLq
  have hStepReading := interlacing_frequency_reading ⟨(canonicalPassage n).zEarlierMember, hEq⟩
    ⟨(canonicalPassage n).zLaterMember, hLq⟩ 0
  have hMirror := mirror_contacts_never_coincide (z := canonicalMember n) hLow
  have hImposedBreak := fun {x : ℝ} (hx : 1 < x) => imposed_contribution_eq (canonicalMember n) hx
  have hImposedNext := fun {x : ℝ} (hx : 1 < x) => imposed_contribution_eq (canonicalMember (n + 1)) hx
  have hGapSync := localSynchronization
  have hT3 : 3 < rZeroHeight (canonicalMember n).1 := by
    have := low_member_above_28 (canonicalMember n) hLow; linarith
  have hBand := low_member_band_of_height (canonicalMember n) hT3 hLow
  have hProfile := off_disturbance_profile (canonicalMember n) hLow (canonicalPassage (n - 1)) hLater hV0
  have hFrozen : interlacingOffset ⟨(canonicalPassage n).zEarlierMember, hEq⟩ ⟨(canonicalPassage n).zLaterMember, hLq⟩ (0 + 1) =
      interlacingOffset ⟨(canonicalPassage n).zEarlierMember, hEq⟩ ⟨(canonicalPassage n).zLaterMember, hLq⟩ 0 := hFreeze.2 0
  rcases hBand with ⟨A, hA, hA2, hb1, hb2, hb3, hb4⟩
  -- P3 : rigidité finie. Famille {rupture, miroir} (Fin 2), exposants α = β − 1/2 et 1/2 − β_n, même fréquence T.
  have hne : rZeroRadialPosition (canonicalMember n).1 ≠ 1 - rZeroRadialPosition (canonicalMember n).1 := by
    intro h; linarith
  let zs : Fin 2 → TrueZero := ![canonicalMember n, mirrorMember (canonicalMember n)]
  let c : Fin 2 → ℂ := fun j => pairCoeff (zs j)
  let α : Fin 2 → ℝ := fun j => rZeroRadialPosition (zs j).1 - 1 / 2
  let T : Fin 2 → ℝ := fun j => rZeroHeight (zs j).1
  have hdist : ∀ j k, α j = α k → T j = T k → j = k := by
    intro j k hα hT
    fin_cases j <;> fin_cases k <;> first | rfl | (exfalso; simp [α, zs, mirrorMember_radial] at hα; linarith)
  have hc : ∀ j, c j ≠ 0 := fun j => pairCoeff_ne_zero _
  -- CONSÉQUENCE DÉMONTRÉE de la rigidité finie : la somme normalisée de la paire n'est PAS bornée sur u ≥ 0.
  have hPairUnbounded : ¬ ∃ B, ∀ u : ℝ, 0 ≤ u → ‖expSum c α T u‖ ≤ B := by
    intro hB
    have := finite_exponential_sum_bounded_imp_nonpos c α T hdist hc hB 1
    simp [α, zs, mirrorMember_radial] at this
    linarith
  -- Pour en tirer le but il faut la BORNE de la paire : ‖paire(x)‖ ≤ B √x, avec paire = R − (autres vrais zéros) et R ≤ C x seulement.
  obtain ⟨C, hlin⟩ := smoothedRemainder_linear_growth
  suffices hPair : ∃ B : ℝ, ∀ x : ℝ, 1 ≤ x → ‖nontrivialZeroResidueTerm x (memberIndex (canonicalMember n)) +
      nontrivialZeroResidueTerm x (memberIndex (mirrorMember (canonicalMember n)))‖ ≤ B * Real.sqrt x by
    obtain ⟨B, hB⟩ := hPair
    apply hPairUnbounded
    refine ⟨B, fun u hu => ?_⟩
    have hx : 1 ≤ Real.exp u := Real.one_le_exp hu
    have h := hB (Real.exp u) hx
    have hsq : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
      rw [show Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) by rw [← Real.exp_add]; ring_nf]
      exact Real.sqrt_mul_self (Real.exp_pos _).le
    have hsum : expSum c α T u = (nontrivialZeroResidueTerm (Real.exp u) (memberIndex (canonicalMember n)) +
        nontrivialZeroResidueTerm (Real.exp u) (memberIndex (mirrorMember (canonicalMember n)))) *
        Complex.exp (-(u / 2 : ℝ)) := by
      have h0 := residueTerm_exp (canonicalMember n) u
      have h1 := residueTerm_exp (mirrorMember (canonicalMember n)) u
      unfold expSum
      rw [Fin.sum_univ_two]
      show pairCoeff (canonicalMember n) * Complex.exp ((((rZeroRadialPosition (canonicalMember n).1 - 1 / 2 : ℝ) : ℂ) + (rZeroHeight (canonicalMember n).1 : ℂ) * Complex.I) * u) + pairCoeff (mirrorMember (canonicalMember n)) * Complex.exp ((((rZeroRadialPosition (mirrorMember (canonicalMember n)).1 - 1 / 2 : ℝ) : ℂ) + (rZeroHeight (mirrorMember (canonicalMember n)).1 : ℂ) * Complex.I) * u) = _
      linear_combination (-1 : ℂ) * h0 + (-1 : ℂ) * h1
    rw [hsum, norm_mul, Complex.norm_exp]
    have : (-(u / 2 : ℝ) : ℂ).re = -(u / 2) := by simp
    simp only [Complex.ofReal_neg, Complex.neg_re, Complex.ofReal_re] at *
    rw [hsq] at h
    calc _ ≤ B * Real.exp (u / 2) * Real.exp (-(u / 2)) := by
          gcongr
      _ = B := by rw [mul_assoc, ← Real.exp_add]; simp
  skip

end RHV6Fresh
