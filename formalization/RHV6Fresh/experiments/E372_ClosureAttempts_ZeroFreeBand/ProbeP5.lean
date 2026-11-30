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

theorem probeP5 (hNot : ¬ RiemannHypothesis) : False := by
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
  -- P5 : synchronisation + bande. Contribution imposée de la rupture et du miroir : modules exacts.
  have hBreakNorm : ∀ x : ℝ, 1 < x → ‖nontrivialZeroResidueTerm x (memberIndex (canonicalMember n))‖ =
      (zetaZeroMultiplicity (zeroPoint (canonicalMember n)) : ℝ) *
        (x ^ rZeroRadialPosition (canonicalMember n).1 / ‖zeroPoint (canonicalMember n)‖ / ‖zeroPoint (canonicalMember n) + 1‖) := by
    intro x hx; rw [residueTerm_norm, zeroTerm_norm (by linarith)]
  have hMirrorNorm : ∀ x : ℝ, 1 < x → ‖nontrivialZeroResidueTerm x (memberIndex (mirrorMember (canonicalMember n)))‖ =
      (zetaZeroMultiplicity (zeroPoint (mirrorMember (canonicalMember n))) : ℝ) *
        (x ^ (1 - rZeroRadialPosition (canonicalMember n).1) / ‖zeroPoint (mirrorMember (canonicalMember n))‖ /
          ‖zeroPoint (mirrorMember (canonicalMember n)) + 1‖) := by
    intro x hx; rw [residueTerm_norm, mirror_zeroTerm_norm (by linarith)]
  -- Les deux contributions imposées par le reste (hImposedBreak, hImposedNext pour le suivant ; ici le miroir) :
  have hImposedMirror := fun {x : ℝ} (hx : 1 < x) => imposed_contribution_eq (mirrorMember (canonicalMember n)) hx
  -- Acquis sur le reste : exposant 1 seulement.
  obtain ⟨C1, hlin⟩ := smoothedRemainder_linear_growth
  -- La contradiction exigerait : le reste des premiers de croissance < x^{1−β_n}, où 1−β_n ∈ ]1/2, 1 − A/log⁹T[ (hb3, hb4).
  suffices hGrow : ∃ θ C : ℝ, θ < 1 - rZeroRadialPosition (canonicalMember n).1 ∧
      ∀ x : ℝ, 1 < x → ‖smoothedRemainder x‖ ≤ C * x ^ θ by
    obtain ⟨θ, C, hθ, hC⟩ := hGrow
    have := radial_le_of_remainder_growth hC (mirrorMember (canonicalMember n))
    rw [mirrorMember_radial] at this
    linarith
  skip

end RHV6Fresh
