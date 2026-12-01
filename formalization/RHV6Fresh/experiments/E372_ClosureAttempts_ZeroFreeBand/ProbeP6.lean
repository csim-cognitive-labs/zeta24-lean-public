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

theorem probeP6 (hNot : ¬ RiemannHypothesis) : False := by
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
  -- P6 : mots de régime autour de la fibre (V · H · … · H · V). Règles de jonction compilées :
  --   VV ⟹ β = 1/2 (junction_vertical_vertical), VH ⟹ β < 1/2, HV ⟹ β > 1/2, sortie : 1/2 ≤ β_e (passage_exit_radial_ge_half).
  have hEntry : ∃ p q : TZeroPassage, p.zLaterMember = q.zEarlierMember ∧ VerticalPassage p ∧ HorizontalPassage q :=
    ⟨canonicalPassage (n - 1), canonicalPassage n, hJ, hV0, hFreeze.1⟩
  have hDiag := regime_entry_diagonal hJ hV0 hFreeze.1
  -- la rupture n'est jamais suivie d'un pas vertical (junction_vertical_vertical contredirait hLow) :
  have hNoVV : ∀ q : TZeroPassage, q.zEarlierMember = (canonicalMember n).1 → ¬ VerticalPassage q := by
    intro q hq hVq
    have := junction_vertical_vertical (p := canonicalPassage (n - 1)) (q := q) (hLater.trans hq.symm) hV0 hVq
    rw [hLater] at this; linarith
  -- sortie de fibre (seul mode de reprise) : tout pas vertical depuis la hauteur de la rupture part de β > 1/2 et arrive à β ≤ 1/2.
  have hResume := fun (q : TZeroPassage) (hH : rZeroHeight q.zEarlierMember = rZeroHeight (canonicalMember n).1)
      (hV : VerticalPassage q) => cascade_resumes_after_fiber (canonicalMember n) hLow q hH hV
  -- Équivalence de caractérisation : l'existence d'un VH ⟺ ¬RH (riemannHypothesis_iff_no_regimeEntry) : l'instance ne contredit rien.
  have hCharac := riemannHypothesis_iff_no_regimeEntry
  -- Aucun théorème compilé n'interdit un départ vertical depuis β > 1/2 : passage_exit_radial_ge_half n'impose que 1/2 ≤ β_e,
  -- junction_horizontal_vertical IMPOSE β > 1/2 à la jonction H·V.
  skip

end RHV6Fresh
