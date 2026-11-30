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

/-- Contexte commun (copie mot pour mot des premières lignes de `authentic_engaged_cascade_forbids_insertion`). -/
theorem probeP1 (hNot : ¬ RiemannHypothesis) : False := by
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
  -- P1 : calcul explicite de δ_0 du pas gelé et confrontation à la bande.
  have hHor : rZeroHeight (canonicalPassage n).zEarlierMember = rZeroHeight (canonicalPassage n).zLaterMember := hFreeze.1
  have hEmem : (canonicalPassage n).zEarlierMember = (canonicalMember n).1 := hJ.symm.trans hLater
  have hδ := interlacingOffset_eq ⟨(canonicalPassage n).zEarlierMember, hEq⟩ ⟨(canonicalPassage n).zLaterMember, hLq⟩ 0
  have hT : 0 < rZeroHeight (canonicalPassage n).zEarlierMember := hEq
  -- formule exacte : δ_0 = (arctan(T/β_s) − arctan(T/β_n)) / T
  have hδ0 : interlacingOffset ⟨(canonicalPassage n).zEarlierMember, hEq⟩ ⟨(canonicalPassage n).zLaterMember, hLq⟩ 0 =
      (Real.arctan (rZeroHeight (canonicalPassage n).zEarlierMember / rZeroRadialPosition (canonicalPassage n).zLaterMember)
        - Real.arctan (rZeroHeight (canonicalPassage n).zEarlierMember / rZeroRadialPosition (canonicalPassage n).zEarlierMember))
        / rZeroHeight (canonicalPassage n).zEarlierMember := by
    rw [hδ]
    simp only [memberPhase, Int.cast_zero, zero_mul, add_zero]
    rw [← hHor]
    ring
  -- ordre de la fibre : β_n < β_s (même hauteur, s suit l)
  have hLex := (thm_zeroMemberPrecedes_iff_height_radial_lex _ _).mp (canonicalPassage n).hConsecutive.1
  have hrad : rZeroRadialPosition (canonicalPassage n).zEarlierMember < rZeroRadialPosition (canonicalPassage n).zLaterMember := by
    rcases hLex with h | ⟨_, h⟩
    · exact absurd h (by rw [hHor]; exact lt_irrefl _)
    · exact h
  rcases hBand with ⟨A, hA, hA2, hb1, hb2, hb3, hb4⟩
  have hlog1 : 1 < Real.log (rZeroHeight (canonicalMember n).1) := by
    have h3 : (3:ℝ) < rZeroHeight (canonicalMember n).1 := hT3
    have h := Real.log_lt_log (by norm_num) h3
    have h1 : (1:ℝ) < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by positivity) (by have := Real.exp_one_lt_d9; linarith)
    linarith
  have hβn : 0 < rZeroRadialPosition (canonicalPassage n).zEarlierMember := by
    rw [hEmem]
    have hp : 0 < Real.log (rZeroHeight (canonicalMember n).1) ^ 9 := pow_pos (by linarith) 9
    exact lt_trans (div_pos hA hp) hb1
  -- δ_0 < 0 : la rupture est entrée STRICTEMENT avant son successeur de fibre
  have hδneg : interlacingOffset ⟨(canonicalPassage n).zEarlierMember, hEq⟩ ⟨(canonicalPassage n).zLaterMember, hLq⟩ 0 < 0 := by
    rw [hδ0]
    apply div_neg_of_neg_of_pos _ hT
    have : rZeroHeight (canonicalPassage n).zEarlierMember / rZeroRadialPosition (canonicalPassage n).zEarlierMember
        > rZeroHeight (canonicalPassage n).zEarlierMember / rZeroRadialPosition (canonicalPassage n).zLaterMember :=
      div_lt_div_of_pos_left hT hβn hrad
    have := Real.arctan_strictMono this
    linarith
  -- δ_0 > −π/(2T)
  have hδlow : -(Real.pi / 2) / rZeroHeight (canonicalPassage n).zEarlierMember <
      interlacingOffset ⟨(canonicalPassage n).zEarlierMember, hEq⟩ ⟨(canonicalPassage n).zLaterMember, hLq⟩ 0 := by
    rw [hδ0]
    apply div_lt_div_of_pos_right _ hT
    have h1 := Real.arctan_lt_pi_div_two (rZeroHeight (canonicalPassage n).zEarlierMember / rZeroRadialPosition (canonicalPassage n).zEarlierMember)
    have h2 : 0 < Real.arctan (rZeroHeight (canonicalPassage n).zEarlierMember / rZeroRadialPosition (canonicalPassage n).zLaterMember) :=
      Real.arctan_pos.mpr (div_pos hT (hβn.trans hrad))
    linarith
  -- La bande borne β_n, hb1..hb4 ; elle fixe δ_0 dans ]−π/(2T), 0[ — signe et taille compatibles avec hFrozen (δ_1 = δ_0).
  skip

end RHV6Fresh
