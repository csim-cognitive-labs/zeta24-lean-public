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

open RHV6Fresh.AstraGrammarG4 in
/-- Instance de la borne G4 sur les premiers `p_2 < p_3 < …` (rang ≥ 2 dans `Nat.nth Nat.Prime`) sous `N` :
l'orientation pondérée par `log p (N − p)` est `≤ N log N` pour toute suite de signes `±1`. -/
theorem g4_on_primes (N : ℕ) (s : ℕ → ℝ) (hs : ∀ i, |s i| = 1) (hn : 1 ≤ Nat.count Nat.Prime N - 2) :
    |∑ i ∈ Finset.range (Nat.count Nat.Prime N - 2),
        ((s i - s (i + 1)) / 2) * massWeight (N : ℝ) ((Nat.nth Nat.Prime (i + 2) : ℕ) : ℝ)| ≤ (N : ℝ) * Real.log (N : ℝ) := by
  apply weighted_orientation_log_mul_sub_bound hn s hs (fun i => ((Nat.nth Nat.Prime (i + 2) : ℕ) : ℝ))
  · intro i _
    have := (Nat.prime_nth_prime (i + 2)).two_le
    exact_mod_cast (by omega : 1 ≤ Nat.nth Nat.Prime (i + 2))
  · intro i hi
    have h : Nat.nth Nat.Prime (i + 2) < N := Nat.nth_lt_of_lt_count (by omega)
    exact_mod_cast h.le
  · intro i _
    exact_mod_cast Nat.nth_strictMono Nat.infinite_setOf_prime (by omega : i + 2 < i + 1 + 2)

theorem probeP4 (hNot : ¬ RiemannHypothesis) : False := by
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
  -- P4 : G4 + blocs. Acquis : exposant 1+1 (θ = 1) sur primePart, par les quatre transitions.
  have hAcq : ∀ N : ℕ, 2 ≤ N → |primePart N - (N : ℝ) ^ 2 / 2| ≤ (Real.log 4 + 5 + 2 * Real.log 3) * (N : ℝ) ^ (1 + (1 : ℝ)) :=
    prime_blocks_of_transition_bounds (θ := 1) (C := Real.log 4 + 5) (by norm_num) (fun N _ =>
      ⟨transitions_upper_acquired N, (transitions_lower_acquired N).trans (by
        have : (0:ℝ) ≤ (N : ℝ) ^ (1 + (1 : ℝ)) := by positivity
        have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Real.log 4 + 5 - 1 / 2) this])⟩)
  -- G4 : partie ANTISYMÉTRIQUE (transitions 1→5 moins 5→1 ; signes ±1 arbitraires) en N log N = exposant 1+ε.
  have hG4 := g4_on_primes
  -- Fermeture par les blocs : il faut θ < 1 − β_n sur primePart (signe symétrique, total des quatre transitions).
  refine mirror_closes_of_prime_blocks (canonicalMember n) hLow ?_
  skip

end RHV6Fresh
