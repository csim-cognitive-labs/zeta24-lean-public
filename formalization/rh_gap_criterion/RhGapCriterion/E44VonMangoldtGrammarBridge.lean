/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZeroPrimeTerminalReconstruction
import RhGapCriterion.TransformDecomposition
import RhGapCriterion.Round26B4ConstellationRefinementTable
import RhGapCriterion.Round27KMixedRowColumnCurl

/-!
# E44 × Chebyshev/Von Mangoldt × prime-gap grammar bridge

This module contains only nonterminal exact objects needed by the current research spine:

* the eliminated E44 contact law and its critical defect;
* the radial defect written directly in `beta`;
* exact recovery of `Delta psi` on arbitrary real cell boundaries from the canonical zero channel;
* wrappers exposing the already-proved zero -> prime-position -> prime-gap reconstruction;
* a typed joint state carrying one true zero, one canonical prime edge, its gap/grammar letter,
  one E44 stage/cell, and the individual zero x prime-edge contribution.

It does NOT assume a mirror compatibility law and does NOT claim RH.
-/

open Real Complex Finset BigOperators

noncomputable section

namespace RhGap

/-! ## 1. E44 eliminated coordinates -/

/-- Logarithmic cell width. -/
noncomputable def e44Delta (L R : ℝ) : ℝ := Real.log (R / L)

/-- E44 height recovered after eliminating the forward phase. -/
noncomputable def e44RecoveredGamma (L R : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * Real.pi / e44Delta L R

/-- E44 real part recovered from the two contacts and the stage only. -/
noncomputable def e44RecoveredBeta (L R : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * Real.pi /
    (e44Delta L R * Real.tan (Real.pi * Real.log L / e44Delta L R))

/-- Contact-only critical defect. -/
noncomputable def e44CriticalDefect (L R : ℝ) (m : ℕ) : ℝ :=
  e44Delta L R * Real.tan (Real.pi * Real.log L / e44Delta L R)
    - 2 * (m : ℝ) * Real.pi

/-- The same radial defect written directly in the real part. -/
noncomputable def e44RadialDefectFromBeta (m : ℕ) (β : ℝ) : ℝ :=
  (m : ℝ) * Real.pi * (1 / β - 2)

/-- Exact eliminated E44 relation between a contact pair and a proposed real part. -/
def E44EliminatedLaw (L R : ℝ) (m : ℕ) (β : ℝ) : Prop :=
  e44Delta L R * Real.tan (Real.pi * Real.log L / e44Delta L R)
    = (m : ℝ) * Real.pi / β

/-- Under the exact eliminated E44 relation, the contact defect is exactly the radial defect. -/
theorem e44CriticalDefect_eq_radial
    {L R β : ℝ} {m : ℕ}
    (hE44 : E44EliminatedLaw L R m β) :
    e44CriticalDefect L R m = e44RadialDefectFromBeta m β := by
  unfold E44EliminatedLaw at hE44
  unfold e44CriticalDefect e44RadialDefectFromBeta
  rw [hE44]
  ring

/-- The beta-side radial defect vanishes exactly at `1/2`, for a genuine positive stage. -/
theorem e44RadialDefectFromBeta_eq_zero_iff
    {m : ℕ} {β : ℝ} (hm : 1 ≤ m) (hβ : β ≠ 0) :
    e44RadialDefectFromBeta m β = 0 ↔ β = 1 / 2 := by
  unfold e44RadialDefectFromBeta
  have hm0 : (m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hm)
  have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  have hscale : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero hm0 hpi
  constructor
  · intro h
    have hinner : 1 / β - 2 = 0 := by
      exact (mul_eq_zero.mp h).resolve_left hscale
    field_simp [hβ] at hinner
    linarith
  · intro h
    rw [h]
    norm_num

/-- Contact-only criticality readout. No prime-side compatibility is assumed here. -/
theorem e44CriticalDefect_eq_zero_iff
    {L R β : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hβ : β ≠ 0)
    (hE44 : E44EliminatedLaw L R m β) :
    e44CriticalDefect L R m = 0 ↔ β = 1 / 2 := by
  rw [e44CriticalDefect_eq_radial hE44]
  exact e44RadialDefectFromBeta_eq_zero_iff hm hβ

/-- The radial defect divided by the stage is independent of the stage. -/
theorem e44RadialDefectFromBeta_div_stage
    {m : ℕ} {β : ℝ} (hm : 1 ≤ m) :
    e44RadialDefectFromBeta m β / (m : ℝ)
      = Real.pi * (1 / β - 2) := by
  unfold e44RadialDefectFromBeta
  have hm0 : (m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hm)
  field_simp [hm0]

/-- Exact symmetric mirror defect identity. -/
theorem e44RadialDefect_mirror_sum
    (m : ℕ) {β : ℝ} (hβ : β ≠ 0) (hβstar : 1 - β ≠ 0) :
    e44RadialDefectFromBeta m β + e44RadialDefectFromBeta m (1 - β)
      = (m : ℝ) * Real.pi * ((2 * β - 1) ^ 2 / (β * (1 - β))) := by
  unfold e44RadialDefectFromBeta
  field_simp [hβ, hβstar]
  ring

/-! ## 2. Exact Chebyshev/Von Mangoldt cell increment -/

/-- Arithmetic Chebyshev increment on a real cell. -/
noncomputable def e44DeltaPsi (L R : ℝ) : ℝ :=
  Chebyshev.psi R - Chebyshev.psi L

/-- The same increment read through the canonical complete zero channel. -/
noncomputable def e44RecoveredDeltaPsi (L R : ℝ) : ℂ :=
  psiRecoveredFromZeros R - psiRecoveredFromZeros L

/-- Exact identity: the complete zero channel recovers the Chebyshev increment on the cell. -/
theorem e44RecoveredDeltaPsi_eq_deltaPsi
    {L R : ℝ} (hL : 2 ≤ L) (hR : 2 ≤ R) :
    e44RecoveredDeltaPsi L R = (e44DeltaPsi L R : ℂ) := by
  unfold e44RecoveredDeltaPsi e44DeltaPsi
  rw [psiRecoveredFromZeros_eq_psi hR, psiRecoveredFromZeros_eq_psi hL]
  push_cast
  rfl

/-! ## 3. Certified prime positions and gaps -/

/-- Exact prime position reconstructed from the complete zero channel. -/
theorem e44_certified_prime_position (n : ℕ) :
    zerosPrimePosition n = p n :=
  zeros_prime_positions_eq_prime_positions n

/-- Exact outgoing prime gap reconstructed from the complete zero channel. -/
theorem e44_certified_prime_gap (n : ℕ) :
    zerosPrimeGap n = gnat n :=
  zeros_prime_gaps_eq_prime_gaps n

/-- The certified gap is an exact metric lift of its grammar transition. -/
theorem e44_certified_gap_has_grammar_lift
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ k : ℤ,
      (zerosPrimeGap n : ℤ)
        = 6 * k + transitionResidueV2 (p n % 6) (p (n + 1) % 6) := by
  obtain ⟨k, hk⟩ := gap_transition_residue_exists hn
  refine ⟨k, ?_⟩
  rw [e44_certified_prime_gap]
  exact hk

/-! ## 4. Typed joint state -/

/-- One typed nonterminal state carrying every object that must remain aligned. -/
structure E44GrammarArithmeticState where
  zero : {ρ : ℂ // IsNontrivialZetaZero ρ}
  primeIndex : ℕ
  stage : ℕ
  stage_pos : 1 ≤ stage
  L : ℝ
  R : ℝ
  L_pos : 0 < L
  L_lt_R : L < R

namespace E44GrammarArithmeticState

noncomputable def radialDefect (S : E44GrammarArithmeticState) : ℝ :=
  e44CriticalDefect S.L S.R S.stage

noncomputable def recoveredGamma (S : E44GrammarArithmeticState) : ℝ :=
  e44RecoveredGamma S.L S.R S.stage

noncomputable def recoveredBeta (S : E44GrammarArithmeticState) : ℝ :=
  e44RecoveredBeta S.L S.R S.stage

noncomputable def deltaPsi (S : E44GrammarArithmeticState) : ℝ :=
  e44DeltaPsi S.L S.R

noncomputable def certifiedPrime (S : E44GrammarArithmeticState) : ℕ :=
  zerosPrimePosition S.primeIndex

noncomputable def certifiedGap (S : E44GrammarArithmeticState) : ℕ :=
  zerosPrimeGap S.primeIndex

def grammarTransition (S : E44GrammarArithmeticState) : Transform6 :=
  transformOf (p S.primeIndex % 6) (p (S.primeIndex + 1) % 6)

noncomputable def rowContribution (S : E44GrammarArithmeticState) : ℂ :=
  zeroPrimeStepContribution S.zero S.primeIndex 0

/-- The typed state's prime is exactly the canonical prime at the same explicit index. -/
theorem certifiedPrime_eq (S : E44GrammarArithmeticState) :
    S.certifiedPrime = p S.primeIndex :=
  e44_certified_prime_position S.primeIndex

/-- The typed state's gap is exactly the canonical outgoing gap. -/
theorem certifiedGap_eq (S : E44GrammarArithmeticState) :
    S.certifiedGap = gnat S.primeIndex :=
  e44_certified_prime_gap S.primeIndex

/-- Its individual row contribution is on a genuine consecutive-prime column. -/
theorem rowContribution_is_consecutive_prime_step (S : E44GrammarArithmeticState) :
    S.rowContribution
      = nontrivialZeroResidueTerm (p (S.primeIndex + 1)) S.zero
        - nontrivialZeroResidueTerm (p S.primeIndex) S.zero := by
  rfl

/-- For admissible prime indices, the state's certified gap has the exact grammar lift. -/
theorem certifiedGap_has_grammar_lift
    (S : E44GrammarArithmeticState) (hn : 2 ≤ S.primeIndex) :
    ∃ k : ℤ,
      (S.certifiedGap : ℤ)
        = 6 * k + transitionResidueV2
            (p S.primeIndex % 6) (p (S.primeIndex + 1) % 6) :=
  e44_certified_gap_has_grammar_lift hn

/-- Cell Chebyshev increment is exactly recoverable from the complete zero channel once
both boundaries are in the proven domain. -/
theorem recoveredDeltaPsi_exact
    (S : E44GrammarArithmeticState) (hL : 2 ≤ S.L) (hR : 2 ≤ S.R) :
    e44RecoveredDeltaPsi S.L S.R = (S.deltaPsi : ℂ) :=
  e44RecoveredDeltaPsi_eq_deltaPsi hL hR

end E44GrammarArithmeticState

end RhGap

#print axioms RhGap.e44CriticalDefect_eq_radial
#print axioms RhGap.e44RadialDefectFromBeta_eq_zero_iff
#print axioms RhGap.e44CriticalDefect_eq_zero_iff
#print axioms RhGap.e44RadialDefectFromBeta_div_stage
#print axioms RhGap.e44RadialDefect_mirror_sum
#print axioms RhGap.e44RecoveredDeltaPsi_eq_deltaPsi
#print axioms RhGap.e44_certified_prime_position
#print axioms RhGap.e44_certified_prime_gap
#print axioms RhGap.e44_certified_gap_has_grammar_lift
#print axioms RhGap.E44GrammarArithmeticState.rowContribution_is_consecutive_prime_step
#print axioms RhGap.E44GrammarArithmeticState.certifiedGap_has_grammar_lift
#print axioms RhGap.E44GrammarArithmeticState.recoveredDeltaPsi_exact
