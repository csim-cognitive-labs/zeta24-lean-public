/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26COPrimeHarmonicBoundaryReduction

/-!
# Tour 10CV / Round 26-CP — exact prime-channel pole isolation

This file performs only an exact continuation/rewrite of objects already compiled in CO.
The prime-power correction `primePowerCorrectionMellin`, which is the Mellin transform of the
existing `thetaPsiPrimePowerCorrection = psi - theta`, is analytic on `Re(s) > 1/2`.
Consequently subtracting `s * primePowerCorrectionMellin s` from `-ζ'/ζ` cannot remove the
simple pole carried by any hypothetical zeta zero in that open half-plane.

No right-half zero exclusion, RH statement, sector holomorphy, boundary vanishing, or growth
hypothesis is assumed here.
-/

open Complex Set Filter
open scoped Topology

noncomputable section

namespace RhGap

/-- Exact continuation of the prime-only channel obtained by removing the already compiled
prime-power correction from `-ζ'/ζ`.  This introduces no free observable: it is definitionally
an exact subtraction of two existing analytic/meromorphic objects. -/
noncomputable def primeGrammarChannelContinuation (s : ℂ) : ℂ :=
  negLogDerivRiemannZeta s - s * primePowerCorrectionMellin s

/-- Definitional expansion, recorded to prevent this continuation from being treated as an
independent input. -/
theorem primeGrammarChannelContinuation_eq (s : ℂ) :
    primeGrammarChannelContinuation s
      = negLogDerivRiemannZeta s - s * primePowerCorrectionMellin s := rfl

/-- The removed prime-power term is analytic at every point of `Re(s) > 1/2`. -/
theorem analyticAt_primePowerCorrectionTerm
    {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    AnalyticAt ℂ (fun z : ℂ => z * primePowerCorrectionMellin z) s := by
  exact analyticAt_id.mul (analyticAt_primePowerCorrectionMellin (s := s) hs)

/-- The exact prime-channel continuation is meromorphic at every point of the open right
half-plane. -/
theorem meromorphicAt_primeGrammarChannelContinuation
    {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    MeromorphicAt primeGrammarChannelContinuation s := by
  have hmain : MeromorphicAt (fun z : ℂ => -logDeriv riemannZeta z) s :=
    meromorphicAt_neg_logDeriv_riemannZeta s
  have hcorr : MeromorphicAt (fun z : ℂ => z * primePowerCorrectionMellin z) s :=
    (analyticAt_primePowerCorrectionTerm (s := s) hs).meromorphicAt
  change MeromorphicAt
    ((fun z : ℂ => -logDeriv riemannZeta z)
      - fun z : ℂ => z * primePowerCorrectionMellin z) s
  exact hmain.sub hcorr

/-- **Pole-carriage theorem.** At every zeta zero with `Re(ρ) > 1/2`, the exact prime-channel
continuation has meromorphic order `-1`: the analytic prime-power correction cannot cancel the
simple pole of `-ζ'/ζ`.

This theorem identifies where a hypothetical right-half defect must live; it does NOT assert
that no such zero exists. -/
theorem meromorphicOrderAt_primeGrammarChannelContinuation_zero
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hre : (1 : ℝ) / 2 < ρ.re) :
    meromorphicOrderAt primeGrammarChannelContinuation ρ
      = ((-1 : ℤ) : WithTop ℤ) := by
  have hcorrAna : AnalyticAt ℂ (fun z : ℂ => z * primePowerCorrectionMellin z) ρ :=
    analyticAt_primePowerCorrectionTerm (s := ρ) hre
  have hcorrNegMero :
      MeromorphicAt (fun z : ℂ => -(z * primePowerCorrectionMellin z)) ρ :=
    hcorrAna.neg.meromorphicAt
  have hcorrNonneg :
      0 ≤ meromorphicOrderAt (fun z : ℂ => -(z * primePowerCorrectionMellin z)) ρ :=
    hcorrAna.neg.meromorphicOrderAt_nonneg
  have hnegOneLtZero : ((-1 : ℤ) : WithTop ℤ) < 0 := by
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hmainOrder :
      meromorphicOrderAt (fun z : ℂ => -logDeriv riemannZeta z) ρ
        = ((-1 : ℤ) : WithTop ℤ) :=
    meromorphicOrderAt_neg_logDeriv_riemannZeta_zero hρ
  have hlt :
      meromorphicOrderAt (fun z : ℂ => -logDeriv riemannZeta z) ρ
        < meromorphicOrderAt (fun z : ℂ => -(z * primePowerCorrectionMellin z)) ρ := by
    rw [hmainOrder]
    exact lt_of_lt_of_le hnegOneLtZero hcorrNonneg
  have horder :=
    meromorphicOrderAt_add_eq_left_of_lt
      (f₁ := fun z : ℂ => -logDeriv riemannZeta z)
      (f₂ := fun z : ℂ => -(z * primePowerCorrectionMellin z))
      hcorrNegMero hlt
  change meromorphicOrderAt
      ((fun z : ℂ => -logDeriv riemannZeta z)
        + fun z : ℂ => -(z * primePowerCorrectionMellin z)) ρ
    = ((-1 : ℤ) : WithTop ℤ)
  simpa [hmainOrder] using horder

end RhGap

#check RhGap.primeGrammarChannelContinuation
#check RhGap.analyticAt_primePowerCorrectionTerm
#check RhGap.meromorphicAt_primeGrammarChannelContinuation
#check RhGap.meromorphicOrderAt_primeGrammarChannelContinuation_zero

#print axioms RhGap.analyticAt_primePowerCorrectionTerm
#print axioms RhGap.meromorphicAt_primeGrammarChannelContinuation
#print axioms RhGap.meromorphicOrderAt_primeGrammarChannelContinuation_zero
