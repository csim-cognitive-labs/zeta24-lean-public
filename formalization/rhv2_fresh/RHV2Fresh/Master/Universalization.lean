/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Zeta.CriticalStrip
import RHV2Fresh.Zeta.MirrorSystem

/-!
# RHV2 Fresh — universalization to Mathlib RiemannHypothesis

This module contains no Tower, prime, T1 or T2 hypothesis.  It only transports
an already-proved upper-branch centrality theorem to all non-trivial zeta zeros
and then to Mathlib's `RiemannHypothesis`.
-/

namespace RHV2Fresh

/-- Every Fresh non-trivial strip zero has nonzero height. -/
theorem thm_nonTrivialZetaZero_height_ne_zero
    (zZero : TNonTrivialZetaZero) :
    rZeroHeight zZero ≠ 0 := by
  exact thm_noRealZetaZeroInOpenUnitSegment
    (cNonTrivialZetaZero zZero)
    (lem_nonTrivialZetaZero_hasZeroValue zZero)
    (lem_nonTrivialZetaZero_realPartPositive zZero)
    (lem_nonTrivialZetaZero_realPartLessThanOne zZero)

/-- Centrality on the positive-height branch implies centrality of every Fresh
non-trivial zero, by conjugating negative-height members. -/
theorem allNontrivialZetaZerosOnCriticalLine_of_allUpper
    (hUpper :
      ∀ zZero : TUpperNonTrivialZetaZero,
        rZeroRadialPosition zZero.1 = 1 / 2) :
    ∀ zZero : TNonTrivialZetaZero,
      rZeroRadialPosition zZero = 1 / 2 := by
  intro zZero
  have hHeightNe : rZeroHeight zZero ≠ 0 :=
    thm_nonTrivialZetaZero_height_ne_zero zZero
  rcases lt_or_gt_of_ne hHeightNe with hNegative | hPositive
  · let zConj : TNonTrivialZetaZero :=
      fnConjugateNonTrivialZetaZero zZero
    have hConjPositive : 0 < rZeroHeight zConj := by
      dsimp [zConj]
      rw [lem_typedConjugate_height]
      linarith
    have hConjCentral : rZeroRadialPosition zConj = 1 / 2 :=
      hUpper ⟨zConj, hConjPositive⟩
    dsimp [zConj] at hConjCentral
    simpa using hConjCentral
  · exact hUpper ⟨zZero, hPositive⟩

/-- Exact bridge from Fresh upper-branch centrality to Mathlib's
`RiemannHypothesis`.  The real-segment lemma and strip confinement are already
proved in Fresh, so no analytic premise remains. -/
theorem riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine
    (hUpper :
      ∀ zZero : TUpperNonTrivialZetaZero,
        rZeroRadialPosition zZero.1 = 1 / 2) :
    RiemannHypothesis := by
  intro s hs htriv _hneOne
  let zZero : TNonTrivialZetaZero :=
    tNonTrivialZetaZeroOfMathlib s hs htriv
  have hCentral :
      rZeroRadialPosition zZero = 1 / 2 :=
    allNontrivialZetaZerosOnCriticalLine_of_allUpper hUpper zZero
  change (cNonTrivialZetaZero zZero).re = 1 / 2 at hCentral
  rw [show cNonTrivialZetaZero zZero = s by
    simp only [zZero, tNonTrivialZetaZeroOfMathlib_support]] at hCentral
  exact hCentral

end RHV2Fresh
