/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Zeta.JensenZeroCount
import RHV2Fresh.Zeta.ZetaGrowthBound

/-!
# RHV2 Fresh — the unconditional local zero density of `riemannZeta`

Authority: `docs/RHV2_STRATEGIE_LEAN.md` Section O (Tour 11 sprint).

`thm_jensen_zeroCount_le_log` bounds the multiplicity-weighted number of zeros of
`riemannZeta` in the Jensen disc `closedBall (2 + (T + 1/2) i) 1.6` by `O(log T)`,
but it carries the polynomial growth bound as the hypothesis `hUpper`.

`thm_zeta_norm_le_linear` proves that bound unconditionally.

This file performs the DISCHARGE.  The result below has no analytic hypothesis at
all: no zero-free region, no bound assumed, and in particular nothing about the
real part of any zero.  It is true whether or not the Riemann Hypothesis holds.

The count is MULTIPLICITY-WEIGHTED (`MeromorphicOn.divisor`), never a cardinality
of distinct points: the Perron residue channel downstream carries
`nZeroPointMultiplicity`, and a cardinality would not compose with it.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

open Complex Filter Set Topology Metric

/-- **Unconditional local zero density.**  The multiplicity-weighted number of
zeros of `riemannZeta` in the Jensen disc at height `T + 1/2` is `O(log T)`.

The polynomial growth hypothesis of `thm_jensen_zeroCount_le_log` is discharged
here by `thm_zeta_norm_le_linear`, so this statement is hypothesis-free. -/
theorem thm_localZeroDensity_le_log :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 4 ≤ T →
      ∑ᶠ u, ((MeromorphicOn.divisor riemannZeta
                (closedBall (2 + ((T + 1/2 : ℝ) : ℂ) * Complex.I) |(1.6 : ℝ)|)) u : ℝ)
        ≤ K * Real.log T := by
  obtain ⟨C, hC, hBound⟩ := thm_zeta_norm_le_linear
  refine thm_jensen_zeroCount_le_log (CBound := C) (ABound := 1) hC ?_
  intro s h1 h2 h3
  simpa using hBound s h1 h2 h3

end RHV2Fresh
