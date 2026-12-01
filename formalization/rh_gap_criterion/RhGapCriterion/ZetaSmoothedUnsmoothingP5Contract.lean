/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZetaSmoothedUnsmoothingP5

/-!
# Contract checks for P5.2 smoothed unsmoothing
-/

noncomputable section

namespace RhGap

example (N : ℕ) :
    smoothedMangoldtPrimitive (N + 1)
      - smoothedMangoldtPrimitive N
      =
    (Chebyshev.psi (N : ℝ) : ℂ) :=
  smoothedMangoldtPrimitive_nat_difference N

example {x : ℝ} (hx : 1 < x) :
    smoothedZeroPrimitive x = smoothedMangoldtPrimitive x :=
  smoothedZeroPrimitive_eq_arithmetic hx

example {N : ℕ} (hN : 2 ≤ N) :
    smoothedZeroPrimitive (N + 1)
      - smoothedZeroPrimitive N
      =
    (Chebyshev.psi (N : ℝ) : ℂ) :=
  smoothedZeroPrimitive_nat_difference hN

example {x : ℝ} (hx : 2 ≤ x) :
    psiRecoveredFromZeros x = (Chebyshev.psi x : ℂ) :=
  psiRecoveredFromZeros_eq_psi hx

example {x : ℝ} (hx : 2 ≤ x) :
    PiMangoldtFromZeros x = PiMangoldt x :=
  PiMangoldtFromZeros_eq_PiMangoldt hx

example {x : ℝ} (hx : 2 ≤ x) :
    PiMangoldtFromZeros x =
      PiWeighted x ⌊Real.log x / Real.log 2⌋₊ :=
  smoothed_formula_recovers_weighted_prime_count hx

end RhGap
