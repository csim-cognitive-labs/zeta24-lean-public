/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ZeroPrimeTerminalReconstruction

/-!
# Contract checks for Round 23 zero-to-prime terminal reconstruction
-/

noncomputable section

namespace RhGap

example {x : ℝ} (hx : 2 ≤ x) :
    zerosWeightedCount x =
      PiWeighted x (canonicalPiCutoff x) :=
  zeros_weighted_count_eq_arithmetic_weighted_count hx

example {x : ℝ} (hx : 2 ≤ x) :
    zerosPrimeCountReal x = piReal x :=
  zerosPrimeCountReal_eq_piReal hx

example (n : ℕ) :
    zerosPrimeCount n = piCount n :=
  zeros_prime_count_eq_prime_count n

example (n : ℕ) :
    zerosPrimePosition n = p n :=
  zeros_prime_positions_eq_prime_positions n

example (n : ℕ) :
    zerosPrimeGap n = gnat n :=
  zeros_prime_gaps_eq_prime_gaps n

end RhGap

