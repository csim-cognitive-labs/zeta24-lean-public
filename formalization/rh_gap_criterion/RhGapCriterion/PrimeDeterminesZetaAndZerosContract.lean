/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.PrimeDeterminesZetaAndZeros

/-!
# Contract checks for Round 23 primes-to-ζ terminal reconstruction
-/

noncomputable section

namespace RhGap

example (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) :
    Set.EqOn F riemannZeta (({1} : Set ℂ)ᶜ) :=
  primes_determine_zeta_meromorphic_continuation F hF

example (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) :
    SameNontrivialZeroMultiset F :=
  primes_determine_nontrivial_zero_multiset F hF

end RhGap

