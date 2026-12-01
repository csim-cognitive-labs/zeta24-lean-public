/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.ZetaTrivialZeroSimplicityP4_5

/-!
# Contract for P4.5 trivial zeta zero simplicity
-/

open Complex Set Filter Finset BigOperators
open scoped Topology

noncomputable section

namespace RhGap

example (n : ℕ) :
    riemannZeta (trivialZetaZeroAt n) = 0 :=
  riemannZeta_trivialZetaZeroAt n

example (n : ℕ) :
    analyticOrderAt
      (fun s : ℂ => s.Gammaℝ⁻¹)
      (trivialZetaZeroAt n)
      = 1 :=
  analyticOrderAt_inv_Gammaℝ_trivial_eq_one n

example (n : ℕ) :
    completedRiemannZeta
      (trivialZetaZeroAt n) ≠ 0 :=
  completedRiemannZeta_trivialZetaZeroAt_ne_zero n

example (n : ℕ) :
    analyticOrderAt
      riemannZeta
      (trivialZetaZeroAt n)
      = 1 :=
  analyticOrderAt_riemannZeta_trivial_eq_one n

example (n : ℕ) :
    zetaZeroMultiplicity
      (trivialZetaZeroAt n)
      = 1 :=
  zetaZeroMultiplicity_trivialZetaZeroAt n

end RhGap
