/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.XiAGBudgetAndDensityBridge
import RhGapCriterion.P4Port.IEANTN.KadiriZeroCounting

/-!
# Xi A/G budget specialized to the repository zero-counting API

This nonterminal adapter combines the abstract A/G budget algebra with the strongest direct
Riemann--von Mangoldt majorant currently exposed by `KadiriZeroCounting`.  The RvM estimate remains
an explicit premise because the current repository defines, but does not prove, the corresponding
Backlund-constant contract.  An unconditional polynomial-majorant variant is also recorded.

Neither theorem asserts decay of the resulting absolute budget.
-/

noncomputable section

namespace RhGap

/-- An on-line fraction and the current explicit RvM majorant bound the possible A/G degree mass.
The comparison `B.total ≤ |N T|` records that the budget uses a multiplicity-compatible cumulative
count represented by the repository's `riemannZeta.N`. -/
theorem agDegree_budget_of_riemannVonMangoldt
    (B : ZeroWindowBudget) (c pairMass degreeMass b₁ b₂ b₃ T : ℝ)
    (hc : 0 ≤ 1 - c)
    (hline : c * B.total ≤ B.onLine)
    (hpair : 2 * pairMass ≤ B.offLine)
    (hdeg : degreeMass ≤ pairMass)
    (hcount : B.total ≤ |riemannZeta.N T|)
    (hRvM : riemannZeta.Riemann_vonMangoldt_bound b₁ b₂ b₃)
    (hT : 2 ≤ T) :
    2 * degreeMass ≤ (1 - c) * Kadiri.zetaCountingBacklundMajorant b₁ b₂ b₃ T := by
  apply agDegree_budget_of_total_majorant B c pairMass degreeMass
    (Kadiri.zetaCountingBacklundMajorant b₁ b₂ b₃ T) hc hline hpair hdeg
  exact hcount.trans (Kadiri.zetaCounting_abs_N_le_backlund_majorant hRvM hT)

/-- The `2/3 - ε` specialization of the explicit RvM adapter.  This is conditional on both the
external-style on-line premise and the repository RvM contract; it imports neither as an axiom. -/
theorem agDegree_twoThirds_budget_of_riemannVonMangoldt
    (B : ZeroWindowBudget) (ε pairMass degreeMass b₁ b₂ b₃ T : ℝ)
    (hcoef : 0 ≤ (1 : ℝ) / 3 + ε)
    (hline : ((2 : ℝ) / 3 - ε) * B.total ≤ B.onLine)
    (hpair : 2 * pairMass ≤ B.offLine)
    (hdeg : degreeMass ≤ pairMass)
    (hcount : B.total ≤ |riemannZeta.N T|)
    (hRvM : riemannZeta.Riemann_vonMangoldt_bound b₁ b₂ b₃)
    (hT : 2 ≤ T) :
    6 * degreeMass ≤
      (1 + 3 * ε) * Kadiri.zetaCountingBacklundMajorant b₁ b₂ b₃ T := by
  have h := agDegree_budget_of_riemannVonMangoldt B ((2 : ℝ) / 3 - ε)
    pairMass degreeMass b₁ b₂ b₃ T (by nlinarith) hline hpair hdeg hcount hRvM hT
  nlinarith

/-- The repository also has an unconditional, existential polynomial majorant for `N(T)`.
This adapter makes the unconditional fallback explicit while retaining the same nonterminal role. -/
theorem exists_agDegree_budget_of_crude_zeroCount
    (B : ZeroWindowBudget) (c pairMass degreeMass T : ℝ)
    (hc : 0 ≤ 1 - c)
    (hline : c * B.total ≤ B.onLine)
    (hpair : 2 * pairMass ≤ B.offLine)
    (hdeg : degreeMass ≤ pairMass)
    (hcount : B.total ≤ |riemannZeta.N T|)
    (hT : 2 ≤ T) :
    ∃ A : ℝ, 0 < A ∧
      2 * degreeMass ≤ (1 - c) * (A * T ^ (3 / 2 : ℝ)) := by
  rcases Backlund.zetaCounting_crude_majorant with ⟨A, hA, hmajorant⟩
  refine ⟨A, hA, ?_⟩
  apply agDegree_budget_of_total_majorant B c pairMass degreeMass
    (A * T ^ (3 / 2 : ℝ)) hc hline hpair hdeg
  exact hcount.trans (hmajorant T hT)

#print axioms RhGap.agDegree_budget_of_riemannVonMangoldt
#print axioms RhGap.agDegree_twoThirds_budget_of_riemannVonMangoldt
#print axioms RhGap.exists_agDegree_budget_of_crude_zeroCount

end RhGap
