/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26CRThetaL1Completion

/-!
# Round 26-CS — theta Mellin bridge

Exact Mellin exchange for the already-defined total theta channel.
-/

open MeasureTheory Real Complex Filter ArithmeticFunction LSeries.notation
open scoped Topology BigOperators

noncomputable section

namespace RhGap

/-- Mellin transform of the existing Chebyshev theta channel on `Ioi 1`. -/
noncomputable def thetaMellin (s : ℂ) : ℂ :=
  ∫ x in Set.Ioi (1 : ℝ), (Chebyshev.theta x : ℂ) * (x : ℂ) ^ (-s - 1)

/-- Exact theta Mellin identity on `Re(s)>1`. -/
theorem thetaMellin_eq_primeDirichlet
    {s : ℂ} (hs : 1 < s.re) :
    thetaMellin s
      =
    (∑' n : ℕ, primeDirichletWeight s n) / s := by
  have hInt : ∀ q : ℕ,
      Integrable (primeThetaMellinValueTerm s q)
        (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) :=
    fun q => primeThetaMellinValueTerm_integrableOn (q := q) (s := s) hs
  have hSummableNorm :
      Summable (fun q : ℕ =>
        ∫ x in Set.Ioi (1 : ℝ), ‖primeThetaMellinValueTerm s q x‖) :=
    summable_integral_norm_primeThetaMellinValueTerm (s := s) hs
  have hmain := hasSum_integral_of_summable_integral_norm hInt hSummableNorm
  have hcongr :
      (∫ x in Set.Ioi (1 : ℝ),
        (∑' q : ℕ, primeThetaMellinValueTerm s q x))
        =
      thetaMellin s := by
    unfold thetaMellin
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact (hasSum_primeThetaMellinValueTerm s
      (le_of_lt (lt_trans zero_lt_one hx))).tsum_eq
  rw [hcongr] at hmain
  have hterm_eq :
      (fun q : ℕ =>
        ∫ x in Set.Ioi (1 : ℝ), primeThetaMellinValueTerm s q x)
        =
      fun q : ℕ =>
        (((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)
          * (q : ℂ) ^ (-s)) / s :=
    funext (fun q => integral_primeThetaMellinValueTerm (q := q) (s := s) hs)
  rw [hterm_eq] at hmain
  have hreindex := prime_enumeration_dirichlet_reindexing (s := s) hs
  have hvalue :
      HasSum
        (fun q : ℕ =>
          (((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)
            * (q : ℂ) ^ (-s)) / s)
        ((∑' n : ℕ, primeDirichletWeight s n) / s) := by
    let value : ℕ → ℂ := fun q =>
      ((Real.log (q : ℝ) * primeIndicator q : ℝ) : ℂ)
        * (q : ℂ) ^ (-s)
    have hdiv : HasSum (fun q : ℕ => value q / s) ((∑' q : ℕ, value q) / s) := by
      simpa [value, tsum_div_const] using hmain.summable.hasSum
    have hreindex_value :
        (∑' q : ℕ, value q)
          =
        ∑' n : ℕ, primeDirichletWeight s n := by
      simpa [value] using hreindex
    rw [hreindex_value] at hdiv
    simpa [value] using hdiv
  exact hmain.unique hvalue

end RhGap

#check RhGap.thetaMellin_eq_primeDirichlet

#print axioms RhGap.thetaMellin_eq_primeDirichlet
