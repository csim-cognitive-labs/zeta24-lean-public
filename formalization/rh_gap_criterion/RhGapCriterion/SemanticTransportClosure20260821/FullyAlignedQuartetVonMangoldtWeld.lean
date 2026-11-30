/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.TrueZeroQuartet
import RhGapCriterion.OfflineZeroOrbitDecomposition
import RhGapCriterion.SemanticTransportClosure20260821.FullyAlignedSameEventContext

/-!
# Fully aligned quartet / von Mangoldt accounting weld

The explicit formula is a global equality, but its non-trivial-zero sum is absolutely
summable.  Therefore one may split off the COMPLETE true quartet of the SAME fully-aligned
off-line zero without approximation and without changing any other term.

This file does exactly that.  It does not assert non-compensation of the remaining zeros and it
does not prove RH.  Its only purpose is provenance: von Mangoldt accounting can now be read as

  fixed terms + trivial-zero background + THIS true quartet + genuine complement.

The quartet is canonically built with seed `X.zero`; no second zero is selected.
-/

open scoped ComplexConjugate Classical
open Complex

noncomputable section

namespace RhGap

namespace TrueZeroQuartet

/-- The four named true-zero members, in the actual non-trivial-zero subtype. -/
noncomputable def subtypeMembers (Q : TrueZeroQuartet) :
    Finset {z : ℂ // IsNontrivialZetaZero z} :=
  {Q.seed, Q.conjugateMember, Q.sameHeightMirror, Q.oppositeHeightMirror}

/-- Exact absolutely-convergent decomposition of the complete non-trivial-zero channel into
THIS quartet and its genuine complement. -/
theorem nontrivialZeroChannel_eq_quartet_add_rest
    {x : ℝ} (hx : 1 < x) (Q : TrueZeroQuartet) :
    (∑' rho : {z : ℂ // IsNontrivialZetaZero z}, nontrivialZeroResidueTerm x rho)
      =
    (∑ rho ∈ Q.subtypeMembers, nontrivialZeroResidueTerm x rho)
      +
    (∑' rho : { rho : {z : ℂ // IsNontrivialZetaZero z} //
        rho ∉ Q.subtypeMembers },
        nontrivialZeroResidueTerm x
          (rho : {z : ℂ // IsNontrivialZetaZero z})) :=
  ((nontrivial_zero_residue_series_summable hx).sum_add_tsum_subtype_compl
    Q.subtypeMembers).symm

/-- The smoothed von Mangoldt explicit formula with every deterministic term and the full
trivial-zero background preserved, while the non-trivial channel is split as THIS quartet plus
its actual complement. -/
theorem smoothedVonMangoldtSum_eq_fixed_add_trivial_add_quartet_add_rest
    {x : ℝ} (hx : 1 < x) (Q : TrueZeroQuartet) :
    smoothedVonMangoldtSum x
      =
    ((x : ℂ) / 2
        + (-logDeriv riemannZeta 0)
        + logDeriv riemannZeta (-1) * (x : ℂ)⁻¹
        + (∑' n : ℕ, trivialZeroResidueTerm x n))
      + (∑ rho ∈ Q.subtypeMembers, nontrivialZeroResidueTerm x rho)
      + (∑' rho : { rho : {z : ℂ // IsNontrivialZetaZero z} //
            rho ∉ Q.subtypeMembers },
            nontrivialZeroResidueTerm x
              (rho : {z : ℂ // IsNontrivialZetaZero z})) := by
  rw [smoothed_riemann_explicit_formula hx,
    Q.nontrivialZeroChannel_eq_quartet_add_rest hx]
  ring

end TrueZeroQuartet

namespace SemanticTransportClosure20260821
namespace FullyAlignedSameEventContext

variable {T : ℝ} (X : FullyAlignedSameEventContext T)

/-- The canonical full quartet whose seed is literally the same fully-aligned true zero. -/
noncomputable def trueQuartet : RhGap.TrueZeroQuartet where
  seed := X.zero
  offLine := X.base.discovery.offLine

@[simp] theorem trueQuartet_seed : X.trueQuartet.seed = X.zero := rfl

@[simp] theorem trueQuartet_sameHeightMirror :
    X.trueQuartet.sameHeightMirror = X.mirror := rfl

/-- Von Mangoldt accounting specialized to the COMPLETE quartet of the SAME `X.zero`.
No object substitution occurs: the quartet seed is definitionally `X.zero`. -/
theorem sameZero_smoothedVonMangoldt_quartet_decomposition
    {x : ℝ} (hx : 1 < x) :
    smoothedVonMangoldtSum x
      =
    ((x : ℂ) / 2
        + (-logDeriv riemannZeta 0)
        + logDeriv riemannZeta (-1) * (x : ℂ)⁻¹
        + (∑' n : ℕ, trivialZeroResidueTerm x n))
      + (∑ rho ∈ X.trueQuartet.subtypeMembers, nontrivialZeroResidueTerm x rho)
      + (∑' rho : { rho : {z : ℂ // IsNontrivialZetaZero z} //
            rho ∉ X.trueQuartet.subtypeMembers },
            nontrivialZeroResidueTerm x
              (rho : {z : ℂ // IsNontrivialZetaZero z})) :=
  X.trueQuartet.smoothedVonMangoldtSum_eq_fixed_add_trivial_add_quartet_add_rest hx

end FullyAlignedSameEventContext
end SemanticTransportClosure20260821

end RhGap

#print axioms RhGap.TrueZeroQuartet.nontrivialZeroChannel_eq_quartet_add_rest
#print axioms RhGap.TrueZeroQuartet.smoothedVonMangoldtSum_eq_fixed_add_trivial_add_quartet_add_rest
#print axioms RhGap.SemanticTransportClosure20260821.FullyAlignedSameEventContext.sameZero_smoothedVonMangoldt_quartet_decomposition
