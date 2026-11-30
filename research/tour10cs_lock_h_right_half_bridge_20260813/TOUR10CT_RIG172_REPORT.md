# Tour 10CT / RIG-172 report

Date: 2026-08-13

## Lean source

Created and compiled:

```text
formalization/rh_gap_criterion/RhGapCriterion/Round26CNRightHalfRectangleIdentity.lean
```

Imported from:

```text
formalization/rh_gap_criterion/RhGapCriterion.lean
```

## Compiled results

RIG-172 proves that for every `T > 0`, the finite right-half positive zero support underlying
`riemannZeta.N' (1/2,T)` admits a strictly padded closed rectangle inside
`1/2 < Re(s) < 1`, `0 < Im(s) < T`, with the same interior zeta zeros and no boundary poles of
the relevant logarithmic-derivative integrands.

Compiled public bridge names:

```lean
RhGap.exists_rightHalfPaddedRectangle
RhGap.rightHalfPaddedRectangle_negLogDeriv_poleSet_eq
RhGap.rightHalfPaddedRectangle_no_negLogDeriv_poles_on_boundary
RhGap.rightHalf_rectangle_argument_principle_identity
RhGap.rightHalfPaddedRectangle_weighted_poleSet_eq
RhGap.rightHalfPaddedRectangle_no_weighted_poles_on_boundary
RhGap.residue_weightedRightHalfNegLogDeriv_zero
RhGap.rightHalf_weighted_rectangle_complex_identity
RhGap.rightHalf_weighted_zeroes_sum_eq_finite_sum
RhGap.rightHalf_weighted_rectangle_real_identity
RhGap.rightHalf_weighted_defect_nonneg
RhGap.rightHalf_weighted_defect_eq_zero_iff_isEmpty
```

The unweighted normalized rectangle identity is:

```lean
RectangleIntegral' RhGap.negLogDerivRiemannZeta R.lowerLeft R.upperRight
  = -(riemannZeta.N' (1 / 2) T : ℂ)
```

The weighted real identity is:

```lean
-((RectangleIntegral' RhGap.weightedRightHalfNegLogDeriv
    R.lowerLeft R.upperRight).re)
  =
riemannZeta.zeroes_sum (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)
  (fun ρ : ℂ => ρ.re - (1 / 2 : ℝ))
```

The weighted right-half sum is nonnegative and vanishes iff the existing right-half support is
empty.  This equivalence is TARGET-STRENGTH and is not used as a premise.

## Reused infrastructure

The following layers were reused, not reproved as new assumptions:

```text
local -zeta'/zeta residue/simple-pole layer:
  RhGap.exists_logDeriv_eventuallyEq_principal_add
  RhGap.meromorphicAt_neg_logDeriv_riemannZeta
  RhGap.meromorphicOrderAt_neg_logDeriv_riemannZeta_zero
  RhGap.hasSimplePolesOn_neg_logDeriv_riemannZeta_univ
  RhGap.residue_neg_logDeriv_riemannZeta_zero

rectangle residue infrastructure:
  RectangleIntegral'_eq_sumResiduesIn
  RhGap.zetaPerron_finite_rectangle_residue_identity
```

## Next real lock

The next admissible non-local step is an independently proved boundary-integral rigidity/bound for
`RhGap.weightedRightHalfNegLogDeriv` on these padded rectangles.  No zero-defect conclusion follows
until that boundary constraint is compiled without RH-strength premises.

```text
LOCK_H_STATUS = SOLE_TERMINAL_LOCK / OPEN
RIEMANN_HYPOTHESIS_PROVED = false
```
