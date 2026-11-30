# Tour 10CT — corrected non-local boundary dependency report

Date: 2026-08-13

## Correction of the Tour 10CS diagnosis

The previous diagnosis incorrectly listed the local logarithmic-derivative residue layer as the
first missing non-local lemma.  That layer is already compiled in:

```text
formalization/rh_gap_criterion/RhGapCriterion/ZetaPerronResidueInterface.lean
```

Compiled objects reused by RIG-172 include:

```lean
RhGap.exists_logDeriv_eventuallyEq_principal_add
RhGap.meromorphicAt_neg_logDeriv_riemannZeta
RhGap.meromorphicOrderAt_logDeriv_eq_neg_one
RhGap.meromorphicOrderAt_neg_logDeriv_riemannZeta_zero
RhGap.hasSimplePolesOn_neg_logDeriv_riemannZeta_univ
RhGap.residue_neg_logDeriv_riemannZeta_zero
```

The general rectangle residue infrastructure is also already compiled in:

```text
formalization/rh_gap_criterion/RhGapCriterion/ZetaPerronFiniteRectangle.lean
formalization/rh_gap_criterion/RhGapCriterion/PerronPort/ResidueCalcOnRectangles.lean
```

Compiled objects reused by RIG-172 include:

```lean
RectangleIntegral'_eq_sumResiduesIn
RhGap.zetaPerron_finite_rectangle_residue_identity
```

## RIG-172 compiled bridge

RIG-172 is compiled in:

```text
formalization/rh_gap_criterion/RhGapCriterion/Round26CNRightHalfRectangleIdentity.lean
```

It proves finite padding of the existing right-half support underlying
`riemannZeta.N' (1/2,T)`, excludes boundary poles for the padded rectangle, and compiles:

```lean
RhGap.rightHalf_rectangle_argument_principle_identity
RhGap.rightHalf_weighted_rectangle_complex_identity
RhGap.rightHalf_weighted_rectangle_real_identity
RhGap.rightHalf_weighted_defect_nonneg
RhGap.rightHalf_weighted_defect_eq_zero_iff_isEmpty
```

The weighted identity uses the existing zero-sum API:

```lean
riemannZeta.zeroes_sum (Set.Ioo (1 / 2 : ℝ) 1) (Set.Ioo 0 T)
  (fun ρ : ℂ => ρ.re - (1 / 2 : ℝ))
```

No new free defect counter is introduced.

## Next real lock

The remaining missing mathematical input is an independently proved boundary-integral constraint
for the zeta-specific weighted integrand on the padded right-half rectangles.

Exact desired Lean target class:

```lean
theorem weighted_rightHalf_boundary_integral_rigidity
    {T : ℝ} (hT : 0 < T) (R : RhGap.RightHalfPaddedRectangle T) :
    -((RectangleIntegral' RhGap.weightedRightHalfNegLogDeriv
        R.lowerLeft R.upperRight).re) = 0
```

or any independently proved inequality/equality which, combined with
`RhGap.rightHalf_weighted_rectangle_real_identity` and
`RhGap.rightHalf_weighted_defect_nonneg`, forces the weighted right-half zero sum to vanish.

This is a boundary-rigidity theorem, not a residue theorem.  It must be derived from genuine
Hardy-Z/Turing/Littlewood/log-modulus/functional-equation machinery or an equivalent
zeta-specific non-local argument.  It cannot assume boundary cancellation, zero winding,
bounded/sublinear defect, RH, `N'(1/2,T)=0`, or any equivalent critical-line statement.

## Why this is the first missing obligation now

The local residues, simple poles, pole-set equality for the padded right-half rectangle, and
rectangle=sum-of-residues identity all compile.  What remains is not a missing counting interface
or a missing argument-principle API; it is the independent analytic control of the boundary
integral already identified by that API.

## Why no axiom is allowed

Adding the boundary rigidity as an axiom would be terminal-strength: by the compiled weighted
identity and zero-iff-empty gate, it would annihilate the existing right-half support.  It must be
proved from non-local zeta/Hardy-Z infrastructure before it can be consumed.

## Status

```text
LOCAL_LOGDERIV_RESIDUE_LAYER_REUSED = true
RECTANGLE_RESIDUE_INFRASTRUCTURE_REUSED = true
NONLOCAL_BOUNDARY_IDENTITY_COMPILED = true
FIRST_MISSING_NONLOCAL_LEMMA = independent weighted right-half boundary-integral rigidity/bound
LOCK_H_STATUS = SOLE_TERMINAL_LOCK / OPEN
RIEMANN_HYPOTHESIS_PROVED = false
```
