# Tour 10CS — `N'` / zero-density audit

Date: 2026-08-13

## Scope

Repository-wide search terms:

```text
riemannZeta.N'
zero_density_bound
Riemann_vonMangoldt_bound
RH_up_to
```

Definitions, structure fields, and source contracts are not counted as proved zero-density
theorems unless a compiled theorem proves a bound for an existing `riemannZeta.N'` expression.

## Definitions and non-theorem interfaces

| File | Name | Status |
|---|---|---|
| `formalization/rh_gap_criterion/RhGapCriterion/P4Port/IEANTN/ZetaDefinitions.lean` | `riemannZeta.N'` | Definition: `zeroes_sum (Set.Ioo σ 1) (Set.Ioo 0 T) 1`. |
| `formalization/rh_gap_criterion/RhGapCriterion/P4Port/IEANTN/ZetaDefinitions.lean` | `riemannZeta.RH_up_to` | Definition of right-half zero-freeness on `Set.Icc 0 T`; not a proved bound. |
| `formalization/rh_gap_criterion/RhGapCriterion/P4Port/IEANTN/ZetaDefinitions.lean` | `riemannZeta.Riemann_vonMangoldt_bound` | Proposition defining an assumed explicit `N(T)` estimate; not itself a theorem. |
| `formalization/rh_gap_criterion/RhGapCriterion/P4Port/IEANTN/ZetaDefinitions.lean` | `zero_density_bound` | Structure with a `bound` field for generic `N' σ T`; no instance/theorem in the repository supplies a concrete half-line estimate. |
| `formalization/rh_gap_criterion/RhGapCriterion/P4Port/IEANTN/KadiriZeroCounting.lean` | `zeroImagDyadicNPrimeToNSource` | Source contract: `∃ B ≥ 0, ∀ k, |N' 0 2^(k+1)| ≤ B |N 2^(k+1)|`. |

## Proved theorems that bound `N'`

| File | Theorem name | Sigma range | Hypotheses | Bound | Specializes to `σ = 1/2`? | Can force `N'(1/2,T)<1` independently? |
|---|---|---:|---|---|---|---|
| `formalization/rh_gap_criterion/RhGapCriterion/P4Port/IEANTN/KadiriZeroCounting.lean` | `positive_height_nontrivial_zero_count_le_NPrime` | `σ = 0` | none | Cardinality of positive-height non-trivial zeros below `T` is bounded above by `riemannZeta.N' 0 T`. This is a lower comparison for `N' 0 T`, not an upper zero-density estimate. | No. It is fixed at `σ = 0`. | No. It points in the wrong direction for exclusion and does not concern the half-line. |
| `formalization/rh_gap_criterion/RhGapCriterion/P4Port/IEANTN/KadiriZeroCounting.lean` | `zeroImagDyadicNPrimeToNSource_of_order_summable` | `σ = 0` | `zeroImagDyadicNOrderSummableSource` | Proves `zeroImagDyadicNPrimeToNSource`, i.e. with `B = 1`, `|riemannZeta.N' 0 (2^(k+1))| ≤ |riemannZeta.N (2^(k+1))|`. | No. It is fixed at `σ = 0`; monotonicity gives `N'(1/2,T) ≤ N'(0,T)` only after an additional bridge, and this would still be far too weak. | No. `N(T)` grows, and the theorem does not yield any bound below `1`. |

## Related `N(T)` and summability theorems

The following consume or propagate `riemannZeta.Riemann_vonMangoldt_bound 0.137 0.443 6.1`,
but they bound `N(T)` or prove zero-height square-tail summability. They do not prove a
half-line zero-density estimate for `N'(1/2,T)`:

```text
zetaCounting_abs_N_le_backlund_majorant
zetaCountingDyadic_abs_N_le_backlund_majorant
zeroImagDyadicCumulativeCountBoundSource_of_count_by_N_and_backlund_growth
zeroImagDyadicCumulativeCountBoundSource_of_count_by_N_with_zero_height_and_backlund_growth
zeroImagSquareTailSummable_of_RvM
summable_zeroImagSquareTail_shifted_of_RvM
```

## Verdict

The repository contains useful `N'(0,T)` / `N(T)` comparison assets and Riemann-von-Mangoldt
summability routes. It does not contain a proved zero-density theorem at `σ = 1/2` that forces

```text
riemannZeta.N' (1/2) T < 1
```

or

```text
riemannZeta.N' (1/2) T = 0.
```

Therefore no existing zero-density asset closes the right-half defect independently.
