# Tour 10I-pre Historical Lean Inventory

Date: 2026-08-03

Starting main SHA: `b06f06ce548cc3237b1f8ec92b38d046e638ae91`

Historical SHA audited: `773b7cb539b3d12d4c450201fa0e74e491782398`

## Active Lean Files Audited

| File | Active result used | Scope |
|---|---|---|
| `PrimeZeroIntertwining.lean` | `windowedPairing`, `windowed_mode_scale_intertwining`, `windowed_identity_exact` | Discrete windowed linear pairing and modewise scale action. It does not prove a prime-side remainder bound. |
| `OfflineZeroIncompatibility.lean` | `offlineZeroAmplitude`, `smoothedFormulaProjectedChannel`, `smoothed_formula_projected_channel_eq_zeroMode` | Conditional off-line zero mode transport. It keeps explicit hypotheses for non-cancellation/remainder control. |
| `OfflineZeroOrbitDecomposition.lean` | `offlineZeroOrbitFinset`, `offlineOrbitMode`, `offlineRestMode`, `offlineZeroChannelCrossTerm` | Orbit/rest decomposition with cross terms retained and bounded, not discarded. |
| `OfflineZeroOrbitDecompositionContract.lean` | Audit target | Present as contract module; no new theorem is imported or edited in this tour. |
| `OfflineZeroOrbitDecompositionAudit.lean` | Audit target | Present as audit module; no new theorem is imported or edited in this tour. |
| `Round26M57TwoBlockTerminalCoercivity.lean` | `terminal_prefix_two_block_coercivity`, `canonical_terminal_prefix_two_block_coercivity` | Two-block prefix coercivity on canonical prime-block energy. It does not identify that energy with a finite-height spectral Gram form. |
| `Round26M58ScaleFourEquivalence.lean` | `subexponential_scale_four_iff_subexponential_thetaMellin`, `riemann_hypothesis_from_thetaMellin_subexponential` | Shows a scale-four/subexponential equivalence route, but this route is circular if used as the missing upper bound. |
| `ZetaSmoothedExplicitFormulaP4_6.lean` | `smoothedVonMangoldtSum_eq_height_truncated_residues_and_boundary_terms` | Finite-height smoothed explicit formula with main, special, trivial, nontrivial, and boundary terms. |
| `ZetaSmoothedBoundaryRemainderP4_7.lean` | `smoothedPerronBoundaryRemainder`, `smoothedVonMangoldtSum_eq_height_truncated_main_add_boundaryRemainder` | Names the canonical five-term contour remainder and basic norm decomposition. |
| `ZetaSmoothedBoundaryExplicitDecayP4_8.lean` | `exists_height_smoothed_formula_with_explicit_remainder` | Tour 10H-style explicit boundary interface. Numerical evaluability is recorded separately. |

## Exact Definitions Carried Into the Numerical Experiment

| Name | File | Exact definition/audit reference | Active or historical | Linear or nonlinear | Preserves zero labels | Preserves conjugate rows | Preserves cross terms | Known bound | Open bound |
|---|---|---|---|---|---|---|---|---|---|
| `Perron.f` | `PerronPort/PerronFormula.lean` | `f x s = x ^ s / (s * (s + 1))` | Active | Linear in residue coefficient | Yes | Yes | Yes | Kernel norm bounds in P4.5/P4.8 | Uniform contour closure adequate for U2 |
| `nontrivialZeroResidueTerm` | `ZetaNontrivialZeroResidueSeriesP4_5.lean` | `-(zetaZeroMultiplicity ρ : ℂ) * Perron.f x ρ` | Active | Linear in labelled zero contribution | Yes | Yes | Yes | Imaginary-square summability bound | Exact finite normalisation versus prime channel beyond observed residual |
| `zetaZeroMultiplicity` | `ZetaZeroMultiplicity.lean` | `analyticOrderNatAt riemannZeta ρ` | Active | Nonlinear invariant of a zero | Yes | Yes | N/A | Positive at zeta zeros | Certified multiplicities for imported finite manifest beyond simple zeros |
| `smoothedVonMangoldtSum` | `ZetaPerronLineIdentity.lean` | `∑ n ∈ range ceil(x), Λ n * (1 - n / x)` | Active | Linear in von Mangoldt weights | N/A | N/A | N/A | Exact Perron line identity | Independent positive upper bound on same Gram/defect observable |
| `windowedPairing` | `PrimeZeroIntertwining.lean` | `∑ i ∈ w, c i * F(U + v i)` | Active | Linear | Yes, if rows are not aggregated | Yes | Yes | Additivity and scale intertwining | Positive frame lower bound with explicit constant |
| `offlineZeroOrbitFinset` | `OfflineZeroOrbitDecomposition.lean` | Orbit/rest decomposition around a nontrivial zero | Active | Set-valued finite decomposition | Yes | Yes | Yes | Exact decomposition; cross-term absolute bound | Non-cancellation or orthogonality strong enough for terminal use |
| `offlineOrbitMode` | `OfflineZeroOrbitDecomposition.lean` | Sum over the labelled off-line orbit mode | Active | Linear in constituent labelled modes | Yes | Yes | Yes | Positive energy for nonzero amplitude | Stable separation from rest at growing height |
| `offlineZeroChannelCrossTerm` | `OfflineZeroOrbitDecomposition.lean` | Cross term in orbit/rest norm-square decomposition | Active | Bilinear | Yes | Yes | Yes | Triangle-style absolute bound | Vanishing or usable signed control |
| `blockInnovationPrefix` | `Round26M57GrammarPairMaxWeightCollapse.lean` | `∑ i ∈ Ico my k, innovationJ i` | Active | Linear prefix sum | N/A | N/A | N/A | Algebraic prefix identities | Link to the same spectral window form |
| `scaleBlockPairEnergy` | `Round26M57ScaleInjectionEnergy.lean` | `∑ m ∈ Ico my mx, ∑ n ∈ Ico my mx, energyTerm innovationJ X m n` | Active | Quadratic | N/A | N/A | Yes | Nonnegative/coercive variants in Round 26 M57 | Bounded-multiplicity comparison to spectral Gram energy |

## Historical Round 18 Module

Historical file: `formalization/rh_gap_criterion/RhGapCriterion/ScaleFourTotalEnergy.lean` at `773b7cb539b3d12d4c450201fa0e74e491782398`.

The four historical theorem names were present exactly:

| Theorem | Confirmed statement scope |
|---|---|
| `scale_four_pair_defect_nonneg18` | The diagonal pair defect `scaleFourEnergyGain17 β + scaleFourEnergyGain17 (1 - β) - 2` is nonnegative. |
| `scale_four_pair_defect_eq_zero_iff18` | That diagonal pair defect vanishes iff `β = 1/2`. |
| `weighted_total_scale_four_isometry_forces_half18` | A finite weighted sum of already-diagonal nonnegative pair defects cannot cancel if all weights are strictly positive. |
| `scale_four_pair_isometry_iff_critical_line18` | Pairwise scale-four isometry is equivalent to all zeros in the set lying on the critical line. |

PROVED:

- no cancellation inside an already diagonal positive weighted defect sum.

NOT_PROVED:

- real prime-side channel equals that positive diagonal sum;
- cross terms vanish;
- infinite truncations are uniformly controlled;
- prime-side scale-four isometry.

Round 18 is historical and not active on `main`. It is not reimported in this tour.

## Negative Results Audited

Files:

- `validation/p4_autoresearch_prime/p4_formal_derivation_campaign_015/lemma_014_sep_analysis.md`
- `validation/p4_autoresearch_prime/p4_formal_derivation_campaign_015/zero_density_truncation_attack.md`

Recorded obstruction:

- `LEMMA_014_SEP_COLLAPSES_TO_RH_EQUIVALENCE`.
- `zero_density_truncation_attack` is classified as `REQUIRES_RH_EQUIVALENT_BOUND`.

This Tour 10I-pre experiment therefore does not use any zero-density hypothesis that requires vanishing above `Re(s)=1/2`, does not use `Subexponential thetaMellinLocalEnergy` as a sufficient premise, and does not treat an observed finite residual as the Tour 10H theoretical bound.

## Audit Verdict Before Computation

`HISTORICAL_ROUND18_POSITIVE_PAIR_DEFECT_FOUND = true`

`HISTORICAL_ROUND18_IS_ACTIVE = false`

`HISTORICAL_ROUND18_PRIME_SIDE_PARSEVAL_BRIDGE = false`

`WINDOWED_MODE_INTERTWINING_ALREADY_PROVED = true`

`ORBIT_REST_DECOMPOSITION_ALREADY_PROVED = true`

`TWO_BLOCK_PREFIX_COERCIVITY_ALREADY_PROVED = true`

`POSITIVE_FRAME_PRIME_ZERO_BRIDGE_PROVED = false`

`RIEMANN_HYPOTHESIS_PROVED = false`
