# Global stability causal ledger — current update

| Layer | Current result | Status | Freedom remaining |
|---|---|---|---|
| Modulo-6 alphabet | Two states and four ordered edge types | proved | gap magnitudes and holding times |
| State orientation | Exact telescoping, absolute bound one | proved | common mass |
| Weighted orientation | G4 one-maximum bound under unimodality/variation condition | Lean-compiled | `C`, `P`, centered mass |
| Consecutivity | Least-factor coverage of every interior composite | exact criterion | no signed mass estimate |
| Dirichlet sectors | Absolute convergence for `Re z>1` and exact partition | analytic identity | continuation past `1` |
| Oriented Dirichlet difference | Candidate Abel-summation continuation of `D₁₅-D₅₁` to `Re z>0` | mathematical route; not yet Lean-compiled | complex Abel summation and locally uniform bounds |
| Prime-power correction | Absolute/normal convergence of `Σ_p Σ_{k≥2} log(p)p^(-kz)` for `Re z>1/2` | standard analytic lemma; not yet Lean-compiled | exact integration with project zeta/remainder conventions |
| Radial geometry | `J=0` iff ON | characterization | arithmetic forcing of `J=0` |
| OFF rigidity | OFF cannot be erased; OFF implies exponent `>1/2` | compiled conditional on OFF | critical upper bound |
| ON conservation | `J_E=0 → J_L=0` | open | arrival phase/position constraint |
| RH closure | grammar → critical bound → RH | open | common-channel inequality |

No row in this ledger is promoted to a root cause unless it eliminates a
spectral degree of freedom from a premise independent of `β`, `T`, contacts,
or RH.

## Additive causal audit — 24 October 2026

See `GRAMMAR_STABILITY_ADVANCED_CAUSAL_AUDIT_20261024.md` for the mechanism-by-mechanism register C0–C10 and `LUNA_ADVANCED_CAUSAL_EXECUTION_20261024.md` for implementation tasks.

T1 now has a complete paper proof with an explicit compact-uniform tail bound in `GRAMMAR_DIRICHLET_ANALYTIC_STABILITY.md`. The original series is locally uniformly convergent; normal convergence is justified for the Abel-transformed series, not asserted for the original. T2 has a separate normally convergent majorant. Neither holomorphy theorem is newly Lean-certified in this delivery.

The least-prime-factor partition supplies an explicit common-channel formula and fixes composite weights without duplication. Its absolute tail estimate still stops at Re z>1. The excursion calculation requires both mass and position moment; mass cancellation alone does not control integrated error. These are causal reductions, not a new common-channel exponent or an exclusion of OFF.
