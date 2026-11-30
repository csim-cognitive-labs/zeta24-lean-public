# RUN ROUND27G — TWO-BASE REFLECTED LAURENT TDD — CODEX

## HEAD bootstrap

- Repository: `csim-cognitive-labs/neuro-symbolic-consensus`
- Initial target: `784433770dc0c5f95477f918b916e158d3dab5f6`
- Work only on `main`.
- Run the mandatory fetch/status/branch/HEAD/origin/log checks, fast-forward only when allowed, and require a clean synchronized worktree before the mission.

## Master documents

Read in full before scientific work:

1. `docs/RH_STRATEGIE_SEMANTIQUE.md`
2. `docs/RH_STRATEGIE_MATHEMATIQUE.md`
3. `docs/RH_Hypotheses.md`
4. `docs/RH_EXPERIMENTS.md`
5. `docs/RH_METHODOLOGIE_SCIENTIFIQUE.md`

The five masters are the only scientific authorities.

## Scientific objective

Compile and certify the existing new module:

`formalization/rh_gap_criterion/RhGapCriterion/Round27GTwoBaseReflectedLaurentTDD.lean`

Preserve exactly `TwoBaseReflectedLaurentEqualityAt`, whose local hypothesis is
`reflectedLaurentBaseRatio rho 2 = reflectedLaurentBaseRatio rho 4`, and certify the requested pointwise and global theorem declarations without changing their mathematical content.

## Authorized operations

- Read-only source/history inspection.
- Isolated Lean compilation of the supplied module.
- Repair only Lean syntax, namespace qualification, rewrite direction, `field_simp`, `linear_combination`, coercions, imported theorem names, and proof plumbing in the supplied module.
- Reuse existing theorems, especially:
  - `carrierBaseLaurentDatum_ne_zero`
  - `carrierBaseLaurentDatum_ratio_eq_crossTransport_zero_one`
  - `carrierBaseLaurentDatum_reflected_ratio_eq_crossTransport_one_zero`
  - `orientedFidelity_at_rho_iff_critical`
  - `reflectConjZero_eq_self_iff`
- Grep for `sorry` and `admit`, inspect `#print axioms`, and run the repository-relevant build.
- Commit and push mission changes directly to `main`.

## Forbidden operations

- Do not weaken, strengthen, replace, or reinterpret `TwoBaseReflectedLaurentEqualityAt`.
- Do not add `sorry`, `admit`, axioms, assumptions, typeclass hypotheses, normality, boundedness, RH, `Re rho = 1/2`, unit-radius assumptions, oriented fidelity as a premise, `CommonFactorWeldAt`, or an equivalent terminal premise.
- Do not use `H2BaseIndependentReflectionFactor` or `h2_iff_rh` as the proof.
- Do not change unrelated files.
- Do not manufacture mathematical content if proof plumbing is insufficient; report the exact gap instead.

## Commands / experiments

From `formalization/rh_gap_criterion`:

```bash
lake env lean RhGapCriterion/Round27GTwoBaseReflectedLaurentTDD.lean
grep -Rnw RhGapCriterion/Round27GTwoBaseReflectedLaurentTDD.lean -e sorry -e admit
```

Report `#print axioms` for:

- `RhGap.twoBaseReflectedLaurentEqualityAt_iff_baseChangeRatioEq`
- `RhGap.crossTransport_offdiag_eq_of_twoBaseReflectedLaurentEqualityAt`
- `RhGap.twoBaseReflectedLaurentEqualityAt_forces_critical`
- `RhGap.twoBaseReflectedLaurentEqualityAt_iff_critical`
- `RhGap.twoBaseReflectedLaurentEquality_iff_rh`

If the isolated module is green, run the relevant project/root build according to repository procedure. No numerical experiment is authorized or required.

## Raw output paths

- `/tmp/round27g_isolated_compile.log`
- `/tmp/round27g_axioms.log`
- `/tmp/round27g_relevant_build.log`
- `/tmp/round27g_audit.log`

## Verdict schema

Report exactly:

```text
HEAD_INITIAL =
HEAD_FINAL =
FILES_CHANGED =

ROUND27G_COMPILE =
ROOT_OR_RELEVANT_BUILD =

SORRY_COUNT =
ADMIT_COUNT =
NEW_AXIOMS =
AXIOM_LISTS =

REFLECTED_LAURENT_RATIO_DEFINED =
POINTWISE_TWO_BASE_EQUALITY_DEFINED =
BASE_CHANGE_RATIO_EQ_COMPILED =
CROSS_TRANSPORT_EQUALITY_COMPILED =
POINTWISE_FORCES_CRITICAL_COMPILED =
POINTWISE_IFF_CRITICAL_COMPILED =
GLOBAL_IFF_RH_COMPILED =
```

Codex may report only build, statement, replay, and audited-scope facts; it may not declare RH proved or closure certified.

## Commit / push requirements

If a repair is required, commit it. Under repository policy, also commit this mandatory versioned prompt, push directly to `main`, and verify:

- `HEAD_FINAL = origin/main`
- worktree clean
- `HEAD_INITIAL` is an ancestor of `HEAD_FINAL`
