# Mission Codex — XI/A-G budget × RvM × prime-density TDD bridge

Date : 2026-08-26

## Objective

Do **not** change the active XI/E44 common-zero strategy. Add three independent constraints around it:

1. an external asymptotic on-line-zero budget from `anthropics/zeta-23-lean`;
2. the existing Riemann–von Mangoldt zero-count scale in this repository;
3. rigorous prime-density decay only if an exact Mathlib/repository theorem is available.

The final research socket must remain exactly:

```text
boundaryDegree(T) : Nat
(boundaryDegree(T) : Real) <= C * remainder(T)
remainder(T) -> 0
```

Do not assume this inequality. Reverse-engineer it by TDD only after all independently proved infrastructure compiles.

## Governing files

Read first:

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
research/e44_database_20260826/E44_EXPERIMENT_DATABASE.json
research/e44_database_20260826/E44_BUDGET_RVM_DENSITY_EXTENSION.json
research/xi_e44_budget_rvm_prime_density_20260826/RESULTS.json
research/xi_e44_budget_rvm_prime_density_20260826/REPORT.md
```

No general web research.

## External source audit

The user explicitly requested consideration of:

```text
https://github.com/anthropics/zeta-23-lean
```

Do not import it blindly into the current project: its published toolchain is Lean 4.33.0-rc2 while this repository is pinned to v4.31.0.

Audit only exact source statements needed:

```text
Theorem A / two_thirds_on_critical_line
Theorem D / Montgomery-Taylor on-line proportion
Zeta23/ZeroSide/TightMult.lean :: lemmaR_tight
```

Required semantic verdict to preserve:

```text
external on-line fraction = useful budget
external rank/trace tightness = no-go for aggregate-only closure
external theorem != locally compiled theorem until port/replay succeeds
```

If a minimal port is feasible without large dependency migration, create a separate adapter module. Otherwise keep the external theorem as sourced external evidence and compile only our abstract consequences.

## Phase 0 — repository state

Run and report:

```bash
git status --short
git branch --show-current
git rev-parse HEAD
git rev-parse origin/main
```

Work on `main` only under repository rules.

## Phase 1 — compile the two new modules FIRST

Compile individually:

```bash
cd formalization/rh_gap_criterion
lake env lean RhGapCriterion/XiAGBudgetAndDensityBridge.lean
lake env lean RhGapCriterion/XiAGAggregateBudgetNoGo.lean
```

Files:

```text
RhGapCriterion/XiAGBudgetAndDensityBridge.lean
RhGapCriterion/XiAGAggregateBudgetNoGo.lean
```

Allowed repairs in this phase:

```text
type inference
casts
namespace/API names
linarith/nlinarith/field_simp details
imports strictly required by existing Mathlib
```

Forbidden repairs:

```text
new axioms
sorry
admit
new mathematical hypotheses that strengthen the statements
assuming RH
assuming global zero boundary degree
assuming global A/G interlacing
```

For every theorem run `#print axioms` and record the result.

## Phase 2 — formalize the safe budget chain

Use or refine the new abstract module to compile the exact implications:

```text
c * total <= onLine
-> offLine <= (1-c) * total

2 * pairMass <= offLine
-> 2 * pairMass <= (1-c) * total

degreeMass <= pairMass
-> 2 * degreeMass <= (1-c) * total
```

Specialize algebraically to `c = 2/3 - epsilon` without importing the external theorem:

```text
6 * degreeMass <= (1 + 3*epsilon) * total.
```

This specialization is a conditional implication. It does not assert the Anthropic premise inside our toolchain.

## Phase 3 — instantiate Riemann–von Mangoldt from CURRENT repository

Audit:

```text
RhGapCriterion/P4Port/IEANTN/KadiriZeroCounting.lean
RhGapCriterion/ZetaZeroCountingCrude.lean
```

Find the strongest already compiled theorem that provides a usable upper bound for the multiplicity-compatible zero count in a window or cumulative interval.

Create a nonterminal adapter module, suggested name:

```text
RhGapCriterion/XiAGRiemannVonMangoldtBudget.lean
```

Goal shape only:

```text
on-line-fraction premise
+ current-repo zero-count majorant
-> explicit upper bound on possible A/G common-zero degree mass.
```

Do not state that the bound tends to zero. It generally does not.

## Phase 4 — audit rigorous prime-density API

Search only Mathlib already pinned / current repository for an exact theorem equivalent or sufficient to:

```text
pi(x)/x -> 0
```

or the stronger PNT scale:

```text
pi(x) ~ x/log x.
```

Do not formalize "prime gaps increase" or pointwise density monotonicity.

If such a theorem exists in the current toolchain:

1. define a concrete `primeDensity : Real -> Real` or suitable sequence/function;
2. prove `DecaysToZeroAtInfinity primeDensity`;
3. instantiate `scaled_density_eventually_lt_one`.

If no convenient theorem exists, report the exact API obstruction and leave `DecaysToZeroAtInfinity` abstract. Do not add an axiom.

## Phase 5 — compile the integer quantization closure

The following chain must compile unconditionally from its explicit hypotheses:

```text
remainder(T) -> 0
boundaryDegree(T) : Nat
boundaryDegree(T) <= C*remainder(T)
-> eventually boundaryDegree(T)=0.
```

Also compile the finite-prefix/tail assembly:

```text
prefix degree=0
+ eventual degree=0
-> degree=0 everywhere.
```

This is intentionally the part of the final closure that does NOT require discovering the missing analytic inequality.

## Phase 6 — connect to current XI/E44 boundary infrastructure

Audit, do not reinvent:

```text
RhGapCriterion/P4Port/Analysis/SpecialFunctions/CompletedXi.lean
RhGapCriterion/P4Port/NumberTheory/LSeries/RiemannZetaHadamard.lean
RhGapCriterion/ZetaHorizontalLogDerivBoundP4_4c.lean
RhGapCriterion/ZetaHorizontalLogDerivBoundP4_4cContract.lean
RhGapCriterion/Round26FMXiLocalReflectionAudit.lean
```

Important existing fact:

```text
for every large H there exists T in (H,H+1)
that avoids zero ordinates and controls logDeriv xi on a horizontal segment.
```

Audit whether the actual bound can be normalized into a quantity that tends to zero after inserting the E44/contact boundary expression.

Current warning: the existing raw horizontal log-derivative bound grows like a positive power of H. Do not call it decaying before a genuine normalization is proved.

## Phase 7 — TDD REVERSE ENGINEERING OF THE LAST ARROW

Only now run TDD.

### Target

Find the smallest exact boundary observable `R(T)` for which data suggest BOTH:

```text
R(T) -> 0
boundaryDegree(T) <= C * R(T).
```

### Candidate raw ingredients

Use only quantities already in the project:

```text
horizontal xi log derivative
Hadamard near/far zero sums
Riemann-von Mangoldt count / local zero count
E44 boundary Jacobian/contact scale
von Mangoldt / Chebyshev prime-side terms
PNT prime-density scale if formally available
A/G boundary values
```

### Mandatory ablations

Test at least:

```text
A. zero-count term alone
B. prime-density term alone
C. logDeriv xi normalization alone
D. E44 contact Jacobian normalization alone
E. prime-density * zero-budget naive product
F. combinations after cancellation of leading RvM scale
```

The stored experiment already refutes E as a decaying scale model. Reproduce that verdict.

### Data split

Do not train and certify on the same windows.

Suggested:

```text
TRAIN windows       : first half of computed height boxes
HOLDOUT windows     : second half
SECOND HOLDOUT      : newly generated larger-height windows
```

### Success criterion for TDD candidate

A candidate is retained only if:

1. it decreases on train and both holdouts;
2. its degree upper-bound ratio remains uniformly bounded;
3. ablation identifies the leading cancellation responsible for decay;
4. it has an analytic expression that can plausibly be proved from existing Lean theorems.

No fitted curve alone is accepted.

## Phase 8 — interlacing control with RvM scale

Replay:

```bash
python research/xi_e44_budget_rvm_prime_density_20260826/run_budget_rvm_density.py
```

Verify the stored sections `x=.05,.25,.45`, `t=10..120` and the positive A/G gap relative to RvM mean spacing.

This is only a control for H2/H14. Do not promote it to a theorem.

## Phase 9 — aggregate tightness no-go

Keep `XiAGAggregateBudgetNoGo.lean` as an explicit methodological theorem.

If you port a minimal exact signature equality motivated by `lemmaR_tight`, prove only what the external theorem actually supports. Do not claim their pair-block is definitionally our A/G common-zero representation unless you build that bridge.

## Phase 10 — leave exactly one TDD socket

The ideal end-state of this mission is:

```text
[compiled] XI/E44 A/G definitions and local positive degree
[compiled] external-budget algebra interface
[compiled] RvM absolute budget adapter
[compiled] integer quantization theorem
[compiled] finite-prefix + analytic-tail assembly
[compiled if available] rigorous prime-density decay
[OPEN ONLY] boundaryDegree(T) <= C * remainder(T)
[OPEN ONLY] proof that the chosen remainder tends to zero if not already compiled
```

If the remainder decay compiles too, leave only the degree-bound inequality open.

This single theorem/premise is the object to reverse-engineer next. Do not create a terminal RH theorem around an unproved socket.

## Phase 11 — root imports only AFTER narrow compile

After both current new modules and any new adapters compile individually, add them to:

```text
RhGapCriterion.lean
```

Then run:

```bash
lake build RhGapCriterion
```

If full build is blocked by unrelated repository state, report that separately; narrow compile remains mandatory.

## Phase 12 — audits

Required:

```text
SORRY_COUNT = 0 in new files
ADMIT_COUNT = 0 in new files
NEW_AXIOMS = 0
#print axioms = only inherited standard axioms
```

Also record:

```text
HEAD_INITIAL
HEAD_FINAL
FILES_CHANGED
NARROW_COMPILE_RESULTS
FULL_BUILD_RESULT
ANTHROPIC_MINIMAL_PORT = yes/no
RVM_ADAPTER = compiled/not compiled
PRIME_DENSITY_DECAY = compiled/API_missing
TDD_LAST_SOCKET = exact theorem statement
RIEMANN_HYPOTHESIS_PROVED = false unless unconditional closure is truly obtained
```

## Phase 13 — document update

Update the five master documents and JSON extension with actual compile outcomes. Never change `SOURCE_ADDED_NOT_KERNEL_REPLAYED` to `LEAN_PROVED` without replay.
