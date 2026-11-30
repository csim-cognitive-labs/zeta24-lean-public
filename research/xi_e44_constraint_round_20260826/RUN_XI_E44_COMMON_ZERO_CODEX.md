# Mission Codex — XI × E44 COMMON-ZERO LOCK

Date : 2026-08-26

## Governing documents

Read first:

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
research/e44_database_20260826/E44_EXPERIMENT_DATABASE.json
research/xi_e44_constraint_round_20260826/RESULTS.json
research/xi_e44_constraint_round_20260826/SECOND_SERIES_RESULTS.json
```

No web research. Use only repository mathematics, Mathlib already imported by the project, and reproducible local calculations.

## Absolute prohibitions

Do NOT reopen:

```text
prime grammar mutation
local von Mangoldt rejection
same-prime contradiction
synthetic OFF as a true zero
mere tower deformation contradiction
```

Do not assume:

```text
Re rho = 1/2
A and G have no common zero
boundary degree is globally zero
A/G interlace globally
all zeros are simple
```

## Exact paper foundation to formalize

Let

```text
F(x,t)=riemannXi(1/2+x+i*t)
y=x^2
F=A(y,t)+i*x*G(y,t).
```

Formalize from existing xi functional equation and conjugation:

```text
F(-x,t)=conj(F(x,t))
Re F even in x
Im F odd in x
```

Define a mathematically clean `A` and an analytically extended quotient `G`.

Formalize the transformed Cauchy-Riemann identities on `x != 0`:

```text
2*A_y = G_t
A_t = -(G+2*y*G_y)
```

At a common zero `A=G=0`, `y>0`, prove for a simple xi zero:

```text
J(A,G)=2*A_y^2+2*y*G_y^2=|xi'|^2/(2*y)>0.
```

Then locate the Mathlib theorem/API giving positive local degree equal to multiplicity for a holomorphic zero, so the strategy does NOT require simplicity.

## E44 formalization

Formalize the extended contact chart where possible:

```text
Gamma=m*pi*q
B=m*pi*q/tan(pi*q*log L)  (q>0)
B=m/log L                 (q=0 boundary)
```

Prove on every regular finite chart:

```text
det d(B,Gamma)/d(L,q)<0.
```

Prove the boundary derivative sign at `q=0` separately.

No claim that the chart itself proves RH.

## Abstract closure theorem wanted

Construct an abstract theorem of the form:

```text
positive local degree of every common zero
+ zero boundary degree on a compact domain
-> no A/G common zero in that domain.
```

This theorem may use existing topological-degree/argument-principle APIs. It must NOT assume no common zero.

## Proof-search priorities after formalization

### P1 — H1 boundary degree

Audit whether repository boundary facts (critical-strip boundary nonvanishing, xi functional equation, real-axis facts, existing Hadamard/log-derivative estimates) can calculate the boundary degree independently.

If not, state the exact missing boundary statement. Do not rename it as a theorem.

### P1 — H2 interlacing

Using the PDE system, examine whether a first A/G collision as radial coordinate varies would force a tangency or degeneracy incompatible with the positive Jacobian/local degree.

Be careful: a transverse intersection is compatible with positive Jacobian, so do not falsely claim Jacobian positivity alone forbids collision.

### P1 — H4 TDD-to-theorem

The data show the truncated central jet predicts the sign of G through a second independent holdout. Search repository bounds capable of proving a uniform Taylor remainder on `0<=y<1/4`.

Candidate certificate must be finite and falsifiable. If no uniform tail bound exists, report that precisely.

### P2 — contour separation

Try to define matched zero curves and derive differential equations for their heights as functions of y by implicit differentiation. Compare A-zero and G-zero velocities using the CR PDE. The goal is a rigorous lower bound preventing their gap from closing.

## Required replay

Run:

```text
python research/xi_e44_constraint_round_20260826/run_xi_e44_constraints.py
```

Verify stored results or document any numerical drift.

## Required Lean audit

For every new theorem:

```text
SORRY = 0
ADMIT = 0
NEW_AXIOM = 0
#print axioms = only inherited standard allowed axioms
```

Run the narrow modules first, then full build if repository state permits.

## Success outcomes

### A — genuine closure progress

A compiled theorem deriving a zero boundary degree or preserved interlacing statement from independent existing facts, not from RH-strength premises.

### B — exact remaining lock

If closure fails, produce a theorem-level reduction showing exactly which boundary/interlacing/tail statement remains and why it is not currently derivable.

## Update obligations

Update all five master documents and the E44 JSON database with:

```text
what compiled
what failed
which hypothesis survived/refuted
whether a new holdout is needed
RIEMANN_HYPOTHESIS_PROVED = false unless unconditional closure really compiles
```
