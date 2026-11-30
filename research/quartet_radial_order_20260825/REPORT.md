# X22 — Radial-order loss under mirror aggregation

Date: 2026-08-25

## Question

What information is lost when the two radial members of a same-height half-quartet are aggregated before the terminal contradiction?

For each of the fifteen reference heights and its aligned canonical prime edge, intervene with

```text
beta_plus  = 1/2 + d
beta_minus = 1/2 - d
```

for `d = .1, .05, .02, .01, .005`.

Two observables are compared.

### Individual mirror difference

Keep the two member rows separate and measure the difference between their exact Perron prime-edge contributions.

### Full quartet symmetric difference

Add both radial members and both conjugates, then compare with the multiplicity-matched critical collapse.

## Result

Using the two smallest interventions `.01` and `.005`, the empirical log-log exponent is:

```text
individual mirror difference:
  min slope  = 1.0000235864
  max slope  = 1.0002765304
  mean slope = 1.0001632069

full quartet OFF - ON:
  min slope  = 2.0000114916
  max slope  = 2.0001251423
  mean slope = 2.0000808916
```

The normalized quantities are correspondingly stable:

```text
individual difference / d       -> approximately constant
full quartet symmetric defect/d² -> approximately constant
```

## Interpretation

The member-sensitive mirror difference retains the first-order radial perturbation.

When the two reflected members are added symmetrically, the first-order terms cancel and the surviving OFF-vs-ON difference begins at second order.

Adding the conjugate height makes the result real but does not restore the lost first-order term.

Verdict:

```text
INDIVIDUAL_MIRROR_DIFFERENCE = FIRST_ORDER_IN_RADIAL_DEFECT
FULL_QUARTET_SYMMETRIC_DIFFERENCE = SECOND_ORDER_IN_RADIAL_DEFECT
MIRROR_AGGREGATION_SUPPRESSES_FIRST_ORDER_INFORMATION = CONFIRMED_ON_15_EDGES
```

This is the strongest current methodological reason to preserve four individual quartet rows until the final contradiction. It also explains why low-order collective certificates can become nearly blind to an OFF quartet placed very close to the critical line.

This experiment is not an RH proof.
