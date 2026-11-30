# Naturality provenance audit — 2026-08-21

## Question

Can the terminal naturality/commutation law be derived from the already established cumulative rigidities:

- transported grammar support;
- transformed radial lift;
- mirror reciprocity;
- composition;
- exact grammatical return;
- common block/pivot provenance;
- stage persistence?

## Answer

Not from those properties alone.

The new independent Lean core exhibits the generic family

```text
T_d = D_d S
D_d = diag(R^-d, R^d)
```

in pair form and proves that for every `d`:

```text
return closes exactly;
reflection/reversal exchanges d and -d;
reversal is an involution.
```

For `d = 1` and every `R>1`, all those rigidities hold while reversal naturality fails.

Therefore no composition of ONLY those properties can prove criticality.

## Historical cross-check

This agrees with the scope of the existing project results:

- E10ED-9: the Harmonic Tower really transports the interval grammar by its support, but the grammar is transformed/distributed by stage rather than copied unchanged;
- E10ED-7: commutation is exactly discriminating, while involution/reciprocal product is not;
- Round26FI: pivot/reflection results prove covariance and shared member-sensitive central factors, but equality of reflected local defects is classified as target-strength rather than produced.

## Exact remaining producer type

The missing theorem is no longer an abstract `field33` or an unexplained branch equality. It must prove, from an independent property of the ACTUAL partnered transformed carrier, that grammatical reversal is an internal natural symmetry:

```text
partnered_transformed_transport_natural_under_grammar_reversal
```

with semantic content:

```text
S ∘ T_rho = T_rho ∘ S
```

and with provenance coming from the construction of the partnered interval/tower, not from `Re rho = 1/2` or any equivalent readout.

## Terminal closure already complete after that theorem

The new Lean layer proves the entire downstream chain:

```text
naturality at one scale R>1
-> radial defect = 0
-> Re rho = 1/2
```

and universally:

```text
partnered naturality for every true nontrivial zero
-> RiemannHypothesis.
```

It also records that the universal naturality interface is equivalent in force to RH, so it cannot be left as an unexplained premise in a claimed proof.
