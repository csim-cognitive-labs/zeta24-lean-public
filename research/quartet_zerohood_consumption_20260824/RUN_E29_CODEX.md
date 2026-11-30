# RUN E29 CODEX — FULL QUARTET ZEROHOOD CARRIER CONSUMPTION AUDIT

## Order

This file and the master hypotheses must be committed before execution. Run all registered subtests immediately afterward.

## Exact object

Four separate simple-zero principal-part carriers for the hypothetical quartet

```text
3/5 + i gamma
2/5 + i gamma
3/5 - i gamma
2/5 - i gamma
```

Each carrier has multiplicity `1` and residue `-1` for `-zeta'/zeta`.

## Population

```text
100 exact primes
m = 1,2,4,8
4 branches
```

## Hypotheses

### H29-A — carrier completeness

All zerohood, quartet-incidence and local prime fields remain reconstructible.

### H29-B — landing preservation

Multiplying the principal-part coefficient by the branch-local von Mangoldt atom preserves the exact radial and phase laws without summing branches.

### H29-C — equal mirror residues force equal landings

Test whether equal multiplicity/residue across reflected members forces their landed atoms to coincide.

### H29-D — termwise residue allocation

Test whether an individual entire von Mangoldt cell can carry the nonzero residue of the continued global channel.

### H29-E — quartet closure excludes OFF

Test whether simultaneous conjugation, reflection, residue equality and tower coherence force radial collapse.

## Forbidden

- no member sums, cumulants, energy totals, means, norms or smoothing;
- no floating arithmetic or approximation;
- no attribution of a global residue to a cell by definition;
- no claim beyond the five registered hypotheses;
- no new Lean and no RH claim.

## Outputs

```text
results/RESULTS.json
results/REPORT.md
results/raw/QUARTET_ZEROHOOD_CARRIER_LANDINGS.jsonl.gz
```
