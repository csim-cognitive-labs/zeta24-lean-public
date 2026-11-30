# RUN E26 CODEX — LOCAL VON MANGOLDT EXCLUSION NO-GO

## Objective

Test, at the exact raw cell `(p,m)`, whether equality of all local prime-side context can force equality of the two mirror-member atoms.

## Hypothetical pair

```text
rho = 1/2 + d + i gamma
rho_star = 1/2 - d + i gamma
d in {1/100,1/20,1/10,1/4}
```

This is a contradiction control, not an observed true zero.

## Data

```text
100 exact primes
m = 1,2,4,8
Lambda(p^m) = log(p)
same symbolic phase
same support, grammar context and pivot
ordered branches retained
```

## Forbidden

- no sums, cumulative energies, means, norms or smoothing;
- no floating arithmetic or approximation;
- no claim about observed zerohood;
- no new Lean;
- no universal no-go claim beyond the tested local premise set.

## Exact candidate implications

```text
same von Mangoldt weight -> same full atom
same support/grammar/pivot -> same full atom
exact tower coherence -> same full atom
```

Each implication is rejected if one exact real-prime cell preserves its premise while the two rational radial exponents differ.

## Required outputs

```text
results/RESULTS.json
results/REPORT.md
results/raw/LOCAL_VM_COUNTERMODELS.jsonl.gz
```

```text
EXPERIMENT_IS_PROOF_PREMISE = false
NEW_TERMINAL_LEAN = false
RH_PROVED = false
```
