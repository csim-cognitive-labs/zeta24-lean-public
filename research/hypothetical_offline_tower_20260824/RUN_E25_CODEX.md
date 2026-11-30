# RUN E25 CODEX — HYPOTHETICAL OFF-LINE ZERO IN THE RAW VM TOWER

## Bootstrap

Follow AGENTS.md on main. Read the five RH masters.

## Objective

Under the contradiction hypothesis rho=3/5+i gamma and mirror=2/5+i gamma, derive and replay exact branch-local von Mangoldt tower deformations at levels 1,2,4,8 without sums or floating arithmetic.

## Authorized

- run run_exact_offline_tower.py
- write only under research/hypothetical_offline_tower_20260824/results/
- update masters with exact results
- commit and push main

## Forbidden

- no claim that the hypothetical point is an observed true zero
- no sum, energy total, norm, approximation or floating arithmetic
- no new Lean
- no RH claim
- no assertion that higher levels are independent unless exact data prove it

## Command

```bash
python3 research/hypothetical_offline_tower_20260824/run_exact_offline_tower.py \
  --output-dir research/hypothetical_offline_tower_20260824/results
```

## Outputs

```text
results/RESULTS.json
results/REPORT.md
results/raw/HYPOTHETICAL_OFF_VM_TOWER.jsonl.gz
```

## Required assessment

State separately:

1. exact deformation of centered branch atoms;
2. exact deformation of full von Mangoldt atoms;
3. support/grammar/pivot invariance;
4. whether higher levels contain independent information;
5. what the tower adds to von Mangoldt;
6. whether a contradiction or prime-side exclusion is obtained.

```text
NEW_TERMINAL_LEAN = false
RH_PROVED = false
```
