# RUN E23 CODEX — VON-MANGOLDT × TOUR COHERENCE

## HEAD bootstrap

Repository: csim-cognitive-labs/neuro-symbolic-consensus
Branch: main only
Expected parent before execution: commit containing this prompt.

Run the bootstrap required by AGENTS.md and stop on divergence or dirty worktree.

## Master documents

Read the five masters before execution:
- docs/RH_STRATEGIE_SEMANTIQUE.md
- docs/RH_STRATEGIE_MATHEMATIQUE.md
- docs/RH_Hypotheses.md
- docs/RH_EXPERIMENTS.md
- docs/RH_METHODOLOGIE_SCIENTIFIQUE.md

## Objective

Execute the pre-registered finite falsification E23. Test whether pair positivity, signed pivot curvature, or odd-block alternation supplies a prime-specific non-compensation law.

## Authorized operations

- run research/von_mangoldt_tower_coherence_20260824/run_experiment.py
- write only under research/von_mangoldt_tower_coherence_20260824/results/
- update the experiment and hypothesis masters with exact bounded verdicts
- run Python syntax and deterministic replay checks
- commit and push directly to main

## Forbidden operations

- no new Lean object or theorem
- no RH closure claim
- no numerical result as a proof premise
- no modification of RH_METHODOLOGIE_SCIENTIFIQUE.md
- no claim of prime-specificity if integer or random controls pass
- no widening of a negative result beyond the exact metric tested

## Command

```bash
python3 research/von_mangoldt_tower_coherence_20260824/run_experiment.py \
  --output-dir research/von_mangoldt_tower_coherence_20260824/results
```

## Required outputs

- results/RESULTS.json
- results/raw/BRANCH_PRIME_LEVEL_TENSOR.csv
- results/REPORT.md

## Verdict schema

Report counts for positive, negative and zero curvature; positive, negative and zero alternating compositions; symmetry residual; positivity failures; and control comparisons.

```text
RIEMANN_HYPOTHESIS_PROVED = false
NEW_TERMINAL_LEAN = false
```
