# RUN E24 CODEX — EXACT RAW VON-MANGOLDT CHAIN

## Bootstrap

Repository: csim-cognitive-labs/neuro-symbolic-consensus
Branch: main only
Follow AGENTS.md bootstrap and stop on divergence or dirty worktree.

## Masters

Read the five RH masters before execution.

## Objective

Audit an exact, branch-preserving von Mangoldt chain from raw atom through tower, grammar context and pivot incidence without any sum, cumulative quantity, energy total, approximation or lossy projection.

## Authorized

- run run_exact_audit.py
- write only under research/von_mangoldt_raw_chain_20260824/results/
- update RH_Hypotheses.md and RH_EXPERIMENTS.md with exact verdicts
- Python syntax/replay checks
- commit and push main

## Forbidden

- no new Lean
- no sum or cumulative operation in the load-bearing chain
- no floating arithmetic
- no zerohood claim from synthetic OFF controls
- no negative verdict on the raw route from a lossy projection
- no change to the methodology after seeing results
- no RH claim

## Command

```bash
python3 research/von_mangoldt_raw_chain_20260824/run_exact_audit.py \
  --output-dir research/von_mangoldt_raw_chain_20260824/results
```

## Outputs

```text
results/RESULTS.json
results/REPORT.md
results/raw/RAW_VM_ATOMS.jsonl.gz
results/raw/ENRICHED_VM_TOWER_CHAIN.jsonl.gz
```

## Verdict

Report exact preservation failures, reconstruction failures, raw duplicates and exact collisions for each destructive projection.

```text
NEW_TERMINAL_LEAN = false
RH_PROVED = false
```
