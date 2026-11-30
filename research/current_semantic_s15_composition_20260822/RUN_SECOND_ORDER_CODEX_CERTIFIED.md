# CERTIFIED SECOND-ORDER S15 RUN — FINAL ENTRY POINT

This file is the ONLY entry point for the next Codex run.

## BOOTSTRAP — DO NOT STOP MERELY BECAUSE LOCAL MAIN IS STALE

The previous run stopped because the local checkout was behind `origin/main`.  The remote
`AGENTS.md` has now been corrected to distinguish a harmless stale checkout from a true
divergence.

Before reading the local copy of this file, execute:

```bash
git fetch origin main
git status --short
git branch --show-current
git rev-parse HEAD
git rev-parse origin/main
git show origin/main:AGENTS.md | sed -n '1,80p'
```

If and only if:

```text
worktree clean
branch = main
local HEAD is an ancestor of origin/main
```

then this is an explicitly authorized pre-tour synchronization operation:

```bash
git merge-base --is-ancestor HEAD origin/main
git merge --ff-only origin/main
```

Then verify:

```bash
git status --short
git rev-parse HEAD
git rev-parse origin/main
```

Require `HEAD = origin/main`, and only THEN record `HEAD_INITIAL` and begin the tour.

Stop only for dirty worktree, non-main branch, true divergence/local-ahead history, or failed
fast-forward.  A clean stale checkout is NOT a stop condition.

## PRIMARY RUN

Execute in full:

```text
research/current_semantic_s15_composition_20260822/RUN_SECOND_ORDER_CODEX.md
```

All rules in that file and in:

```text
docs/RH_PROTOCOL_FERMETURE_CERTIFICATION.md
```

are mandatory.

## OPENAI-AUTHORED C7-B/C7-C MODULE NOW PRESENT

In addition to `FullyAlignedFirstReturnGrammarSupport.lean`, the current `main` now contains:

```text
RhGapCriterion/SemanticTransportClosure20260821/FullyAlignedIntegratedFirstReturnCurl.lean
```

and it is imported by the root spine.

Compile and audit it before attempting any further closure inference.

The intended mathematical content MUST remain exactly:

```text
K = finish - start
lastOffset = K - 1
start + lastOffset = last

all relative interior grammar weights vanish
relative last weight = - relative first weight

grammarVoiceRow zero start K - grammarVoiceRow mirror start K
  = grammarWeight start 0
      * (sourceRowDifference first - sourceRowDifference last)

firstReturnTotalCurl
  = sourceRowDifference first - sourceRowDifference last

therefore

grammarVoiceRow zero start K - grammarVoiceRow mirror start K
  = grammarWeight start 0 * firstReturnTotalCurl
```

No zero-curl law or endpoint equality is allowed.

Technical Lean corrections may be made only if all theorem types and semantic objects are
preserved exactly.  If an OpenAI-authored theorem is mathematically false as written, stop that
theorem and report the exact reason rather than weakening it.

After compile, the next scientific question is NOT whether grep finds a consumer.  It is:

```text
Does CURRENT S0-S14 provide a second independent computation of
firstReturnTotalCurl or of the same grammarVoiceRow difference?
```

Test AV/BG/H3/Perron/carrier/lift/rectangle and exact closed forms on the SAME zero/block/cutoff.

If no second computation is derived, status is `DERIVED_UNCONSUMED` / `UNDECIDED`, never
`DOES_NOT_CLOSE`.

## SOURCE-REPLAY GATE FOR ANY TERMINAL CANDIDATE

If any theorem/lemma becomes load-bearing in a candidate `hoff -> False` derivation, classify it.

If it is historical, predates the current same-object/same-event repairs, or has not already been independently re-audited for the exact current semantic use, perform a SOURCE REPLAY.

For each such theorem `H`:

```text
SOURCE_REPLAY_THEOREM = H
SOURCE_REPLAY_ORIGINAL_TYPE =
SOURCE_REPLAY_SEMANTIC_MEANING =
SOURCE_REPLAY_PRIMITIVE_INPUTS =
SOURCE_REPLAY_FORBIDDEN_DEPENDENCIES = H and all descendants that logically depend on H
```

Create a temporary/fresh Lean `example` or audit module that reconstructs the exact load-bearing conclusion of `H` from lower-level audited sources ONLY.

The replay MUST NOT use:

```text
H itself
aliases of H
terminal descendants of H
any theorem whose proof transitively uses H if that would make the replay circular
new hypotheses
weakened semantic object
```

The replay must preserve:

```text
same true zero
same mirror
same height/multiplicity when relevant
same prime block
same cutoff
same orientation
same member identity
same transformation provenance
```

Then report:

```text
SOURCE_REPLAY_COMPILES = true/false
SOURCE_REPLAY_MATHEMATICALLY_JUSTIFIED = true/false
SOURCE_REPLAY_SAME_OBJECT = true/false
SOURCE_REPLAY_USES_TARGET_PREMISE = true/false
SOURCE_REPLAY_RESULT = PASS / HISTORICAL_IMPLEMENTATION_RISK / FAIL
```

A compile success alone is not enough: explain the mathematical derivation independently.

If the exact statement cannot be replayed from its audited lower-level sources, then any terminal derivation depending on it receives:

```text
LEAN_ONLY_CLOSURE_SUSPECT = true
CLOSURE_CERTIFIED = false
```

and terminal certification STOPS.

If replay reveals that the old theorem's Lean statement is stronger than the semantic fact it was intended to represent, report:

```text
HISTORICAL_THEOREM_OVERSTRENGTH = true
```

and identify the exact extra information.

If replay reveals an impossible/empty context, wrong rank identification, row-blind/row-sensitive confusion, hidden target-strength field, or definition manufactured to satisfy the conclusion, report the exact source.

## CLOSURE CAUSALITY TEST

For a candidate closure, after replaying all risky load-bearing sources, identify the FIRST load-bearing scientific implication in the explicit proof chain that is false in an otherwise OFF-compatible model or that creates incompatible independent descriptions.

Report:

```text
CAUSAL_CONTRADICTION_STEP =
LEFT_DERIVATION =
RIGHT_DERIVATION =
WHY_INDEPENDENT =
WHY_INCOMPATIBLE_UNDER_HOFF =
```

If this cannot be stated clearly, the result is not closure-certified.

## NON-CLOSURE CAUSALITY TEST

To certify that a proposal does NOT close, it is not enough to fail to find `False`.

You must satisfy N1/N2/N3 of `RH_PROTOCOL_FERMETURE_CERTIFICATION.md` and identify exactly which full-premise model witnesses non-implication.

Otherwise:

```text
NONCLOSURE_CERTIFIED = false
STATUS = UNDECIDED or DERIVED_UNCONSUMED
```

## FINAL AUTHORITY LIMIT

Even if a Lean theorem `hoff -> False` compiles after all replay checks, Codex must still report:

```text
LEAN_TERMINAL_DERIVATION_FOUND = true
CLOSURE_CERTIFIED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

and return the complete causal certificate for external scientific audit.

Do not update semantic/mathematical masters to claim closure.
