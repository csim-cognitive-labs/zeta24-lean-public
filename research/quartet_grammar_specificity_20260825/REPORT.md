# X21 — Local grammar specificity kill test

Date: 2026-08-25

## Question

Can the terminal quartet defect be determined by a local grammar label alone, or by a fixed short return word alone?

## Test A — same edge, same gap, same transition

Fix the single prime edge:

```text
23 -> 29
gap = 6
Transform6 = tau55
```

Evaluate the same full-quartet OFF minus multiplicity-matched ON Perron-step observable for the fifteen reference heights.

Result:

```text
HEIGHTS = 15
DISTINCT_DEFECT_VALUES = 15
```

The values include both signs and span more than an order of magnitude.

Verdict:

```text
TRANSITION_LABEL_ALONE_DETERMINES_QUARTET_DEFECT = REFUTED
GAP_PLUS_TRANSITION_ALONE_DETERMINES_QUARTET_DEFECT = REFUTED
```

## Test B — same grammatical return word

Fix the return block:

```text
5 -> 7 -> 11
gaps = 2,4
word = tau51,tau15
start state = end state
```

Evaluate the same quartet OFF-vs-ON block observable for the fifteen heights.

Result:

```text
HEIGHTS = 15
DISTINCT_BLOCK_DEFECT_VALUES = 15
ZERO_VALUES = 0
```

Verdict:

```text
FIXED_RETURN_WORD_ALONE_DETERMINES_QUARTET_DEFECT = REFUTED
RETURN_TO_SAME_STATE_FORCES_ZERO = REFUTED
```

This is consistent with the exact Lean theorem `row_telescoping`: internal incidences telescope, so a short return word cannot erase the dependence on the zero member and on the block endpoints.

## Consequence

The final rigidity cannot be a lookup table of the form:

```text
transition -> allowed row value
pattern -> allowed row value
return word -> zero defect
```

A viable terminal object must retain at least:

```text
zero identity
height
quartet membership
ordered prime-edge provenance
gap/transition/pattern position
individual row contribution
```

The next search must therefore be on a JOINT zero × ordered-grammar assembly object, not on grammar labels in isolation.

`RIEMANN_HYPOTHESIS_PROVED = false`.
