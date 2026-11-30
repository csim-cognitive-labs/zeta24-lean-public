# SECOND-ORDER S15 CODEX RUN — STRICT CLOSURE CERTIFICATION

Execute this file as the single entry point.

## 0. Absolute authority

The CURRENT semantic strategy S0-S15 remains the sole active workstream.

Read first, in this order:

```text
CLAUDE.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE_AUDIT_VALIDATION_THEOREMES.md
docs/RH_PROTOCOL_FERMETURE_CERTIFICATION.md
docs/RH_Hypotheses.md
research/current_semantic_s15_composition_20260822/RUN_NEXT_CODEX.md
```

The closure-certification protocol is mandatory and overrides any looser wording in older prompts.

DO NOT activate historical reserve routes, Gemini proposals, Weil-inertia reserve routes, or a new strategy.
DO NOT invent a unique lock.
DO NOT interpret `NO_EXISTING_CONSUMER` as impossibility.
DO NOT certify closure or non-closure from Lean compilation alone.

Synchronize:

```bash
git fetch origin main
git switch main
git merge --ff-only origin/main
git status --porcelain
git rev-parse HEAD
git rev-parse origin/main
```

Require:

```text
WORKTREE_CLEAN_AT_START = true
HEAD = origin/main
```

Record `START_HEAD`.

## 1. Your scientific decision power is intentionally restricted

You MAY:

```text
compile
fix strictly technical Lean plumbing when theorem statements and semantic objects remain identical
instantiate exact theorems
construct symbolic/numeric/exact-model tests
find a candidate hoff -> False derivation
construct an exact countermodel to a candidate type
trace dependencies
```

You MAY NOT unilaterally output any of these as true:

```text
CLOSURE_CERTIFIED = true
NONCLOSURE_CERTIFIED = true
CURRENT_STRATEGY_REFUTED = true
RIEMANN_HYPOTHESIS_PROVED = true
```

If Lean derives `hoff -> False`, the maximum immediate status is:

```text
LEAN_TERMINAL_DERIVATION_FOUND = true
CLOSURE_CERTIFIED = false
```

You must then perform the complete causal audit in §10 below.

If no consumer is found, the only allowed scientific classification is:

```text
DERIVED_UNCONSUMED
or
UNDECIDED
```

Never `DOES_NOT_CLOSE` unless §9 provides an exact proof of non-closure.

## 2. Compile OpenAI's C7 module without weakening it

Source:

```text
RhGapCriterion/SemanticTransportClosure20260821/FullyAlignedFirstReturnGrammarSupport.lean
```

Expected statements:

```text
last + 1 = finish
all strict interior prime states have the same opposite residue
all strict interior grammar weights = 0
p(start+1)%6 = p(last)%6
grammarWeight last 0 = - grammarWeight start 0
start weight != 0
last weight != 0
sum mixedCurl telescopes to endpoint rowDifference difference
```

These must remain consequences of FIRST-return minimality + two-state mod-six grammar + H11 only.

Technical fixes allowed only for:

```text
namespace qualification
Nat arithmetic / omega
casts
Finset rewriting
rw/simp/ring/linarith on already-named mathematical facts
```

Forbidden technical "fixes":

```text
new hypotheses
weaker conclusions
changed zero/mirror/block/start/finish
added target-strength premise
changed definition designed to make theorem true
sorry/admit/axiom
```

If any theorem is mathematically false as stated, STOP that theorem and provide the exact counterexample/reason. Do not weaken it.

After targeted compile run root:

```bash
cd formalization/rh_gap_criterion
lake build
```

Audit `#print axioms` on every new C7 theorem.
Allowed only:

```text
propext
Classical.choice
Quot.sound
```

## 3. Mandatory proposal card before attempting to close C7

Before drawing any closure or non-closure conclusion, write:

```text
CANDIDATE_ID = C7_FIRST_RETURN_INTEGRATED_H11
SEMANTIC_SENTENCE =
MATHEMATICAL_STATEMENT =
WHY_IT_COULD_CLOSE =
TARGET_CONTRADICTION =
INPUT_RIGIDITIES =
COMMON_OBJECT =
INDEPENDENT_CALCULATION_EXPECTED =
KNOWN_COUNTERCONTROLS =
```

`WHY_IT_COULD_CLOSE` must describe an actual contradiction mechanism, e.g. two independent calculations of the same quantity with incompatible outputs. An enumeration of strong lemmas is insufficient.

## 4. C7-A — exact first-return support

Independently verify the mathematics, not by citing compilation:

Because `finish` is the FIRST return to the start residue and prime states are `1` or `5` mod 6,

```text
start : a -> b
strict interior : b -> b
last : b -> a
```

Therefore exactly two change edges occur in `[start,finish)`, and the endpoint grammar weights are nonzero and opposite.

Record the mathematical derivation before citing Lean theorem names.

## 5. C7-B — full grammarVoiceRow endpoint collapse

Let

```text
K := finish - start
```

Derive, with correct indexing, the exact theorem equivalent to:

```text
grammarVoiceRow zero start K - grammarVoiceRow mirror start K
  = (grammarWeight start 0 : C)
      * (sourceRowDifference zero mirror start 0
         - sourceRowDifference zero mirror start (K-1))
```

Requirements:

* same `X.zero`, `X.mirror`, `X.start`, `X.finish`, `X.last`;
* prove relative-last offset arithmetic;
* explicitly eliminate every interior term using zero grammar weight;
* explicitly use endpoint weight opposition;
* do not assume equality/inequality of endpoint row differences.

If derived without a new premise, it may be committed.

## 6. C7-C — integrate H11 across the same first return

Use `mixedCurl_sum_telescope` to derive:

```text
SUM_CURL_FIRST_RETURN
 = sourceRowDifference(first edge)
   - sourceRowDifference(last edge)
```

Then derive, if correct:

```text
grammarVoiceRow zero start K - grammarVoiceRow mirror start K
 = (grammarWeight start 0 : C) * SUM_CURL_FIRST_RETURN
```

DO NOT infer:

```text
SUM_CURL_FIRST_RETURN = 0
endpoint row differences equal
endpoint row differences unequal
```

without a separate theorem.

## 7. Mandatory experiment / exact-model characterization for C7

Before any negative verdict about C7, produce at least one characterization in the report.

Required minimum:

### E-C7-1 symbolic support check

Instantiate the first-return grammar algebra on an exact symbolic pattern

```text
(a,b,b,...,b,a)
```

and verify explicitly that the grammar weights are

```text
(w,0,...,0,-w).
```

### E-C7-2 concrete prime-return sanity check

Find at least one actual prime first-return block in the repository's canonical prime history and list:

```text
prime ranks
prime residues mod 6
gap family labels
grammar weights
```

Verify the C7 support formula numerically/computationally.

This experiment is a semantic sanity check only and MUST NOT become a proof premise.

If attempting to refute a stronger C7 inference such as `SUM_CURL != 0`, construct an exact model satisfying every premise of that stronger inference or leave status `UNDECIDED`.

## 8. C7-D — test AV without invalid norm reasoning

AV gives strict increase of vertex norms:

```text
||reflectedResidueDifference zero (p n)||
```

through the defect tail.

Test whether existing exact identities prove any of:

```text
sourceRowDifference(first) != sourceRowDifference(last)
SUM_CURL_FIRST_RETURN != 0
grammarVoiceRow zero start K != grammarVoiceRow mirror start K
```

Hard prohibition:

```text
strict increase of vertex norms
DOES NOT by itself imply unequal complex edge increments.
```

If no exact implication is found, report:

```text
C7_AV_TO_TOTAL_CURL = UNDECIDED / NOT_DERIVED_IN_CURRENT_CORPUS
```

not `C7_DOES_NOT_CLOSE`.

## 9. Exact non-closure certification rules

You may declare a candidate inference `NONCLOSURE_CERTIFIED` ONLY if you provide one of:

```text
N1 exact countermodel satisfying ALL exact candidate premises and negating its terminal conclusion
N2 formal theorem of non-implication through an exact model family
N3 proof that candidate information is exactly identical to a known nonterminal quantity PLUS exact countercontrol satisfying all premises
```

For every proposed countermodel report:

```text
EXACT_PREMISE_1 = satisfied/proof
...
EXACT_PREMISE_N = satisfied/proof
TRUE_ZERO_SPECIFIC_PREMISES = satisfied/not satisfied
SAME_OBJECT_PREMISES = satisfied/not satisfied
TARGET_CONCLUSION = false/proof
```

If a generic complex point does not satisfy true-zero-specific premises, it cannot certify non-closure of the true-zero proposition.

The following are NEVER non-closure proofs:

```text
NO_EXISTING_CONSUMER
negative grep
build pass with no False
identity obtained after rewriting
sub-package countermodel missing some current rigidities
numerical absence of contradiction
```

## 10. If Lean finds hoff -> False: mandatory causal audit

DO NOT universalize and DO NOT update master documents yet.

First factor the terminal proof into:

### A. Pure contradiction core

Produce an explicit minimal-readable core:

```lean
closure_core
  (P1 : Prop1)
  ...
  (Pn : Propn) : False
```

### B. Offline instantiation

Produce separately:

```lean
closure_inputs_from_offline
  (rho : trueZero)
  (hoff : rho.re != 1/2) : Prop1 ∧ ... ∧ Propn
```

### C. Load-bearing dependency table

For every `Pi`:

```text
PI_NAME =
PI_EXACT_TYPE =
PI_MATHEMATICAL_MEANING =
PI_SOURCE_THEOREM =
PI_SOURCE_FILE =
PI_USES_HOFF =
PI_IMPLIES_CRITICALITY_ALONE =
PI_CRITICALITY_IMPLIES_IT =
PI_TRUE_IN_GENERIC_OFFLINE_MODEL =
PI_TRUE_ZERO_SPECIFIC =
PI_SAME_OBJECT_PROOF =
PI_LOAD_BEARING =
```

### D. Transitive source audit

For every load-bearing source theorem, inspect its exact Lean type, definitions and provenance.

Specifically detect whether closure originates from:

```text
an impossible/empty context
a constructor field already encoding criticality
a definition manufactured to satisfy the target equality
a prior theorem with a hidden target-strength premise
a historical theorem that predates same-object repairs and is semantically weaker/incorrect
a wrong rank/index identification
a row-blind object used as row-sensitive
a hidden equality created by an overstrong simp lemma
an unjustified cast/division/nonzero assumption
```

### E. Vacuity test

Prove explicitly:

```text
true zero + hoff -> Nonempty(the exact terminal context)
```

### F. Automation audit

Rewrite the terminal proof in explicit audit form.

No global `aesop` or `simp_all` over the scientific context is accepted as terminal certification.
`omega`, `linarith`, `ring`, `simp` may solve isolated arithmetic/algebra only after the scientific facts are explicitly named.

### G. Ablation test

For each `Pi`, test whether the contradiction remains without it. Identify an actual load-bearing subset.

After A-G, output only:

```text
LEAN_TERMINAL_DERIVATION_FOUND = true
CLOSURE_CERTIFIED = false
CLOSURE_CERTIFICATE_READY_FOR_EXTERNAL_AUDIT = true/false
```

Do NOT output `RIEMANN_HYPOTHESIS_PROVED = true`.

## 11. C8 — strict right-half barycentric bound

Prepare a separate proposal card:

```text
CANDIDATE_ID = C8_STRICT_RIGHT_HALF_BARYCENTRIC_BOUND
WHY_IT_COULD_CLOSE =
TARGET_CONTRADICTION =
```

Audit whether, from the exact finite support,

```text
1/2 < Re rho < 1
order(rho) > 0
```

derives under nonempty support:

```text
0 < D_right(T) < (1/2) * N'(1/2,T).
```

If valid, implement it without new premises and derive the exact weighted/unweighted rectangle comparison.

Before claiming that C8 does not close, characterize it on at least one exact finite symbolic support and explain whether both sides are merely two summaries of the same zero set.

If no independent consumer exists:

```text
C8_RESULT = DERIVED_UNCONSUMED
```

not `NONCLOSURE_CERTIFIED`.

## 12. Joint C1-C8 recomposition

Actively substitute:

```text
C1 lift <-> unweighted rectangle
C5/C8 weighted defect <-> weighted rectangle
C7 first-return support <-> integrated H11
C3 Perron/carrier
C6 metric hyperbolicity
```

Search only for SAME-OBJECT intersections.

For every proposed closing implication create a candidate card before testing it.

If an implication fails, do not close it scientifically unless §9 is satisfied.

## 13. Old theorem risk audit when a candidate becomes load-bearing

Any prior theorem used in a terminal candidate must be classified:

```text
SEMANTICALLY_AUDITED
MATHEMATICALLY_INDEPENDENT
LEAN_FAITHFUL
TARGET_READOUT_ONLY
GENERIC_CONTROL
HISTORICAL_IMPLEMENTATION_RISK
```

If the theorem predates the current same-event/same-object repairs, inspect whether its statement actually preserves the required provenance before accepting it as load-bearing.

If a closure depends on a historically weak theorem, STOP terminal certification and report it.

## 14. Commit policy

You may commit/push ONLY:

```text
strictly technical compile fixes preserving theorem statements
new nonterminal C7/C8 derived theorems whose semantics are independently checked
exact experiment/support files clearly marked non-premise
```

You may NOT commit/push:

```text
master status claiming RH proved
semantic strategy change
terminal closure certification
route rejection/nonclosure certification without exact proof
```

## 15. Required final report

```text
START_HEAD =
FINAL_HEAD =
ROOT_FULL_BUILD =
WORKTREE_CLEAN =
SORRY =
ADMIT =
NEW_AXIOMS =
ALLOWED_AXIOMS_ONLY =

C7_MODULE_COMPILED =
C7_SEMANTICALLY_VALID =
C7_PROPOSAL_CARD_COMPLETE =
C7_EXPERIMENT_CHARACTERIZATION_COMPLETE =
FIRST_RETURN_ONLY_ENDPOINT_CHANGES =
INTERIOR_GRAMMAR_WEIGHTS_ZERO =
ENDPOINT_GRAMMAR_WEIGHTS_OPPOSITE =
FULL_GRAMMAR_VOICE_ENDPOINT_COLLAPSE =
FULL_RETURN_H11_TELESCOPING =
GRAMMAR_VOICE_EQ_WEIGHT_TIMES_TOTAL_CURL =
C7_AV_TO_TOTAL_CURL =
C7_EXISTING_INDEPENDENT_CONSUMER =
C7_NONCLOSURE_PROOF_KIND = NONE|EXACT_COUNTERMODEL|FORMAL_NONIMPLICATION|EXACT_COUNTERCONTROL
C7_RESULT =

C8_PROPOSAL_CARD_COMPLETE =
C8_EXPERIMENT_CHARACTERIZATION_COMPLETE =
C8_STRICT_WEIGHTED_DEFECT_BOUND =
C8_WEIGHTED_UNWEIGHTED_RECTANGLE_STRICT_COMPARISON =
C8_EXISTING_INDEPENDENT_CONSUMER =
C8_NONCLOSURE_PROOF_KIND = NONE|EXACT_COUNTERMODEL|FORMAL_NONIMPLICATION|EXACT_COUNTERCONTROL
C8_RESULT =

C1_C8_JOINT_CLOSURE_CHAIN =
LEAN_TERMINAL_DERIVATION_FOUND =
CLOSURE_CORE_FACTORED =
OFFLINE_INPUTS_FACTORED =
TRANSITIVE_DEPENDENCY_AUDIT_COMPLETE =
VACUITY_AUDIT =
CONSTRUCTOR_DEFINITION_AUDIT =
AUTOMATION_AUDIT =
ABLATION_AUDIT =
CLOSURE_CERTIFICATE_READY_FOR_EXTERNAL_AUDIT =

CLOSURE_CERTIFIED = false
NONCLOSURE_CERTIFIED_ROUTES =
CURRENT_STRATEGY_REFUTED = false
RIEMANN_HYPOTHESIS_PROVED = false

DERIVED_UNCONSUMED_STATEMENTS =
UNDECIDED_IMPLICATIONS =
EXACTLY_REFUTED_TYPES =
HISTORICAL_IMPLEMENTATION_RISKS_FOUND =
```
