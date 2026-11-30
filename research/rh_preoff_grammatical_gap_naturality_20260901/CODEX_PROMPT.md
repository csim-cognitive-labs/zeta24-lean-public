# CODEX — PRE-OFF GRAMMATICAL GAP-KIND NATURALITY — 2026-09-01

Work ONLY on:

```text
repository = csim-cognitive-labs/neuro-symbolic-consensus
branch = main
starting HEAD = b623ef168acf55618274952e7cb3e4e524a2932c
```

This is a Lean representation/composition/audit task.  Do NOT change the semantic or mathematical
meaning to make Lean easier.

## 0. Authority

Read completely, in this order:

```text
AGENTS.md
CLAUDE.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_LEAN_DEMONSTRATION.md
```

Then read at minimum:

```text
formalization/rh_gap_criterion/RhGapCriterion/ScientificRebuild20260829/PreOffSameObjectGapRigidity.lean
formalization/rh_gap_criterion/RhGapCriterion/ScientificRebuild20260829/GrammaticalGapKindNaturality.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26BASemanticPassageRaccord.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26AORigidCoupledGrammar.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26APFullRigidCoupledGrammar.lean
formalization/rh_gap_criterion/RhGapCriterion/ScientificRebuild20260828/RealObjectsSpine.lean
formalization/rh_gap_criterion/RhGapCriterion/ScientificRebuild20260828/LocalGapVonMangoldtContactSpine.lean
formalization/rh_gap_criterion/RhGapCriterion/ScientificRebuild20260828/E44LocalVonMangoldtPivot.lean
formalization/rh_gap_criterion/RhGapCriterion/ScientificRebuild20260829/TrueContactCanonicalAxisPrimeEvent.lean
formalization/rh_gap_criterion/RhGapCriterion/ScientificRebuild20260829/SameEventSingletonPassage.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/CanonicalPrimeEvent.lean
formalization/rh_gap_criterion/RiemannHypothesisProof/SamePassageGrammar.lean
formalization/rh_gap_criterion/RhGapCriterion/ZeroPrimeGrammarCapture.lean
formalization/rh_gap_criterion/RhGapCriterion/ZeroPrimeIntruderExclusion.lean
```

Semantic authority is absolute:

```text
GZ = real member-sensitive zero grammar
EncZ = prime-language grammar reconstructed from complete zero source
M = canonical prime grammar
GZ != EncZ as metric objects
EncZ = M is acquired
gnat != raw GZ height gap
prime history is immutable
OFF global object is always the FULL quartet
Tower does not modify primes; it only preserves member identity/provenance
```

## 1. Immediate task: compile the new module

Run:

```bash
cd formalization/rh_gap_criterion
lake env lean RhGapCriterion/ScientificRebuild20260829/GrammaticalGapKindNaturality.lean
```

Fix ONLY mechanical Lean errors in that file if needed.  Do not weaken its anti-circularity
statements.

Then compile the active aggregate:

```bash
lake env lean RhGapCriterion/ScientificRebuild20260829.lean
```

## 2. Mathematical target

The new module deliberately separates metric values from grammatical relation kind:

```text
actualGZGapOfPassage R i   : Real
encodedPrimeGapOfPassage R i : Nat
GrammaticalGapKind         : {NULL, FORWARD}
```

It already proves:

```text
primeGapKindOfPassage R i = FORWARD
```

because the canonical prime gap is strictly positive.

It also audits transparently:

```text
GapKindNaturalityAt R i
<-> actualGZGapOfPassage R i != 0
```

Therefore `GapKindNaturalityAt` is NOT something you may assume, store in a record, derive from
`EncZ=M` alone, or obtain from any RH-strength terminal alias.

### The theorem to derive

Find/build the strongest genuine SAME-PASSAGE composition theorem whose conclusion is:

```lean
RhGap.ScientificRebuild20260829.GapKindNaturalityAt R i
```

for the TRUE canonical passage/event object, not for an arbitrary window/block pairing.

A preferred public name is:

```lean
sameCanonicalPassage_gapKind_naturality
```

but use a better name if the actual existing API suggests one.

## 3. Required semantic derivation path

The proof must come from the SAME objects and have the following provenance:

```text
actual adjacent genuine zero members
-> exact GZ passage between those endpoints
-> true contacts of each endpoint recover the SAME endpoint identities
-> endpoint identity preserves GZ position, neighborhood and relation
-> K+1 -> K -> K preserves this passage as ONE grammatical place
-> canonical contact/event axis fixes the prime environment of that SAME passage
-> zero-source reconstruction fixes EncZ on that environment
-> EncZ = M fixes the canonical prime realization
-> the ABSTRACT grammatical relation carried by the passage is the same relation in both readings
-> therefore its dimensionless GapKind is natural
```

The crucial work is the penultimate arrow: construct/identify the common grammatical relation.
Do NOT replace it by equality of metric values.

## 4. VERY IMPORTANT: `SemanticStructuralRaccord` alone is insufficient

`canonicalSemanticStructuralRaccord` can pair an arbitrary full zero window with an arbitrary
prime block.  Therefore its mere bijection `placeOfPassage` does NOT prove semantic event identity.

You MUST NOT prove naturality for an arbitrary `SemanticStructuralRaccord` from R1-R10 alone.

Instead, locate or construct a stronger canonical SAME-EVENT witness from the already existing
true-contact / canonical-axis / local-event theorems.  Prefer proving the theorem on existing
objects over creating a new structure.  If a tiny wrapper is unavoidable, it may contain only
already-proved structural equalities; it MUST NOT contain `GapKindNaturalityAt`, GZ non-nullity,
nullity fidelity, RH, or any equivalent proposition as a field.

## 5. Forbidden shortcuts / circularity traps

DO NOT use as premises, directly or indirectly:

```text
FiberedGapNullityFidelity
FiberedMZEqM
fiberedMZEqM_iff_riemannHypothesis
SamePassageGrammaticalRelationIsPreserved
SamePassageGrammaticalRelationIsPreserved_iff_RiemannHypothesis
CapturePreservesIntruderDefect
capture_defect_preservation_iff_critical_line
actualGZGapOfPassage R i != 0
constellation_gaps_pos_iff_critical_line
RiemannHypothesis
ZeroNonTrivialIsCentral
any theorem downstream of one of the above
```

DO NOT add:

```text
sorry
admit
axiom
new classical choice principle
raw DeltaGamma = gnat
raw GZ = M
zero rank = prime rank
same height -> same contacts
same prime -> same contacts
member -> distinct pivot injectivity
nearest-prime selector
contactIndex/branch search to force an event
```

## 6. Use von Mangoldt in the correct role

Von Mangoldt/Chebyshev must NOT be used to claim that an OFF zero deforms the primes.

The prime algebra is immutable.

Use von Mangoldt only to certify that the prime environment obtained from the same canonical event
is THE unique canonical prime history, with its fixed positive gaps, transitions, patterns and
families.

The contradiction must ultimately remain on the zero-grammar side:

```text
pre-OFF grammatical naturality + canonical prime FORWARD
-> every true GZ passage of the canonical correspondence is NON-NULL

then only afterwards:
FULL OFF QUARTET
-> upper mirror pair gives a genuine GZ NULL passage
-> contradiction inside GZ rigidity
```

The quartet is always

```text
rho,
1-conj(rho),
conj(rho),
1-rho
```

with multiplicities preserved.  Local use of the upper pair is allowed, but global statements must
retain the full quartet.

## 7. If naturality is derived

If and ONLY if you derive the theorem without forbidden dependencies:

1. Prove on the same canonical passage:

```lean
actualGZGapOfPassage ... != 0
```

using `actualGZGap_ne_zero_of_gapKindNaturalityAt`.

2. Combine with existing unconditional nonnegativity of genuine ordered zero gaps to obtain strict
positivity where the type/provenance matches exactly.

3. Generalize to every genuine passage only through the canonical same-event constructor, never by
quantifying over arbitrary `SemanticStructuralRaccord` values.

4. Only THEN instantiate the full OFF quartet and reuse the already-proved mirror height collision
to get the null GZ passage and contradiction.

5. Universalize to RH only after the quartet contradiction is compiled.

6. Re-run the full anti-circularity audit.

## 8. If naturality is NOT derivable

Do NOT create another socket/fidelity proposition.

Stop at the exact first missing mathematical equality or relation and report it verbatim.

The report must identify:

```text
- exact endpoint objects on GZ side
- exact true-contact objects
- exact canonical event/axis object
- exact prime environment object
- exact EncZ=M theorem used
- exact point where the common abstract grammatical relation fails to be constructed
```

Then state whether the blocker is one of:

```text
A. event identity not proved
B. GZ relation identity not preserved through endpoint/contact substitution
C. passage -> canonical event map not proved
D. common grammatical relation object absent
E. common relation exists but GapKind projection theorem absent
F. another exact blocker (quote the Lean goal)
```

Do NOT summarize it as "equivalent to RH" without giving the exact missing relation.

## 9. Required compilation / audit

If code changes are made, compile at minimum:

```bash
cd formalization/rh_gap_criterion
lake env lean RhGapCriterion/ScientificRebuild20260829/GrammaticalGapKindNaturality.lean
lake env lean RhGapCriterion/ScientificRebuild20260829.lean
lake env lean RiemannHypothesisProof/SamePassageGrammar.lean
lake env lean RiemannHypothesisProof/RiemannHypothesis.lean
lake env lean RiemannHypothesisProof.lean
lake env lean audit/RiemannHypothesisProofAxioms.lean
lake build
```

Audit:

```text
sorry = 0
admit = 0
new axioms = 0
allowed axioms only = propext, Classical.choice, Quot.sound
```

## 10. Git discipline

Work on `main` only.

Before editing:

```bash
git status --short
git rev-parse HEAD
git rev-parse origin/main
```

Do not overwrite concurrent work.  If HEAD has advanced, inspect and integrate it.

Commit and push only coherent changes.

## 11. Required final report

Return exactly these keys, then a concise technical explanation:

```text
HEAD_INITIAL=
HEAD_FINAL=
GRAMMATICAL_GAP_KIND_COMPILE=
ACTIVE_AGGREGATE_COMPILE=
SAME_CANONICAL_PASSAGE_WITNESS_FOUND=
COMMON_ABSTRACT_GRAMMATICAL_RELATION_CONSTRUCTED=
GAP_KIND_NATURALITY_DERIVED_WITHOUT_RH_STRENGTH_PREMISE=
ALL_CANONICAL_GZ_PASSAGES_NON_NULL_DERIVED=
FULL_OFF_QUARTET_CONTRADICTION_COMPILED=
RIEMANN_HYPOTHESIS_PROVED=
SORRY_COUNT=
ADMIT_COUNT=
NEW_AXIOMS=
AXIOMS=
EXACT_FIRST_BLOCKER=
EXACT_FORBIDDEN_DEPENDENCIES_USED=
```

Success criterion is scientific, not cosmetic.  A compile that merely renames
`FiberedMZEqM`/SamePassageGrammaticalRelationIsPreserved is FAILURE.  A genuine success must build
the common relation from already-proved member/contact/event/grammar objects and derive
`GapKindNaturalityAt` from that composition.
