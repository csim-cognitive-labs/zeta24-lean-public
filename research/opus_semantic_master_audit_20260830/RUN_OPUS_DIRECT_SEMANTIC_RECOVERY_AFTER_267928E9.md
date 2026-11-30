# OPUS — DIRECT SEMANTIC RECOVERY / FINAL COMPILATION AFTER `267928e9`

Repository: `csim-cognitive-labs/neuro-symbolic-consensus`

Branch: `main` only.

Starting HEAD: `ccbf3c8119e58f5c27639db3a4acea037224386c` or later fast-forward only.

## 0. Mission

The previous Opus architecture `MasterCentreLaw + ClosureDemonstration` has been audited and REVOKED as the active translation.

Read completely, in this order:

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
CLAUDE.md
AGENTS.md
docs/RH_CERTIFICATION_SEMANTIQUE_LEAN.md
docs/RH_AUDIT_CORRECTION_OPUS_267928E9_20260830.md
```

Absolute rule:

```text
SEMANTIC MASTER -> MATH MASTER -> LEAN -> COMPILATION
```

Do not modify `docs/RH_STRATEGIE_SEMANTIQUE.md`.

Any failure is an implementation failure. Do not weaken/reinterpret the semantic master.

## 1. Compile the cleaned active root first

The active root is now:

```text
formalization/rh_gap_criterion/RiemannHypothesisProofProposal.lean
```

It deliberately excludes revoked terminal architectures.

Compile from `formalization/rh_gap_criterion`:

```bash
lake env lean RiemannHypothesisProofProposal.lean
lake env lean audit/RiemannHypothesisProofProposalAxioms.lean
```

If a name/import error was introduced by the cleanup, repair it mechanically without changing theorem statements or semantics and continue immediately.

Do NOT re-import revoked modules merely to make an orphan count zero.

## 2. Revoked architectures — never reactivate

Forbidden in the active proof:

```text
MasterCentreLaw
TangentContactsPreserveSameGrammarRelation
FiberedMZEqM
FiberedGapNullityFidelity
SameEventLocalizationLaw
ReflectionSameE44Pivot
cellMidpointCentre
TrueContactCenterHitsCanonicalPrime based on midpoint
PrimeEventContactBranch
contactBranchAtPrimeEvent as event provenance
eventOf global
ContactCellInhabitedByCanonicalPrime over all contactIndex
right-contact-only event selection
nearest prime
median prime
zero rank = prime rank
real GZ gap = natural prime gap
pair-sensitive defect column silently renamed as true contact event
```

`ClosureDemonstration.lean` is historical/audit evidence only. Do not use its `MasterCentreLaw` terminal.

## 3. Preserve the already validated contact core

Do not rewrite the tangent geometry.

The inverse is directly from the real pair:

```text
gamma = m*pi/(log R-log L)
beta  = gamma/tan(gamma*log L)
```

No `contactIndex` is selected in the inverse.

Preserve/compile:

```text
recoveredGammaFromContacts
recoveredBetaFromContacts
recoveredGammaFrom_trueZeroContacts
recoveredBetaFrom_trueZeroContacts
trueZeroContactPair_inverse_recovers_coordinates
trueZeroContactPair_injective_anyContactIndices
offlineMirror_contactPairs_distinct_anyContactIndices
```

The semantic master has ONE true contact system. Do not reintroduce Tour-vs-tangent contact pairs.

## 4. Preserve the correct central prime implementation

The central prime is NOT `(L+R)/2`.

Reuse:

```text
RhGap.central_prime_unique
RhGap.canonical_center_not_arithmetic
RhGap.ScientificRebuild20260828.tourPivotIndex n = n+1
RhGap.ScientificRebuild20260828.tourPivotPrime n = p(n+1)
RhGap.ScientificRebuild20260828.tourPivotPrime_unique
RhGap.ScientificRebuild20260828.tourPivot_vonMangoldt_position_lock
RhGap.ScientificRebuild20260828.tourPivot_vonMangoldt_gap_lock
```

Do not calculate a new center.

The missing implementation is: derive the TRUE two-transition event/block index `n` from the true contact pair AND the member's preserved grammatical position.

Once `n` is derived, the pivot is already solved as `p(n+1)`.

## 5. Do not confuse existing partial selectors with the true event

Audit and preserve only their valid content:

### `SemanticStructuralRaccord`

Valid:

```text
K+1 genuine zero members -> K passages -> K prime places
ordered bijection
no raw global rank equality
```

But its canonical constructor accepts arbitrary `n`; therefore it is NOT the same-event selector.

Use it only AFTER the true prime block is independently determined.

### `LocalizedMirrorPairPrimeWeldCase`

Valid pair-sensitive defect column and member provenance.

But its own history states:

```text
pair-sensitive defect column != true contact event column until proved.
```

Do not use `junction.primeIndex` as the true event merely because it is pair-sensitive.

### `SameEventPivotVonMangoldtContactComposition`

Its theorems about `p(n+1)`, von Mangoldt and contact cocycles are valid once `n` is fixed.

The current API takes `n` as input; therefore it does NOT prove contacts determine `n`.

## 6. Exact required implementation of §13 -> §15 -> §16

Do not create a terminal structure.

Prove a sequence of ordinary theorems, each consumed by the next, with semantics equivalent to:

```text
A. true contacts identify the exact member and preserve its ordered GZ position;
B. that position determines the actual local GZ event/passages/neighbours;
C. the same event is represented in the zero-source reconstruction BEFORE provenance is lost;
D. this fixes one exact canonical prime event/block on the prime history;
E. for the two-transition environment of that event, centerPrime = p(n+1);
F. von Mangoldt/Chebyshev certify that same position/gaps/environment;
G. contacts + event therefore fix neighbours, gaps, transitions, patterns, families and order.
```

No theorem in A-G may contain:

```text
beta=1/2
RH
False
nullity preservation as a field
member/mirror center equality
member/mirror contact equality
```

Force-audit every new theorem. If an allegedly preterminal theorem is equivalent to RH, its type is wrong: decompose it further and continue in the same session.

## 7. Use the member-sensitive local encoder correctly

Read completely:

```text
RhGapCriterion/ScientificRebuild20260829/SameEventSingletonPassage.lean
RhGapCriterion/ScientificRebuild20260829/SingletonPassageEncZFactorization.lean
RhGapCriterion/ScientificRebuild20260829/FinsetChannelFactorization.lean
```

Preserve valid facts:

```text
real GZ mirror-fiber passage exists and is null
rho + mirror are retained
pair/rest zero-channel factorization is exact
selected EncZ readout equals canonical gnat on its selected cell
EncZ=M is exact
```

But do not overclaim:

```text
pair/rest additive factorization before floor/infimum extraction
DOES NOT YET prove member-specific non-compensation after extraction.
```

The task is to align the selected local encoder cell with the TRUE contact-determined event from §6, then prove the realization of the SAME grammatical relation before terminal nullity is invoked.

## 8. Implement §25 as relation preservation, not event collapse

The semantic assertion is:

```text
same identified events
+ same order
-> same grammatical relation
-> presence/absence/order/nullity of that relation preserved.
```

It is NOT:

```text
null zero relation -> same prime center.
```

Member and mirror must remain distinct events under OFF.

Required architecture:

```text
real GZ relation object of the exact local event
-> lossless local zero-source representation carrying rho/mirror/event provenance
-> corresponding EncZ relation object on the exact same prime event
-> EncZ=M
-> theorem that the grammatical relation property is the same
```

Only after the same-relation theorem is proved may you use:

```text
GZ relation is null
M relation between distinct prime events is non-null
-> False.
```

Never package these terminal facts inside a structure whose existence is the theorem to prove.

## 9. Route 1 must become unconditional

Produce an ordinary theorem with no terminal bridge arguments:

```lean
theorem no_true_nontrivial_zero_off_critical
    (rho : {z : ℂ // RhGap.IsNontrivialZetaZero z})
    (hoff : (rho : ℂ).re ≠ 1/2) : False := by
  ...
```

Then:

```lean
theorem allNontrivialZetaZerosOnCriticalLine :
  ∀ rho : {z : ℂ // RhGap.IsNontrivialZetaZero z}, (rho : ℂ).re = 1/2 := by
  ...
```

No `MasterCentreLaw`, `hbridge`, `hNullity`, `hDistinct`, `eventOf`, `Fiber...` or equivalent argument.

## 10. Route 2 must be genuinely independent

Do not call Route 1 inside the theorem advertised as Route 2.

Use:

```text
OFF
-> member/mirror contacts distinct
-> Tour preserves each identity and radial defect
-> finite-stage arithmetic visibility
-> exact local prime incidence / gap / transition / pattern / weighted count difference
-> immutable M
-> EncZ=M
-> False.
```

### Finite visibility

The previous Opus run proved only two regimes and left a residual regime for `CanonicalPrimeSeparatesDilatedGrid`.

Do not leave that residual as a terminal premise. Search Mathlib and the existing repository for the strongest prime-distribution theorem available; prove the universal finite-stage consequence required by the semantic master. Handle finite initial regimes explicitly if necessary.

The terminal Route 2 theorem must actually consume this visibility result.

## 11. Implement non-compensation §30/§32

Prove member-sensitive non-compensation at the SAME local event.

Do not use only:

```text
same contact pair -> same coordinates
```

as a substitute.

The theorem must certify that aggregation cannot erase the local grammatical relation/deformation of the exact rho/mirror event before the terminal comparison with M.

Use the exact pair/rest factorization and retain event provenance through the nonlinear extraction, or derive an equivalent lossless pre-extraction event observable that the terminal contradiction actually consumes.

## 12. Trivial multiplicity

The semantic master includes unit multiplicity of trivial zeros. The previous report left this unproved.

Do not silently mark the object 100% covered. Either prove the analytic order-one theorem from existing Gamma/zeta facts without new axioms, or explicitly keep the certification row false until it is proved. The final `100%` report is forbidden while it is false.

## 13. Real segment seam

Already closed. Reuse:

```text
RiemannHypothesisProof.noRealZetaZeroInOpenUnitSegment
```

No free `hreal` argument.

## 14. Final terminal

After BOTH contradictions and non-compensation are independently compiled, expose exactly:

```lean
theorem riemannHypothesis : RiemannHypothesis := by
  ...
```

No arguments.

Then set:

```text
RIEMANN_HYPOTHESIS_PROVED=true
RH_FOUND=true
```

ONLY if this theorem really compiles.

## 15. Full semantic coverage table — mandatory

For every arrow below, provide one row:

```text
true zero
mirror/quartet
one true contact pair
Gamma recovery
Beta recovery
contact-pair identity
full grammatical position
real GZ null relation
contacts -> true event block
center prime p(n+1)
prime environment
Tour same member
OFF persistence
finite arithmetic visibility
complete zero source
EncZ=M
M rigidity
same relation GZ -> EncZ -> M
contradiction 1
contradiction 2 independent
member-sensitive non-compensation
trivial background including unit multiplicity
universalization
real segment exclusion
RiemannHypothesis
```

Columns:

```text
SEMANTIC_STEP
LEAN_THEOREM
FILE
SOURCE_TYPE
TARGET_TYPE
COMPILES
UNCONDITIONAL
CONSUMED_BY_NEXT
FAITHFUL
USES_RH
USES_BETA_HALF
```

Every row must be:

```text
COMPILES=true
UNCONDITIONAL=true
CONSUMED_BY_NEXT=true
FAITHFUL=true
USES_RH=false       -- except final theorem as conclusion
USES_BETA_HALF=false -- before the contradiction derives it
```

If even one row fails, do not report 100%.

## 16. No micro-tours / no stop-on-gap

Do not return after naming a first missing theorem.

In the SAME session:

1. inspect all existing equivalent theorems;
2. compose them if possible;
3. implement the missing faithful theorem;
4. compile it;
5. continue to the next arrow;
6. continue until the no-argument RH theorem or until every mathematically distinct proof attempt available in the repository has been exhausted.

Never substitute a new `def : Prop` for a failed proof.

## 17. Build and axiom audit

Compile individually all changed modules, then:

```bash
lake env lean RiemannHypothesisProofProposal.lean
lake env lean audit/RiemannHypothesisProofProposalAxioms.lean
lake build
```

Requirements:

```text
SORRY_COUNT=0
ADMIT_COUNT=0
NEW_AXIOMS=0
AXIOMS=[propext, Classical.choice, Quot.sound]
```

## 18. Final report

Return exactly:

```text
HEAD_INITIAL=
HEAD_FINAL=
FILES_CHANGED=
PUSHED=

ACTIVE_ROOT_COMPILE=
ACTIVE_AXIOM_AUDIT_COMPILE=
FULL_BUILD=
SORRY_COUNT=
ADMIT_COUNT=
NEW_AXIOMS=
AXIOM_LISTS=

MASTER_SEMANTIC_MODIFIED=false
ONE_TRUE_CONTACT_SYSTEM=
MIDPOINT_CENTER_ACTIVE=false
CONTACT_BRANCH_EVENT_PROVENANCE_ACTIVE=false
MASTER_CENTRE_LAW_ACTIVE=false
FIBERED_MZ_EQ_M_ACTIVE=false

CONTACT_TO_TRUE_EVENT_BLOCK=
TRUE_EVENT_CENTER_PRIME_P_N_PLUS_1=
FULL_GRAMMATICAL_POSITION_PRESERVATION=
SAME_RELATION_GZ_TO_ENCZ_M=
FINITE_STAGE_ARITHMETIC_VISIBILITY=
INDEPENDENT_ROUTE1_CONTRADICTION=
INDEPENDENT_ROUTE2_CONTRADICTION=
MEMBER_SENSITIVE_NONCOMPENSATION=
TRIVIAL_ZERO_UNIT_MULTIPLICITY=
ALL_NONTRIVIAL_ZEROS_CENTRAL=
NO_ARGUMENT_RH_TERMINAL=

RH_FOUND=true/false
RIEMANN_HYPOTHESIS_PROVED=true/false
```

`true` is allowed only for actually compiled unconditional theorems.
