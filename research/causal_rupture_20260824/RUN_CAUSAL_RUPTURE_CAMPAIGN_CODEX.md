# CODEX — CAMPAGNE DE RUPTURE CAUSALE

Date : 2026-08-24
Required ancestor: `0cc54e7d94c17311317521beb3c127c68184ab9e`

## 0. Mission unique

Ne rapporte PAS une nouvelle liste de différences OFF/ON. Cherche une rupture logique :

```text
same exact object X
OFF -> A(X)
independent prime/analytic theorem -> B(X)
A(X) and B(X) impossible together
```

Aucune contradiction ne peut être annoncée sans le certificat G20 de `CAUSAL_PROOF_CONTRACT.md`.

Lire intégralement avant toute action :

```text
docs/RH_Hypotheses.md
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
docs/RH_EXPERIMENTS.md
research/causal_rupture_20260824/CAUSAL_PROOF_CONTRACT.md
research/von_mangoldt_tower_landing_20260824/CODEX_RESULTS_REVIEW.md
research/von_mangoldt_tower_landing_20260824/CONTRADICTION_MATRIX.md
research/tour10cy_reflected_pair_energy_20260815/PROPOSITION_T10CY.md
research/round25-offline-zero-incompatibility-20260721/dossier_mathematique_M12.md
```

Auditer les TYPES exacts, pas les commentaires, au minimum dans :

```text
ExplicitFormulaBridge.lean
ZetaNontrivialZeroResidueSeriesP4_5.lean
ZetaSmoothedExplicitFormulaP4_6.lean
Round26CTPrimeChannelCore.lean
Round26CUPrimeChannelCompletion.lean
Round26CPPrimeChannelPoleIsolation.lean
Round26DRReflectedPairEnergy.lean
Round26EDTrueZeroFullRigidityIntegration.lean
Round26ERCrossChannelReduction.lean
Round26EQCoboundaryLocalUniform.lean
Round26FCGlobalLaurentProvenance.lean
Round26FDOrientedResidueCarrierWeld.lean
Round26FEAccumulatedCarrierResidueRealization.lean
Round26FJSingleLockComposition.lean
Round26FMXiLocalReflectionAudit.lean
Round26FNPrimeChannelRegularPart.lean
Round26FQSingleLockProducerAudit.lean
Round27GTwoBaseReflectedLaurentTDD.lean
```

## 1. Interdictions absolues

```text
NO RH theorem
NO sorry/admit/new axiom
NO experiment as proof premise
NO average/statistic as contradiction
NO branch sum before saving branchwise raw data
NO zeroGap=primeGap
NO T01=T10 / tau15=tau51 as premise
NO TwoBaseReflectedLaurentEqualityAt as producer
NO unitarity/normality/selfadjointness chosen to force d=0
NO PrimeChannelEnergyBounded used as premise
NO isolated-zero noncancellation bound from Round25
NO raw tsum called analytic continuation in critical strip
NO invented pointwise product between zero row and VM atom
NO assumption that tau15 corresponds to rho and tau51 to rho*
NO claim that m>=2 causes the zero pole until coefficient-level routing proves it
NO repetition of R1-R6 / pivot / unchanged grammar tests as primary output
```

Synthetic `d` values are allowed only as destructive/stress controls.

## 2. Required output structure

Create under `research/causal_rupture_20260824/results/`:

```text
TYPE_DAG.md
HIGH_LEVEL_ANALYTIC_SPLIT.md
ORIENTED_RESIDUE_INCIDENCE_AUDIT.md
POSITIVE_BUDGET_AUDIT.md
EXPLICIT_COUPLING_AUDIT.md
CAUSAL_COUNTERMODELS.md
CONTRADICTION_MATRIX.md
CODEX_RESULTS.md
```

Scripts/data may be added when useful. Preserve raw outputs.

# PHASE A — CERTIFY WHAT THE MILLION-FLOOR CAN AND CANNOT CAUSE

Question A1:

Does `primePowerCorrectionMellin` correspond exactly to the `m>=2` prime-power contribution needed to pass from `theta` to `psi`, and is it analytic for `Re(s)>1/2`?

Do not infer from names. Print exact definitions/theorems.

Build a coefficient/domain ledger:

```text
COMPONENT
PRIME_POWER_LEVELS
RAW_SERIES_OR_MELLIN_OBJECT
DOMAIN_OF_CONVERGENCE
DOMAIN_OF_ANALYTICITY
CAN_CARRY_POLE_AT_RIGHT_HALF_ZERO
PROOF
```

Target result to prove/audit, not assume:

```text
HIGH_LEVELS_ANALYTICALLY_REGULAR_AT_RIGHT_HALF_ZERO = true/false
M1_SIMPLE_PRIME_CHANNEL_IS_SINGULAR_REMAINDER = true/false/only_global_statement
```

If `m>=2` is analytically regular at the right-half zero, state the causal consequence explicitly:

```text
no amount of m>=2 amplitude amplification can by itself create/cancel the pole.
```

This closes only a mechanism, not RH.

Also compute exact growth of the FULL pair excess by level for `m=1,2,3,...` and compare it with the natural size of the corresponding prime-power correction. Use log-space and exact formulas. The comparison is exploratory only.

# PHASE B — PRIMARY CANDIDATE CR-1: ORIENTED SINGULAR RESIDUE VS MIRROR MEMBER

## B1. Build the exact type DAG

Nodes must include:

```text
raw tau15/tau51 prime sectors on Re(s)>1
IsConnectedAdjacentCorrelationContinuation Corr
orientedTau15Cont Corr / orientedTau51Cont Corr
residue equality at a right-half true zero
carrierOrientedResidue rho
carrierBaseLaurentDatum rho M
carrierBaseLaurentDatum (reflectConjZero rho) M
carrierAccumulatedTau15Cont / Tau51Cont
block holonomy rho
block holonomy reflected rho
TrueZeroReflectedCrossTransport 0 1 / 1 0
```

For each edge:

```text
THEOREM
EXACT_TYPE
DOMAIN
TRUE_ZERO_REQUIRED
CORR_REQUIRED
GENERIC_Z_VALID
MEMBER_IDENTITY_PRESERVED
TARGET_STRENGTH
```

## B2. Do NOT confuse sector orientation with mirror branch

Mechanically search the whole repo/history for an existing theorem/definition that associates:

```text
tau15 <-> one ordered mirror member
tau51 <-> the other ordered mirror member
```

Report `FOUND` only with exact type.

If absent, explain why FE's equal tau residues at `rho` do not contradict the reflected carrier branch.

## B3. Audit the reflection commutator causally

Start from:

```text
orientedTau_reflection_orientation_commutator
```

Compute the principal part/residue of EACH term under the weakest legitimate analytic assumptions. Do not assume the commutator is zero.

Questions:

```text
- does the correction term have zero residue?
- does it carry exactly the missing reflected radial factor?
- is it holomorphic for structural reasons?
- does functional equation of xi/zeta determine it?
- is a canonical Corr sufficient, necessary, or irrelevant?
```

If the correction necessarily retains a pole that exactly absorbs the reflected mismatch, record that as the causal absorption mechanism and close that candidate.

## B4. Attempt a real contradiction only if same-object incidence is proved

Candidate shape:

```text
analytic side -> equal oriented residues
member-sensitive side OFF -> unequal ordered branch residues
```

This is admissible ONLY if you prove that these are the same two residues. If the needed incidence theorem implies `Re rho=1/2` or oriented fidelity, mark `TARGET_STRENGTH_REJECTED`.

# PHASE C — PRIMARY CANDIDATE CR-2: POSITIVE FULL-ATOM EXCESS

Use the exact finite atom:

```text
A_rho(p,m)  = log(p)*p^(-m/2)*q(p,rho)^m
A_star(p,m) = log(p)*p^(-m/2)*q(p,rho*)^m
```

Define in research code first, not Lean terminal theory:

```text
E_VM(p,m,rho)
 = |A_rho| + |A_star| - 2*log(p)*p^(-m/2)
 = 2*log(p)*p^(-m/2)*(cosh(m*d*log p)-1)
```

Verify algebraically and numerically.

Then search for an INDEPENDENT prime-side positive/capacity producer on the SAME functional or a rigorously related finite quadratic form.

Audit in order:

```text
1. Round26DR reflectedPairEnergy and any weighted variants.
2. smoothed explicit formula kernels before the zero sum is compressed.
3. theta/psi Mellin split and von Mangoldt positivity.
4. any repository PSD/Gram/Parseval/Poisson identity.
5. zeta23 architecture only as a read-only methodological comparator: full Az/pair block before rank/trace compression.
```

For every candidate bound:

```text
BOUND_STATEMENT
PROVED_INDEPENDENTLY = yes/no
OFF_LOWER_BOUND
OTHER_TERMS_NONNEGATIVE = yes/no
REST_CAN_CANCEL = yes/no
GROWTH_IN_X
IS_BOUND_EQUIVALENT_TO_RH_OR_d0 = yes/no/unknown
```

Destructive test:

- if the only useful upper bound is `O(X^(1/2+eps))`, `O(sqrt X polylog)`, uniform boundedness, or another statement already equivalent/near-equivalent to RH in this architecture, reject it;
- if prime-side unconditional bounds grow faster than the OFF excess, record `NO_RUPTURE`;
- if a finite PSD/capacity law exists and OFF exceeds it for a finite parameter, this becomes the highest-priority candidate and must receive a full G20 certificate.

# PHASE D — CR-3: FIND THE ACTUAL COUPLING OF q^{-m} AND q^{m}

Trace definitions from:

```text
nontrivialZeroResidueTerm
centeredTrueZeroRow_primePow
smoothed_riemann_explicit_formula
PiMangoldt / psi / theta
primePowerCorrectionMellin
primeDirichletWeight
```

The algebraic shapes are reciprocal in q, but an invented product is forbidden.

Identify the ACTUAL operation by which a zero-side term contributes to the prime/Von-Mangoldt side:

```text
Mellin transform?
Perron residue?
contour integral?
Abel transform?
convolution/kernel pairing?
other exact map?
```

Produce a field-level information table before/after the genuine map:

```text
C_rho
zerohood proof
signed d
gamma
branch identity
p
m
q^m
q^-m
Lambda
phase
```

If the genuine map cancels `d` or branch identity, identify the exact theorem/algebra causing the cancellation. If it preserves a finite pair-sensitive functional, send that functional immediately to Phase C/B for an exclusion search.

# PHASE E — REVISIT HISTORICAL POSITIVE ENERGY WITHOUT REPEATING IT

Read `PROPOSITION_T10CY.md` and find why T-10CZ/T-10DB did or did not proceed.

Do NOT simply restate `PrimeChannelEnergyBounded`.

Question:

Does the newly audited FULL Von-Mangoldt atom provide the missing exact identification that T-10CZ lacked, or does modulus/quadraticization still destroy the linear explicit-formula identity?

Return exactly one of:

```text
T10CY_REACTIVATED_WITH_NEW_EXACT_BRIDGE
T10CY_STILL_BLOCKED_SAME_REASON
T10CY_BLOCKED_NEW_PRECISE_REASON
```

with proof/audit.

# PHASE F — HOSTILE COUNTERMODELS

For every survivor from B/C/D, run at least:

```text
arbitrary complex z instead of true zero
synthetic OFF d
pseudo-prime increasing sequence where definitions allow
branch swap d <-> -d
remove mirror
replace exact primes but keep p,m labels
local gauge where relevant
d -> 0 with m~1/|d|
double-ON control
```

A phenomenon surviving after true-zero provenance and prime arithmetic are removed is not a producer.

# PHASE G — CONTRADICTION SEARCH AND G20

Build a matrix with columns:

```text
CANDIDATE
OBJECT_X
OFF_CAUSE
A_STATEMENT
A_STATUS
B_STATEMENT
B_STATUS
SAME_OBJECT
DOMAIN_MATCH
ZEROHOOD_MATCH
ANTI_SMOOTHING
ANTI_CIRCULARITY
COUNTERMODEL
CONTRADICTION
```

A contradiction counts ONLY if all G20 fields are filled with proved statements.

No `POSSIBLE_CONTRADICTION` language.

# PHASE H — DOCUMENT GOVERNANCE

Only AFTER results are known:

1. update `docs/RH_Hypotheses.md` with closed questions and genuinely open causal candidates;
2. update `docs/RH_METHODOLOGIE_SCIENTIFIQUE.md` to include G20 / causal gate if not already represented;
3. update `docs/RH_EXPERIMENTS.md` with this campaign and verdicts;
4. never delete historical provenance;
5. do not promote speculative statements.

# PHASE I — BUILD / GIT

If Lean source was changed only for nonterminal helper/audit theorems:

```text
sorry=0
admit=0
new axioms=0
allowed axioms only propext/Classical.choice/Quot.sound
lake build RhGapCriterion
```

Single branch `main`. Commit and push all campaign artifacts. Clean worktree.

# FINAL FLAGS

Return exactly:

```text
HEAD_INITIAL=
HEAD_FINAL=
FULL_BUILD_IF_RUN=
HIGH_LEVELS_ANALYTICALLY_REGULAR_AT_RIGHT_HALF_ZERO=
M1_SINGULAR_CHANNEL_STATUS=
TAU_ORIENTATION_EQUALS_MIRROR_BRANCH_STATUS=
REFLECTION_COMMUTATOR_RESIDUE_STATUS=
CANONICAL_CORR_STATUS=
CR1_CONTRADICTION=
VM_PAIR_EXCESS_EXACT=
INDEPENDENT_POSITIVE_PRIME_BUDGET_FOUND=
CR2_CONTRADICTION=
GENUINE_Q_COUPLING_OPERATION=
Q_COUPLING_PRESERVES_SIGNED_D=
Q_COUPLING_PRESERVES_BRANCH_IDENTITY=
T10CY_STATUS=
CAUSAL_CANDIDATE_COUNT=
CONTRADICTION_FOUND=
CONTRADICTION_COUNT=
CONTRADICTION_NAMES=
SMALLEST_MISSING_CAUSAL_LAWS=
NEW_CLOSED_QUESTIONS=
TARGET_STRENGTH_REJECTIONS=
SMOOTHING_REJECTIONS=
RH_PROVED=false|true
WORKTREE_CLEAN=
PUSH_STATUS=
```

`RH_PROVED=true` is allowed only after an explicit paper contradiction and a faithful Lean proof, not from numerical evidence or a new socket.
