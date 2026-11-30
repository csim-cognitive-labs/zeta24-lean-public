# CODEX — CAMPAGNE VON-MANGOLDT × TOUR × ZEROHOOD × DÉFORMATION

Date : 2026-08-24

## 0. Mission

Exécuter une campagne scientifique complète visant à répondre à la question :

> **Où se retrouvent exactement toutes les composantes transportées par la Tour lorsqu'elles sont replongées dans le canal de Von Mangoldt, quelles composantes restent attachées au vrai zéro, lesquelles sont perdues par quotient/somme/continuation, et peut-on obtenir une CONTRADICTION finie après extraction du canal global ?**

La piste rayon/déformation reste ACTIVE mais ne doit jamais être étudiée isolément : chaque lecture centrée doit être comparée au poids Von-Mangoldt complet sur les mêmes `(rho,rho*,p,m)`.

## 1. Doctrine non négociable

Lire AVANT toute action :

```text
docs/RH_Hypotheses.md
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
docs/RH_EXPERIMENTS.md
research/von_mangoldt_tower_landing_20260824/ZETA23_REAUDIT.md
research/semantic_descent_obstruction_20260824/CODEX_RESULTS.md
research/tower_iteration_consequence_20260824/PRELIMINARY_ANALYSIS.md
```

Puis auditer en priorité :

```text
formalization/rh_gap_criterion/RhGapCriterion/ExplicitFormulaBridge.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26DHTowerSpectralCharacter.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26EDTrueZeroFullRigidityIntegration.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26CTPrimeChannelCore.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26CUPrimeChannelCompletion.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26CPPrimeChannelPoleIsolation.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FNPrimeChannelRegularPart.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FCGlobalLaurentProvenance.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FQSingleLockProducerAudit.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26B4GrammarSpectralSectors.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26EKPrimeHeightCrossFiber.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26ETCrossTrueZeroPole.lean
formalization/rh_gap_criterion/RhGapCriterion/Round27GTwoBaseReflectedLaurentTDD.lean
```

### Interdictions

```text
NO new RH theorem
NO sorry
NO admit
NO new axiom
NO target-strength premise
NO zeroGap=primeGap premise
NO T01=T10 premise
NO two-base equality as producer
NO raw tsum in critical strip called analytic continuation without theorem
NO average/statistic as load-bearing evidence
NO sum over members before saving memberwise raw tensor
NO product q(rho)*q(rho*) as sole detector
NO BlockCrossOperator^m as a proxy for same-member iteration
NO claim that grammar absorbs energy
NO claim that energy disappears until exact loss point is identified
NO claim that infinite sums are logically necessary merely because no finite bridge is known
```

A contradiction means ONLY :

```text
same exact object X
A(X) independently proved
B(X) independently proved
A(X) and B(X) logically incompatible
```

A detector, nonzero defect, amplification, pole, asymmetry, failure of descent or numerical separation is NOT a contradiction.

## 2. Information that MUST be preserved

Create a machine-readable ledger for every phase with these columns :

```text
exact rho
exact rho*
true-zero provenance still present?
C_rho / C_rho* still present?
signed d
exact gamma
branch order direct/reflected
exact p
exact m
q(p,rho)^m
q(p,rho*)^m
Lambda(p^m)
1/m
p^(-m/2)
full atom rho
full atom rho*
common phase
centered ratio
absolute amplitudes
summation over branches?
summation over m?
summation over p?
analytic domain
continuation object
continuation canonical?
local recovery available?
```

Save as `INFORMATION_FLOW.csv` and a human-readable `INFORMATION_FLOW.md`.

## 3. PHASE A — exact source/provenance audit

Trace exactly :

```text
true zero rho
 -> nontrivialZeroResidueTerm
 -> reflectedRowCoeff / source coefficient C_rho
 -> centeredTrueZeroRow
 -> trueZeroLevelReturn / trueZeroReturnTransport
 -> towerCharacter q
```

Answer with theorem names and types :

1. where does `IsNontrivialZetaZero rho` first enter?
2. where does `C_rho` cancel?
3. after which exact map can the same formula be replayed on an arbitrary complex point?
4. which fields still distinguish a TRUE zero from a fake point with the same complex value?

Output `PHASE_A_PROVENANCE.md`.

## 4. PHASE B — local prime-power atom, no aggregation

Without introducing a terminal theorem, derive/check mathematically and numerically :

```text
A(p,m,rho) = Lambda(p^m) * (p^m)^(-rho)
           = log p * p^(-m/2) * q(p,rho)^m
```

and mirror.

Use log-space for magnitudes. Use at least :

```text
m = 1,2,5,10,100,1000,10000,100000,1000000
```

Use several true zero heights already present in project data, but for radial stress evaluate symbolic/synthetic `d` values independently of zerohood :

```text
d = 0
±1e-12
±1e-9
±1e-6
±1e-4
±1e-3
±1e-2
±0.1
±0.25
±0.49
```

Use at least several real primes `p`, including 2,3,5,7,11 and a spread of larger primes.

For each `(p,m,d,gamma)` record TERM BY TERM :

```text
log|q_direct|
log|q_reflected|
log|A_direct|
log|A_reflected|
log(A_reflected/A_direct magnitude)
phase_direct
phase_reflected
ordered pair sum
ordered pair difference
relative symmetric excess over double-ON
```

No statistical averaging.

Output `PHASE_B_LOCAL_ATOMS.json` and `PHASE_B_REPORT.md`.

## 5. PHASE C — OFF pair versus ON double, including the tight scaling regime

Compare on the SAME `(p,m,gamma)` :

```text
OFF_SIMPLE_PAIR:
  rho  = 1/2+d+i gamma
  rho* = 1/2-d+i gamma

ON_DOUBLE_CONTROL:
  rho0 = 1/2+i gamma, multiplicity 2
```

Keep support distinct in the OFF case.

Verify exactly/numerically :

```text
A_off_pair_sum / A_on_double_sum = cosh(m*d*log p)
```

whenever phases/common factors are aligned.

Study FOUR regimes separately :

```text
C1 fixed d, m -> large
C2 fixed m, d -> 0
C3 d = c/m with m -> large
C4 d = c/(m log p) with m -> large
```

For C3/C4 determine what remains nontrivial in :

```text
centered ratio
relative pair-sum excess
absolute pair-sum difference
full atom amplitudes
```

This phase answers whether very high floors can keep a relative OFF signature visible for arbitrarily small `d` even when absolute amplitudes decay.

Do NOT call that a contradiction.

Output `PHASE_C_TIGHT_SCALING.md` plus raw CSV.

## 6. PHASE D — information-loss experiment under each aggregation

Construct a raw tensor :

```text
T[branch,p,m]
```

containing the two full atoms and all fields of the information ledger.

Then apply SEPARATELY and in controlled order :

```text
D1 sum over branch only
D2 finite sum over m only
D3 finite sum over p only
D4 branch -> m
D5 branch -> p
D6 m -> p
D7 branch -> m -> p
```

For each map determine algebraically or by exact high precision which fields are recoverable and which are not.

Do not infer impossibility from numerical collisions. Explicitly distinguish :

```text
PROVEN_NONINJECTIVE
NUMERIC_COLLISION
NO_COLLISION_FOUND
LEFT_INVERSE_FOUND
UNKNOWN
```

Output `PHASE_D_AGGREGATION_LOSS.md` and `AGGREGATION_LOSS.csv`.

## 7. PHASE E — global channel and local pole extraction

Audit the exact Lean chain :

```text
Von Mangoldt / psi / theta
 -> negLogDerivRiemannZeta
 -> primePowerCorrectionMellin
 -> primeGrammarChannelContinuation
 -> meromorphicOrderAt at a true zero
```

Create `ANALYTIC_DOMAIN_LEDGER.md` with for every definition/theorem :

```text
domain of series convergence
domain of theorem
global meromorphic continuation?
uses true zero hypothesis?
principal part / residue / order available?
member-specific after continuation?
```

Then answer :

1. does the global channel provide a finite local datum at each exact zero? (`meromorphicOrderAt`, residue, Laurent coefficient, principal part)
2. can that datum distinguish two simple OFF poles at the same height from one double ON zero?
3. which local coefficients depend only on multiplicity and which retain radial/regular-part information?
4. does `Round26FC` or `Round26FN` already expose a regular/Laurent coefficient that carries `d` after zerohood has been certified?
5. is any such coefficient already connected to the raw Tower carrier without a target-strength premise?

Numerical evaluation near known zeros is allowed only as a sanity check; theorem audit is authoritative.

Output `PHASE_E_LOCAL_EXTRACTION.md`.

## 8. PHASE F — oriented sector continuation audit

Audit :

```text
grammarSectorPrimeDirichlet
four_grammar_sector_prime_dirichlet_recomposition_re_gt_one
PrimeHeightCrossFiber
PrimeHeightCrossPairFiber
crossChannelContinuation
orientedTau15Cont
orientedTau51Cont
Corr
```

For each, classify :

```text
RAW_TOTALIZED_TSUM
CERTIFIED_SERIES_VALUE
CANONICAL_ANALYTIC_CONTINUATION
PARAMETERIZED_CONTINUATION
```

Critical questions :

1. Is `PrimeHeightCrossFiber` in the critical strip proved equal to a canonical continuation of the sectors?
2. Is `Corr` ever independently constructed?
3. Can the global pole at `rho` be routed canonically to `tau15/tau51` separately?
4. If not, identify the SMALLEST missing type, without inventing a terminal equality.

Output `PHASE_F_SECTOR_ROUTING.md`.

## 9. PHASE G — re-audit `anthropics/zeta-23-lean`

Use a read-only clone outside this repository, e.g. `/tmp/zeta-23-lean`, refreshed to its public `main`.

Audit at least :

```text
README.md
AUDIT.md
Zeta23/Defs.lean
Zeta23/ZeroSide.lean
Zeta23/ZeroSide/Mult.lean
Zeta23/ZeroSide/RankTraceMult.lean
Zeta23/ZeroSide/TightMult.lean
Zeta23/Assembly/Inputs.lean
Zeta23/Assembly/Certificate.lean
relevant ExplicitFormula / PrimeSide modules
Zeta23/PairCeiling/*
```

Verify, not assume :

```text
gammaOf rho includes beta via imaginary part
u_rho = phiHat(gammaOf rho - tau_k)
off-line pair enters as conjugate vectors
pair block = positive real-part block - negative imaginary-part block
which exact invariants are consumed later
why tight pair and double ON become indistinguishable for Lemma R observables
```

Then search specifically for :

1. local principal part/residue extraction before rank-trace compression;
2. any finite observable retaining ordered radial sign/orientation;
3. any non-tight quantity separating OFF pair from ON double;
4. injectivity/recoverability of `gammaOf rho` from finite eval vectors;
5. any localization method from explicit formula to a finite block with pair provenance;
6. bandwidth/test-function parameters that increase radial sensitivity, and their exact prime-side cost;
7. whether `PairCeiling` or another ceiling explains a fundamental resolution tradeoff analogous to increasing Tower floor `m`.

Final external classification must be one of :

```text
DIRECT_REUSABLE_EXCLUSION_FOUND
RELEVANT_EXTRACTION_FOUND_NOT_EXCLUSION
METHOD_ONLY_NO_DIRECT_CLOSURE
```

Output `PHASE_G_ZETA23_AUDIT.md`.

## 10. PHASE H — million-floor consequences in the FULL channel

Run the previously planned high-floor study, but with BOTH views saved :

```text
q^m centered
full Von-Mangoldt atom
```

Do not merely retest R1-R6.

At `m=10^3,10^4,10^5,10^6`, inspect consequences for :

```text
ordered branch ratio
pair sum OFF vs double ON
pair difference
phase winding
absolute damping
relative amplification
source coefficient if not quotient-cancelled
first-return quantities if same-member semantics is valid
```

If a quantity is normalized, record exactly what normalization was divided out and whether it is prime/zero independent.

Output `PHASE_H_MILLION_FLOOR.md`.

## 11. PHASE I — contradiction search

Now and only now build `CONTRADICTION_MATRIX.md`.

Rows must be concrete SAME-OBJECT candidates such as :

```text
local principal part vs Tower/Von-Mangoldt atom
regular Laurent coefficient vs multi-base radial ratio
pair-specific finite extraction vs double-ON control
canonical sector residue tau15/tau51 vs ordered mirror transport
finite certificate inspired by zeta23 + one added orientation/radial coordinate
```

Columns :

```text
OBJECT
OFF_CONSEQUENCE_A
A_PROVED_OR_EXPERIMENTAL
INDEPENDENT_PRIME_LAW_B
B_PROVED_OR_MISSING
SAME_OBJECT_CERTIFIED
G18_PASS
G19_PASS
TARGET_STRENGTH?
OFF_VS_DOUBLE_ON_TIGHTNESS
GENERIC_CONTROL
CONTRADICTION_YES_NO
```

A row is `CONTRADICTION_YES` only if A and B are already independently justified and incompatible.

## 12. PHASE J — answer the infinity question

Give exactly one status :

```text
INFINITY_STATUS = CURRENTLY_ONLY_GLOBAL_PROVENANCE
or
INFINITY_STATUS = FINITE_ZEROHOOD_EXTRACTION_FOUND
or
INFINITY_STATUS = INFINITE_NECESSITY_PROVED
```

`INFINITE_NECESSITY_PROVED` requires an actual no-go theorem, not absence of ideas.

If a local meromorphic order/residue/principal part already constitutes a finite extraction from the global channel, explain exactly what zero-specific information it preserves and what it loses.

## 13. Allowed implementation

You may create under :

```text
research/von_mangoldt_tower_landing_20260824/
```

scripts, JSON/CSV outputs and reports.

You may create temporary Lean audit files under the research directory or `/tmp` for `#check/#print`, but DO NOT add a new terminal theorem to `RhGapCriterion`.

You may compile existing modules to certify types.

Do not modify the five master docs during this run. Results will be scientifically reviewed before master promotion.

## 14. Required final files

At minimum :

```text
CODEX_RESULTS.md
INFORMATION_FLOW.csv
INFORMATION_FLOW.md
ANALYTIC_DOMAIN_LEDGER.md
PHASE_A_PROVENANCE.md
PHASE_B_LOCAL_ATOMS.json
PHASE_B_REPORT.md
PHASE_C_TIGHT_SCALING.md
PHASE_D_AGGREGATION_LOSS.md
AGGREGATION_LOSS.csv
PHASE_E_LOCAL_EXTRACTION.md
PHASE_F_SECTOR_ROUTING.md
PHASE_G_ZETA23_AUDIT.md
PHASE_H_MILLION_FLOOR.md
CONTRADICTION_MATRIX.md
```

and all scripts necessary to replay them.

## 15. Required final flags

```text
HEAD_INITIAL
HEAD_FINAL
WORKTREE_CLEAN
FULL_BUILD_IF_RUN
LOCAL_PRIME_POWER_ATOM_IDENTITY
ZEROHOOD_FIRST_ENTRY
ZEROHOOD_FIRST_LOSS
FINITE_ZEROHOOD_EXTRACTION_FOUND
FINITE_EXTRACTION_NAMES
PAIR_OFF_VS_DOUBLE_ON_SEPARATED_BY_EXTRACTION
CENTERED_RELATIVE_AMPLIFICATION
FULL_ATOM_ABSOLUTE_DAMPING
TIGHT_SCALING_SURVIVES_RELATIVELY
AGGREGATION_FIRST_MEMBER_IDENTITY_LOSS
AGGREGATION_FIRST_SIGNED_D_LOSS
GLOBAL_POLE_CARRIAGE
ORIENTED_SECTOR_CONTINUATION_STATUS
CANONICAL_CORR_FOUND
ZETA23_CLASSIFICATION
ZETA23_NEW_REUSABLE_OBJECTS
INFINITY_STATUS
CONTRADICTION_FOUND
CONTRADICTION_COUNT
CONTRADICTION_NAMES
SMALLEST_MISSING_LAWS
TARGET_STRENGTH_REJECTIONS
SMOOTHING_REJECTIONS
RH_PROVED
```

Expected scientific default until proven otherwise :

```text
CONTRADICTION_FOUND=false
RH_PROVED=false
```

Do not optimize for changing those flags. Optimize for locating the exact information-preserving bridge.