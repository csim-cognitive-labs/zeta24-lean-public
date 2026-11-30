# E52 — PAIRWISE ZERO-GAP / OFF HEIGHT-FIBER AUDIT

Date: 2026-09-01

Status: `CORRECTED_REANALYSIS_FROM_EXISTING_EXECUTED_DATA_AND_COMPILED_THEOREMS`

Claim boundary:

```text
EXPERIMENT_ONLY_FOR_FINITE_COUNTS = true
USES_COMPILED_LOCAL_THEOREMS = true
RH_CLAIM = false
LEAN_PREMISE_ADDED = false
```

## 1. Correct object

The zero gap is a relation between TWO consecutive genuine members of the ordered positive zero constellation:

```text
rho_i   = beta_i   + i T_i
rho_i+1 = beta_i+1 + i T_i+1
DeltaT_i = T_i+1 - T_i.
```

The Harmonic Tower transports one member at a time. It does not define `DeltaT_i`.

Therefore the correct causal order is:

```text
ordered genuine zero pair
-> DeltaT_i in the zero constellation
-> transport rho_i individually
-> transport rho_i+1 individually
-> compare the two transported identities / canonical events / grammar data.
```

## 2. Local NON-OFF rigidity, independent of RH as a global premise

For two DISTINCT genuine nontrivial zero members `rho != sigma`, assume only that BOTH considered members are central:

```text
Re rho = 1/2
Re sigma = 1/2.
```

If they also had the same height,

```text
Im rho = Im sigma,
```

then equality of real and imaginary parts would give `rho = sigma`, contradiction.

Hence two distinct central members cannot share a height.

Inside the repository the ordered positive constellation is sorted lexicographically by `(Im,Re)` and is duplicate-free. `orderedPositiveRepresentatives_pairwise_lt_human` gives, for any earlier/later entries:

```text
Im rho < Im sigma
OR
(Im rho = Im sigma AND Re rho < Re sigma).
```

If both real parts are `1/2`, the second branch is impossible. Thus an ordered distinct NON-OFF pair necessarily has

```text
Im rho < Im sigma
```

and therefore

```text
DeltaT > 0.
```

This is a LOCAL conditional theorem about two members. It does not assume that every zero is central.

## 3. OFF rigidity

For a genuine OFF zero

```text
rho = beta + iT,
beta != 1/2,
```

functional reflection gives another genuine zero

```text
rho* = (1-beta) + iT.
```

They are distinct and have exactly the same height. The compiled theorem
`off_critical_line_gives_height_collision` gives this same-height collision directly.

Therefore an OFF member produces a height fiber containing at least two distinct members.

Important: `rho` and `rho*` need not themselves be adjacent if additional genuine zeros occur at the same height. The correct invariant is the WHOLE height fiber. Since the ordered list is sorted by `(T,beta)`, any finite height fiber with at least two distinct members contains at least one adjacent pair with `DeltaT = 0`.

The currently compiled global theorem `off_critical_line_gives_zero_constellation_gap` reaches an exact zero gap through `constellation_gaps_pos_iff_critical_line`; that equivalence must not be used as an independent terminal premise. The non-circular route to formalize is instead:

```text
OFF member
-> direct same-height distinct mirror
-> height fiber has cardinal >= 2
-> sorted finite fiber contains adjacent distinct members at same T
-> an actual constellation gap equals 0.
```

## 4. Positive-control data: real known zeros

Source: `research/e50_preoff_zero_gap_grammar_rigidity_20260901/RESULTS.json`.

Executed finite data already show:

```text
first 15 known positive zeros: 14/14 adjacent DeltaT > 0
minimum observed DeltaT = 1.4847345220074567646062531495317847718113...

first 100 known positive zeros: 99/99 adjacent DeltaT > 0
minimum observed DeltaT = 0.7157867153793353629818824853697382934611...
```

These are positive controls only, not a universal proof.

## 5. Correction of the old E50 same-height injection

E50 injected a second same-height entry into a VERTICAL carrier whose two-scale passage signature was defined only from `DeltaGamma`:

```text
(exp(i*DeltaGamma*log 2), exp(i*DeltaGamma*log 3)).
```

For `DeltaGamma=0` this necessarily becomes the identity. That is NOT a faithful model of a genuine OFF mirror, because a genuine OFF mirror also has

```text
DeltaBeta != 0.
```

The full lossless two-prime signature uses the complete complex displacement

```text
DeltaRho = DeltaBeta + i DeltaT.
```

For a same-height OFF pair `DeltaT=0` but `DeltaBeta != 0`; therefore the full passage is radial and NON-IDENTITY.

The compiled theorem `transformedZeroGapOnPrimeEdge_eq_zero_iff` proves the stronger exact statement:

```text
full transformed two-prime gap = 0  <->  the two complex members are identical.
```

Thus a genuine OFF mirror pair has:

```text
raw zero-height gap DeltaT = 0
full member-sensitive transformed gap != 0.
```

This distinction is mandatory.

## 6. Height-fiber formulation

The correct global comparison is not "one zero versus one OFF control". It is:

```text
NON-OFF height fiber:
all distinct members at that height would have beta=1/2;
but same T + same beta identifies the same complex zero;
therefore the set of DISTINCT beta values has cardinal 1.

OFF height fiber:
functional reflection supplies beta and 1-beta with beta != 1/2;
therefore the set of DISTINCT beta values has cardinal at least 2.
```

Historical E038 already measured exactly this distinction using radial moment/Hankel rank:

```text
critical simple                  -> distinct_beta = 1, rank = 1
critical multiplicity 4          -> distinct_beta = 1, rank = 1
reflected beta .49/.51           -> distinct_beta = 2, rank = 2
reflected beta .40/.60           -> distinct_beta = 2, rank = 2
reflected beta .25/.75           -> distinct_beta = 2, rank = 2
two reflected pairs              -> distinct_beta = 4, rank = 4
```

This is the correct OFF discriminator at fixed height.

## 7. Correct role of the Tower and prime environment

For each endpoint of a genuine adjacent zero passage, transport separately:

```text
rho_i   -> its true contacts -> its canonical prime event E_i
rho_i+1 -> its true contacts -> its canonical prime event E_i+1.
```

Each event has a rigid prime environment and positive canonical prime gaps. But positivity of prime gaps alone does NOT imply `DeltaT_i > 0`; the Tower scalar identity

```text
D_T(n) = (T/pi) * log(p_(n+1)/p_n)
```

has

```text
D_T2(n)-D_T1(n) = ((T2-T1)/pi) * positive_factor.
```

Thus equal heights give equal scalar spans on the same prime edge even though the prime gap is positive.

Therefore the missing theorem cannot merely be "prime gaps are positive". It must constrain the FULL two-member / height-fiber structure.

## 8. Exact remaining proof target

A non-circular closure now requires an INDEPENDENT rigidity of the canonical prime/Tour/grammar system implying one of the following equivalent-use targets:

```text
A. every genuine same-height zero fiber has only one distinct beta;
B. every genuine height fiber has radial rank 1;
C. every genuine adjacent zero passage has DeltaT > 0;
D. a purely radial same-height passage between two distinct genuine zeros is forbidden by the same-event canonical grammar.
```

Target A/B is especially natural because OFF reflection gives rank >= 2 immediately while a central fiber has rank 1 even with multiplicity.

Historical E038 already identified precisely this missing lock:

```text
"derive an independent prime-side law forcing the height-fiber radial moment sequence to have rank one / zero second radial moment"
```

## 9. Proof status after corrected audit

```text
DISTINCT_CENTRAL_MEMBERS_SAME_HEIGHT_IMPOSSIBLE = PROVED_BY_OBJECT_IDENTITY
ORDERED_CENTRAL_PAIR_HAS_POSITIVE_DELTAT = DERIVABLE_FROM_EXISTING_ORDER_THEOREM
OFF_MEMBER_GIVES_DISTINCT_SAME_HEIGHT_MEMBER = COMPILED
OFF_HEIGHT_FIBER_HAS_AT_LEAST_TWO_DISTINCT_BETAS = IMMEDIATE
REAL_15_ADJACENT_GAPS_POSITIVE = 14/14 EXECUTED
REAL_100_ADJACENT_GAPS_POSITIVE = 99/99 EXECUTED
E50_IDENTITY_DUPLICATE_IS_FAITHFUL_OFF_MODEL = FALSE
FULL_TWO_PRIME_SIGNATURE_SEPARATES_DISTINCT_MEMBERS = COMPILED
PRIME_GAP_POSITIVITY_ALONE_FORCES_ZERO_GAP_POSITIVITY = FALSE
INDEPENDENT_PRIME_SIDE_HEIGHT_FIBER_RANK_ONE_LAW = NOT_PROVED
RIEMANN_HYPOTHESIS_PROVED_BY_THIS_AUDIT = FALSE
```

## 10. Next experiment

The next experiment must operate on PAIRS / HEIGHT FIBERS, never on isolated zeros:

1. build each real adjacent pair `(rho_i,rho_i+1)`;
2. retain `DeltaT_i` as the actual zero gap;
3. transport BOTH endpoints independently to their canonical prime events;
4. record the two event environments and full two-prime member signatures;
5. construct a conditional OFF height fiber by adding the true functional mirror geometry `(beta,T) -> (1-beta,T)` while preserving radial information;
6. compare which already-defined grammar/order/density objects distinguish the rank-1 central fiber from the rank>=2 OFF fiber;
7. reject any observable that depends only on `DeltaT`, since it necessarily loses the OFF radial displacement;
8. search specifically for an already-proved prime-side identity that forces radial rank 1, without using RH, `constellation_gaps_pos_iff_critical_line`, or an equivalent premise.
