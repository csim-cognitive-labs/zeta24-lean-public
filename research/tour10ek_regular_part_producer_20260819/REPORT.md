# Tour 10EK — canonical regular-part producer audit

## Outcome

`THEOREM_PROVED` — `existsUnique_zetaLogDerivRegularDatum` constructs the unique finite part of
`-ζ'/ζ`; `tendsto_primeGrammarChannel_regularized` transports it to the real prime channel.
`zetaLogDerivRegularDatum_reflectConj` computes its carrier-partner reflection with the explicit
archimedean correction. `analyticAt_zetaLogDerivRegularized` fills the removable singularity and
`zetaLogDerivFirstRegularJet_one_sub` computes the reflected first jet.

`GENERIC_CONTROL` — the value and first-jet reflection laws are differentiated
functional-equation identities. Zerohood is essential to define/fill the regular germ and match
multiplicity, but the correction law itself is generic and is not radial-sensitive.

`NO_GO_PROVED` — the accumulated carrier identity contains a finite shifted sector sum and an
`M`-dependent `accumulationConstant`; the new datum is a limit at `rho` of the global prime
channel. No theorem maps that limit or derivative to `source`, `accumulationConstant`,
`carrierBaseLaurentDatum`, or `toBlockHolonomy`. The FE residue realization is at `1/2`, requires
a free `Corr`, and is orientation-blind at one base point. A quotient-chosen weld is prohibited.

`OPEN_EXTERNAL_STRENGTH` — no post-10EJ theorem supplies the square-root adjacent-correlation
partial-sum bound, so the connected `Corr` route remains external.

`EXPERIMENT_ONLY` — `check_regular_reflection.py` tests three local mpmath zeta zeros and two
radially displaced generic points; it is never a Lean premise.
The zero value residuals are `7.78e-62, 0, 1.56e-61`; zero jet residuals are
`1.94e-62, 4.38e-62, 9.72e-63`. Both generic radial cases give value/jet residuals near
`2.46e-61/2.27e-61`, confirming that the correction is generic.

```text
PRIME_CHANNEL_REGULAR_DATUM_EXISTS = true
PRIME_CHANNEL_REGULAR_DATUM_UNIQUE = true
FIRST_MISSING_TYPE_A = NONE
REGULAR_DATUM_REFLECTION_LAW = zetaLogDerivRegularDatum_reflectConj
USES_ZEROHOOD_ESSENTIALLY = true (construction), false (correction identity)
TRUE_FOR_GENERIC_STRIP_POINT = true
RADIAL_SENSITIVE = false
RH_IMPLIES_Q = true
Q_IMPLIES_RH = false
FIRST_MISSING_TYPE_B = NONE
FIRST_REGULAR_JET_EXISTS = true
FIRST_REGULAR_JET_REFLECTION_LAW = zetaLogDerivFirstRegularJet_one_sub
FIRST_REGULAR_JET_WELD_TO_CARRIER = NONE
CORR_ROUTE = OPEN_EXTERNAL_STRENGTH
NEW_PRODUCER = NONE
NEW_PRODUCER_CLASS = NONE
```

First unproved arrow required by the compiled terminal composition:

```lean
∀ (rho : {z : ℂ // IsNontrivialZetaZero z}),
  (1 : ℝ) / 2 < (rho : ℂ).re →
  (canonicalCarrier rho).toBlockHolonomy 2 4 =
    (canonicalCarrier (reflectConjZero rho)).toBlockHolonomy 2 4
```

It is terminal-equivalent in the current detector and is not asserted as a producer.

```text
SEMANTIC_STEP = canonical finite part; reflection; first jet; carrier weld audit
LEAN_THEOREMS = existsUnique_zetaLogDerivRegularDatum; tendsto_primeGrammarChannel_regularized; zetaLogDerivRegularDatum_reflectConj; analyticAt_zetaLogDerivRegularized; zetaLogDerivFirstRegularJet_one_sub
LEAN_FILES = Round26FNPrimeChannelRegularPart.lean; Round26FORegularPartReflection.lean; Round26FPRegularPartFirstJet.lean
ASSUMPTIONS = none beyond the stated true-zero/right-half-plane premises
CORE_DEPENDENT = no
DEFINITIONAL = no
PARAMETERS = rho; right-half-plane proof for prime-channel transport
V_SCORE = 96
R_SCORE = 99
E_SCORE = 92
CORRECTION_REQUIRED = canonical carrier projection theorem missing
```

The TDD remains `32/33`, `OPEN_LOCK_COUNT = 1`; oriented fidelity and RH are not derived.
