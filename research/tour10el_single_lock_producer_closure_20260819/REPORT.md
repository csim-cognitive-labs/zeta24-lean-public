# Tour 10EL — fermeture du producteur nonterminal unique

```text
DATE = 2026-08-19
BRANCH = main
HEAD_INITIAL = 2bd9fcf945ad6cdb6436ccbf10c01a39c447e5a9
VPS_SYNCED_TO_START_SHA = true
BASELINE_BUILD = green
BASELINE_BUILD_JOBS = 8953
```

## Résultat

Les cinq hypothèses H1→H5 ont été parcourues. H1 et H2 produisent désormais des théorèmes
Lean exacts de projection du germe régulier et de son premier jet vers une base arbitraire du
carrier. Ces projections sont canoniques, la valeur H1 est obtenue après une preuve
`ExistsUnique`, et le jet H2 est la dérivée de la même extension accumulée.

Le résultat est négatif pour le verrou : valeur et jet sont seulement multipliés par
`accumulationConstant M`. Leur loi de changement de base est orientation-aveugle et reste vraie
après déformation radiale. Sous une hypothèse de non-annulation, leur quotient redonne exactement
l'holonomie déjà connue d'une seule branche ; il ne relie jamais `rho` à `reflectConjZero rho`.

H3 élimine `Corr` par différence, mais ne laisse que `coboundaryChannelLimit`, déjà connecté et
générique. La somme des orientations conserve `crossChannelContinuation Corr`; le premier type
absent est donc une continuation connectée réelle de la corrélation adjacente. H4 est fermé par
le théorème générique montrant que l'égalité orientée sur toute cellule première est déjà
équivalente à `Re rho = 1/2`. H5 atteint seulement la borne de sommes partielles d'exposant `1`,
alors que le critère connecté exige un exposant strictement inférieur à `1`.

```text
NEW_PRODUCER = NONE
NEW_PRODUCER_CLASS = NONE
ORIENTED_FIDELITY_DERIVED = false
RIEMANN_HYPOTHESIS_PROVED = false
TDD_FIELD_COUNT = 33
NONTERMINAL_SURFACES_PROVED = 32/32
REAL_CARRIER_TOTAL = 32/33
OPEN_LOCK_COUNT = 1
```

## Théorèmes Lean livrés

Module : `RhGapCriterion.Round26FQSingleLockProducerAudit`.

```text
tendsto_carrierAccumulatedPrimeContinuation_regularized_half
existsUnique_carrierPrimeRegularDatum
carrierPrimeRegularDatum_base_change
carrierPrimeRegularDatum_ratio_eq_blockHolonomy
primeGrammarChannelRegularDatum_reflect_exact
primeGrammarChannelFirstRegularJet_eq
hasDerivAt_carrierAccumulatedPrimeRegularized_half
deriv_carrierAccumulatedPrimeRegularized_half
carrierPrimeFirstJetDatum_base_change
carrierPrimeFirstJetDatum_ratio_eq_blockHolonomy
orientedTau15Cont_sub_tau51Cont
orientedTau15Cont_add_tau51Cont
genericPrimeCell_oriented_equality_iff_critical
adjacentChi3Coefficient_coeffPartialSumBound_one
```

Les `#print axioms` donnent uniquement :

```text
[propext, Classical.choice, Quot.sound]
```

## H1 — valeur régulière accumulée

Après retrait du pôle translaté, la continuation accumulée canonique possède une limite unique
en `1/2`. Son témoin est exactement :

```lean
carrierPrimeRegularDatum rho M =
  (canonicalCarrier rho).accumulationConstant M *
    (zetaLogDerivRegularDatum rho -
      rho * primePowerCorrectionMellin rho).
```

Sa loi de base est :

```lean
carrierPrimeRegularDatum rho M * accumulationConstant rho N =
  carrierPrimeRegularDatum rho N * accumulationConstant rho M.
```

### Matrice Q1

```text
Q_EXACT_TYPE = carrierPrimeRegularDatum_base_change
Q_DIRECT_DEPENDENCIES = tendsto_primeGrammarChannel_regularized; canonicalCarrier.accumulationConstant
Q_USES_TRUE_ZERO_ESSENTIALLY = false for the base law; true for construction of the canonical datum
Q_PRESERVES_MEMBER_IDENTITY = true
Q_PRESERVES_REFLECTED_PAIR = false
Q_SAME_HEIGHT_COMPATIBLE = true
Q_SAME_BLOCK_COMPATIBLE = true
Q_ORIENTATION_SENSITIVE = false
Q_TOWER_CONNECTED = true
Q_PRIME_PARTNERSHIP_CONNECTED = true
Q_RADIAL_SENSITIVE = true in each scalar; false as a constraining law
Q_BASE_SENSITIVE = true
Q_TRUE_FOR_GENERIC_STRIP_POINT = true after the same regularization
Q_SURVIVES_RADIAL_DEFORMATION = true
Q_USES_FREE_NORMALIZATION = false
Q_USES_FREE_CORR = false
Q_USES_RH = false
Q_USES_ORIENTED_FIDELITY = false
RH_IMPLIES_Q = true
Q_IMPLIES_ORIENTED_FIDELITY = false
ORIENTED_FIDELITY_IMPLIES_Q = true
Q_STABLE_ON_GENERIC_RETURN_CELL = true for arbitrary M,N
Q_COMPOSES_DIRECTLY_TOWARD_FIELD_33 = false
CLASSIFICATION = GENERIC_CONTROL
```

```text
H1_VERDICT = exact canonical/unique accumulated datum proved; base dependence is an orientation-blind scalar and yields no reflected-pair constraint
```

## H2 — premier jet de la même identité

Le jet réel du canal premier satisfait :

```lean
primeGrammarChannelFirstRegularJet rho =
  zetaLogDerivFirstRegularJet rho - primePowerCorrectionFirstJet rho.
```

La dérivée de l'extension accumulée en `1/2` est exactement
`accumulationConstant M * primeGrammarChannelFirstRegularJet rho` et possède la même loi de
base que H1. Sous la prémisse non prouvée que le jet commun ne s'annule pas, son quotient
redonne seulement `toBlockHolonomy M N`.

### Matrice Q2

```text
Q_EXACT_TYPE = carrierPrimeFirstJetDatum_base_change
Q_DIRECT_DEPENDENCIES = hasDerivAt_zetaLogDerivRegularized; analyticAt_primePowerCorrectionTerm; accumulationConstant
Q_USES_TRUE_ZERO_ESSENTIALLY = false for the base law; true for the filled germ
Q_PRESERVES_MEMBER_IDENTITY = true
Q_PRESERVES_REFLECTED_PAIR = false
Q_SAME_HEIGHT_COMPATIBLE = true
Q_SAME_BLOCK_COMPATIBLE = true
Q_ORIENTATION_SENSITIVE = false
Q_TOWER_CONNECTED = true
Q_PRIME_PARTNERSHIP_CONNECTED = true
Q_RADIAL_SENSITIVE = true in each scalar; false as a constraining law
Q_BASE_SENSITIVE = true
Q_TRUE_FOR_GENERIC_STRIP_POINT = true after the same analytic correction
Q_SURVIVES_RADIAL_DEFORMATION = true
Q_USES_FREE_NORMALIZATION = false
Q_USES_FREE_CORR = false
Q_USES_RH = false
Q_USES_ORIENTED_FIDELITY = false
RH_IMPLIES_Q = true
Q_IMPLIES_ORIENTED_FIDELITY = false
ORIENTED_FIDELITY_IMPLIES_Q = true
Q_STABLE_ON_GENERIC_RETURN_CELL = true for arbitrary M,N
Q_COMPOSES_DIRECTLY_TOWARD_FIELD_33 = false
CLASSIFICATION = GENERIC_CONTROL
```

```text
H2_VERDICT = exact differentiated base law proved; the first jet inherits the same orientation-blind freedom and adds no reflected normalization
```

## H3 — orientations sans `Corr` libre

```lean
orientedTau15Cont Corr s - orientedTau51Cont Corr s = coboundaryChannelLimit s
orientedTau15Cont Corr s + orientedTau51Cont Corr s = crossChannelContinuation Corr s
```

La différence élimine `Corr` mais perd précisément le canal cross. La somme conserve le canal
cross et donc `Corr`. Le premier type exact qui demande la continuation est :

```lean
∃ Corr : ℂ → ℂ, IsConnectedAdjacentCorrelationContinuation Corr
```

### Matrice Q3

```text
Q_EXACT_TYPE = orientedTau15Cont_sub_tau51Cont
Q_DIRECT_DEPENDENCIES = definitions of orientedTau15Cont/orientedTau51Cont
Q_USES_TRUE_ZERO_ESSENTIALLY = false
Q_PRESERVES_MEMBER_IDENTITY = false
Q_PRESERVES_REFLECTED_PAIR = false
Q_SAME_HEIGHT_COMPATIBLE = true
Q_SAME_BLOCK_COMPATIBLE = false
Q_ORIENTATION_SENSITIVE = true
Q_TOWER_CONNECTED = false
Q_PRIME_PARTNERSHIP_CONNECTED = true only through the generic coboundary
Q_RADIAL_SENSITIVE = false
Q_BASE_SENSITIVE = false
Q_TRUE_FOR_GENERIC_STRIP_POINT = true
Q_SURVIVES_RADIAL_DEFORMATION = true
Q_USES_FREE_NORMALIZATION = false
Q_USES_FREE_CORR = true in the statement, although it cancels from the result
Q_USES_RH = false
Q_USES_ORIENTED_FIDELITY = false
RH_IMPLIES_Q = true
Q_IMPLIES_ORIENTED_FIDELITY = false
ORIENTED_FIDELITY_IMPLIES_Q = true
Q_STABLE_ON_GENERIC_RETURN_CELL = true
Q_COMPOSES_DIRECTLY_TOWARD_FIELD_33 = false
CLASSIFICATION = GENERIC_CONTROL
```

```text
H3_VERDICT = Corr elimination gives only the already-connected coboundary; the cross sum requires the exact connected-continuation type above
```

## H4 — cellule de retour générique

```lean
PrimeCellReflectedCrossOperator n rho 0 1 =
    PrimeCellReflectedCrossOperator n rho 1 0
  ↔ rho.re = 1 / 2.
```

La réciprocité est générique ; l'égalité est terminale sur chaque cellule, pas seulement sur
`[5,7,11]`. L'identité d'Abel locale conserve ses termes de bord et ses incréments ; la
grammaire de retour ne les annule pas.

### Matrice Q4

```text
Q_EXACT_TYPE = genericPrimeCell_oriented_equality_iff_critical
Q_DIRECT_DEPENDENCIES = primeCellReflectedCrossOperator_eq_radial_matrix; one_lt_primeCellRatio
Q_USES_TRUE_ZERO_ESSENTIALLY = false
Q_PRESERVES_MEMBER_IDENTITY = true as a generic point only
Q_PRESERVES_REFLECTED_PAIR = true
Q_SAME_HEIGHT_COMPATIBLE = true
Q_SAME_BLOCK_COMPATIBLE = true
Q_ORIENTATION_SENSITIVE = true
Q_TOWER_CONNECTED = true
Q_PRIME_PARTNERSHIP_CONNECTED = false
Q_RADIAL_SENSITIVE = true
Q_BASE_SENSITIVE = true
Q_TRUE_FOR_GENERIC_STRIP_POINT = true as an equivalence/detector
Q_SURVIVES_RADIAL_DEFORMATION = true as an equivalence, not as equality
Q_USES_FREE_NORMALIZATION = false
Q_USES_FREE_CORR = false
Q_USES_RH = false
Q_USES_ORIENTED_FIDELITY = false
RH_IMPLIES_Q = true
Q_IMPLIES_ORIENTED_FIDELITY = false for the equivalence alone; asserting its equality side would imply fidelity
ORIENTED_FIDELITY_IMPLIES_Q = true
Q_STABLE_ON_GENERIC_RETURN_CELL = true
Q_COMPOSES_DIRECTLY_TOWARD_FIELD_33 = false without asserting the terminal equality side
CLASSIFICATION = TERMINAL_REFORMULATION
```

```text
H4_VERDICT = generic no-go; reciprocity is GENERIC_CONTROL and any oriented equality on a cell is already terminal-equivalent
```

## H5 — corrélation adjacente connectée

Le résultat formel disponible est `coeffPartialSumBound adjacentChi3Coefficient 1 1`. Le type
arithmétique nécessaire pour appliquer le critère dans une partie du strip est :

```lean
AdjacentCorrelationPowerSaving :=
  ∃ C theta : ℝ,
    0 ≤ C ∧ 0 ≤ theta ∧ theta < 1 ∧
      coeffPartialSumBound adjacentChi3Coefficient C theta.
```

Aucun habitant de ce type n'est présent ou introduit. Aucune conjecture n'a été utilisée.

```text
H5_VERDICT = OPEN_EXTERNAL_STRENGTH; compiled exponent is 1, required exponent is strictly below 1
```

## Expériences non probatoires

Commande :

```bash
python3 research/tour10el_single_lock_producer_closure_20260819/check_single_lock_candidates.py
```

```text
H1/H2 = 3 vrais zéros + 3 points génériques, bases (2,4) et (3,5)
base-law residuals = 0 .. 2.56e-71 in both populations
classification = GENERIC_CONTROL

H4 = same 6 points, cells n=0..4
reciprocity residuals = 0 .. 1.81e-71 everywhere
oriented equality residuals at numerical zeros = 0
oriented equality residuals at generic radial points = 0.11324312 .. 0.38722136

H5 adjacent sums:
N=100       |S_N|=36      |S_N|/N=0.36000000
N=1000      |S_N|=252     |S_N|/N=0.25200000
N=10000     |S_N|=1962    |S_N|/N=0.19620000
N=100000    |S_N|=16118   |S_N|/N=0.16118000
```

Ces valeurs n'établissent aucune borne asymptotique et ne sont utilisées dans aucune preuve.

## Verdict final de la recherche

```text
H1_VERDICT = canonical unique value bridge proved; orientation-blind generic base scaling
H2_VERDICT = canonical derivative bridge proved; same orientation-blind generic base scaling
H3_VERDICT = difference eliminates Corr but leaves only coboundary; connected Corr type absent
H4_VERDICT = generic reciprocity only; oriented equality terminal-equivalent on every cell
H5_VERDICT = external-strength; theta=1 proved, theta<1 absent
FIRST_ACTUAL_MISSING_ARROW = ∃ Corr : ℂ → ℂ, IsConnectedAdjacentCorrelationContinuation Corr
CONJECTURE_USED_AS_HEURISTIC = no
CONJECTURE_IN_PROOF_DEPENDENCIES = false
NEW_PRODUCER = NONE
```

Le type manquant est une entrée analytique nonterminale pour rouvrir H3/H5 ; il ne constitue ni
un second verrou logique ni, à lui seul, une preuve de la fidélité orientée.
