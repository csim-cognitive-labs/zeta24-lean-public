# Tour 10EM — certification du partenariat fibré et réparation TDD

Date : 2026-08-19

Branche : `main`
`HEAD_INITIAL = e23eec1d311407a3362aca981bb2ba31660b101e`

## 1. Verdict

Le partenariat canonique zéro–premier fibré est certifié. Le TDD reste composé de 33 champs :
le champ 24 existant contient désormais à la fois son ancien fait de canal premier et la
provenance canonique du même partenariat fibré. La structure amputée du champ 33 reste habitée
inconditionnellement.

Aucune loi nonterminale d’admissibilité orientée n’est dérivée. L’égalité des deux holonomies
du partenariat est formalisée puis mesurée : elle est exactement équivalente à la fidélité
orientée et à RH. Elle est donc rejetée comme producteur.

```text
FIBERED_PARTNERSHIP_CERTIFIED = true
TDD_SAME_OBJECT_IDENTITY_REPAIRED = true
TDD_FIELD_COUNT = 33
NONTERMINAL = 32
TERMINAL = 1
MINUS_FIDELITY_INHABITED = true
ADMISSIBILITY_LAW = NONE
ORIENTED_FIDELITY_DERIVED = false
RIEMANN_HYPOTHESIS_PROVED = false
CORR_STATUS = SUBROUTE_ONLY
```

## 2. Objet certifié

Type exact :

```lean
FiberedCanonicalZeroPrimePartnership T n k
```

Spécialisation sans cutoff arbitraire :

```lean
canonicalFiberedPartnershipAtZero
  (ρ : {z : ℂ // IsNontrivialZetaZero z}) :
  FiberedCanonicalZeroPrimePartnership
    (canonicalFiberedPartnershipCutoff ρ) 2 2
```

avec `canonicalFiberedPartnershipCutoff ρ = |Im ρ| + 1`.

Certificat de projections croisées :

```lean
FiberedCanonicalPartnershipCertificate P
```

Il porte le vrai couple dans la même tranche capturée, la source canonique, `M^Z=M`, les deux
carriers, les deux fibres, la même hauteur, la même grammaire, les deux holonomies et la
reconstruction cross. Il ne porte aucune égalité des holonomies.

## 3. Théorèmes de correspondance

```text
CAPTURE_PRIME_SIDE_EQ_M =
  FiberedCanonicalZeroPrimePartnership.capture_primeSide_eq_M
CAPTURE_PRIME_SIDE_EQ_MZ =
  FiberedCanonicalZeroPrimePartnership.capture_primeSide_eq_MZ
SAME_CAPTURE_TRUE_PAIR =
  FiberedCanonicalZeroPrimePartnership.carrier_pair_localizes_captured_true_pair
CARRIER_PAIR_IS_LOCALIZATION_OF_CAPTURE =
  FiberedCanonicalZeroPrimePartnership.directFiber_eq_carrierFiber
  FiberedCanonicalZeroPrimePartnership.reflectedFiber_eq_carrierFiber
CROSS_TRANSPORT_FROM_SAME_PARTNERSHIP =
  FiberedCanonicalZeroPrimePartnership.crossTransport_eq_carrier_holonomies
CAPTURE_BLOCK_PROJECTIONS =
  capture_transition / capture_pattern / capture_family / capture_entry / capture_exit
```

## 4. Matrice mécanique des 33 champs après réparation

`SAME_OBJECT_IDENTITY_EXPLICIT=true` signifie que le champ universel peut être instancié sur
le zéro, la fibre, le carrier ou le transport du `canonicalFiberedPartnershipAtZero`, dont la
provenance est désormais une composante du champ 24 du même objet TDD.

| # | FIELD | CURRENT_TYPE résumé | SEMANTIC_ROLE | FR_PROJECTION_OR_RELATION | SAME_OBJECT_IDENTITY_EXPLICIT | CURRENT_FIELD_NEEDS_REFINEMENT | TERMINAL_STRENGTH |
|---:|---|---|---|---|---|---|---|
| 1 | `zeroCarrierSurface` | `trueZeroCarrier ρ n = twistedTowerCharacter n ρ` | membre dans la tour | `P.zero`, carrier/tower | true | false | none |
| 2 | `individualMemberSurface` | `primeHeightFiberPoint Imρ Reρ = ρ` | identité individuelle | `directCarrier_basePoint`, `directFiber_eq_carrierFiber` | true | false | none |
| 3 | `reflectedZeroSurface` | miroir vrai zéro | vrai miroir | `reflectedCarrier_basePoint` | true | false | none |
| 4 | `sameHeightSurface` | `Im ρ*=Im ρ` | hauteur commune | certificate `sameHeight` | true | false | none |
| 5 | `reflectedRadialSurface` | `Re ρ*=1-Re ρ` | radial réfléchi | `reflectedFiber_eq_carrierFiber` | true | false | none |
| 6 | `grammarRigidSurface` | `GrammarRigid M` | rigidité de la base | `capturePrimeSideEqM` | true | false | none |
| 7 | `grammarProjectionSurface` | gap ↔ transition | projection grammaticale | `capture_transition` | true | false | none |
| 8 | `grammarCompositionSurface` | produit télescopique | composition du bloc | même `primeSide=M` | true | false | none |
| 9 | `grammarReturnSurface` | holonomie de retour `=1` | retour | même bloc capturé | true | false | none |
| 10 | `chi3GrammarSurface` | `χ₃(p n)=sigma n` | état arithmétique | `sameGrammar` | true | false | none |
| 11 | `tau15Surface` | support `1→5` | orientation aller | transition du même bloc | true | false | none |
| 12 | `tau51Surface` | support `5→1` | orientation retour | transition du même bloc | true | false | none |
| 13 | `inverseTransitionSurface` | bijection des quatre arêtes | graphe commun | `capture_transition` | true | false | none |
| 14 | `crossNonCoboundarySurface` | cross non cobord | obstruction orientée | deux orientations conservées | true | false | none |
| 15 | `fiberPairSurface` | vrai couple dans une fibre | fibre commune | `truePairInCapturedSlice`, fibres canonical | true | false | none |
| 16 | `tau15FiberSurface` | première composante paire | branche directe | `directFiberCanonical` | true | false | none |
| 17 | `tau51FiberSurface` | seconde composante paire | branche réfléchie | `reflectedFiberCanonical` | true | false | none |
| 18 | `harmonicTowerSurface` | réalisation de tour | même tour | carrier direct | true | false | none |
| 19 | `towerMultiplierSurface` | multiplicateur commun | transport spectral | deux fibres du certificat | true | false | none |
| 20 | `grammarTowerSupportSurface` | support de tour | support grammatical | même `primeSide=M` | true | false | none |
| 21 | `trueZeroTransportSurface` | deux retours `[2,4)` | transport du couple | `directHolonomy`, `reflectedHolonomy` | true | false | none |
| 22 | `commonTransportSurface` | même quotient de bloc | bloc commun | `crossTransportReconstructed` | true | false | none |
| 23 | `commonHeightPhaseSurface` | phase commune inversible | hauteur commune | certificate `sameHeight` | true | false | none |
| 24 | `primeChannelSurface` | ancien canal `AND` provenance FR | partenariat zéro–premier | `CanonicalFiberedPartnershipProvenance` | true | false (raffiné ici) | none |
| 25 | `meromorphicSurface` | alternative méromorphe vraie-zéro | provenance analytique | instanciation sur `P.zero` | true | false | none |
| 26 | `radialDefectSurface` | matrice `P^{-d},P^d` | défaut signé | transport reconstruit de P | true | false | none |
| 27 | `radialOperatorSurface` | opérateur radial | projection opératorielle | transport de P + phase | true | false | none |
| 28 | `reflectionReciprocitySurface` | produit des entrées `=1` | réciprocité | deux holonomies de P | true | false | none |
| 29 | `involutionSurface` | `T²=1` | involution | opérateur de P | true | false | none |
| 30 | `adjointSurface` | adjoint exact | structure étoile brute | opérateur de P | true | false | none |
| 31 | `ttStarSurface` | `TT†` exact | cohérence étoilée 1 | opérateur de P | true | false | none |
| 32 | `tStarTSurface` | `T†T` exact | cohérence étoilée 2 | opérateur de P | true | false | none |
| 33 | `orientedFidelitySurface` | égalité `(0,1)=(1,0)` | fidélité terminale | sortie non dérivée | true as subject only | false | terminal |

## 5. Choix de réparation TDD

Option A retenue : raffinement minimal de `primeChannelSurface`.

```lean
primeChannelSurface :
  OLD_PRIME_CHANNEL_FACT ∧ CanonicalFiberedPartnershipProvenance
```

Raisons : correspondance sémantique suffisante, diff limité, aucune prémisse, aucune rupture de
la sonde `MinusFidelity`. Option B aurait modifié les 33 signatures et toute la chaîne terminale
sans ajouter de contenu logique.

## 6. Audit anti-circularité des candidats

| Q | USES_TRUE_ZERO_ESSENTIALLY | USES_SAME_CAPTURE_ESSENTIALLY | USES_BOTH_ORIENTATIONS | RADIAL_SENSITIVE | TRUE_FOR_GENERIC_COMPLEX_POINT | RH_IMPLIES_Q | Q_IMPLIES_ORIENTED_FIDELITY | ORIENTED_FIDELITY_IMPLIES_Q | TERMINAL_EQUIVALENT | VERDICT |
|---|---|---|---|---|---|---|---|---|---|---|
| provenance/certificat FR | true | true | true | false | n/a, vrai-zéro typé | true | false | true | false | nonterminal, inconditionnel |
| `M^Z=M` + projections capture | false individuellement | true | false | false | true | true | false | true | false | generic control |
| reconstruction cross des carriers | true | true | true | true | identité algébrique générique | true | false | true | false | generic control |
| rigidité de ligne / mêmes labels | true | true | true | true | false | true | false | false | false | conserve la divergence; ne l’annule pas |
| facteur commun du pivot FH/FI | member-sensitive | même bloc | true | oui dans le facteur | factorisation générique | true | false | true | false | generic control |
| `FiberedPartnershipOrientedCoherence` | true | true | true | true | false | true | true | true | true | rejet terminal |

La rigidité sans perte montre même qu’un couple hors ligne conserve deux contributions
distinctes sous les mêmes labels premiers. Une règle « mêmes labels ⇒ mêmes lignes » est déjà
rejetée par `primeSideLabelledEntryUniqueness_refutes_row_rigidity`.

## 7. Premier manque après réparation

```text
FIRST_MISSING_SEMANTIC_RELATION =
  une loi d'admissibilité orientation-sensitive, antérieure à l'égalité des holonomies,
  qui sélectionne une réalisation cohérente de la cellule capturée tout en conservant
  l'identité distincte des deux lignes du vrai couple
```

Premier type orienté actuellement formulable :

```lean
CanonicalFiberedPartnershipOrientedCoherence
```

Définition développée :

```lean
∀ ρ : {z : ℂ // IsNontrivialZetaZero z},
  (canonicalFiberedPartnershipAtZero ρ).directCarrier.toBlockHolonomy 2 4 =
  (canonicalFiberedPartnershipAtZero ρ).reflectedCarrier.toBlockHolonomy 2 4
```

Mais :

```lean
canonicalFiberedPartnershipOrientedCoherence_iff_rh :
  CanonicalFiberedPartnershipOrientedCoherence ↔ RiemannHypothesis
```

Donc :

```text
FIRST_MISSING_LEAN_TYPE = CanonicalFiberedPartnershipOrientedCoherence
IS_THIS_TYPE_TERMINAL_EQUIVALENT = true
FIRST_MISSING_NONTERMINAL_LEAN_TYPE = NONE IDENTIFIED
WHY_32_DO_NOT_YET_IMPLY_IT =
  les 32 champs, certificat FR inclus, sont habités inconditionnellement;
  ils donnent le produit/réciprocité et deux projections, pas leur égalité
NEXT_EXISTING_OBJECTS_TO_COMPOSE =
  capture_preserves_transitions/patterns/families/entry/exit;
  lossless_offline_rigidity_spine;
  canonical_tau51_tau15_central_pivot_specialization;
  twoIncidences_share_central_member_sensitive_factor;
  crossTransport_eq_carrier_holonomies
CORR_STATUS = SUBROUTE_ONLY
```

## 8. Certification

```text
FULL_BUILD_BASELINE = green (8954 jobs)
FR_DIRECT_BUILD = green
FR_ROOT_IMPORTED = true
FULL_BUILD_FINAL = green
FULL_BUILD_JOBS = 8956
SORRY = 0
ADMIT = 0
NEW_AXIOMS = none
ALLOWED_AXIOM_DEPENDENCIES = propext, Classical.choice, Quot.sound
```

Le SHA final et la concordance avec `origin/main` sont enregistrés après commit/push.
