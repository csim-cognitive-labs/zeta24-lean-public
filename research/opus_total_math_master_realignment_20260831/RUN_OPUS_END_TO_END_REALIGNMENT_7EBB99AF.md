# OPUS — RÉALIGNEMENT END-TO-END APRÈS AUDIT DE `7ebb99af`

## AUTORITÉ ET ORDRE DE LECTURE

Travaille uniquement sur `main`.

Lire intégralement AVANT tout changement de code, dans cet ordre strict :

```text
1. docs/RH_STRATEGIE_SEMANTIQUE.md
2. docs/RH_STRATEGIE_MATHEMATIQUE.md
3. docs/RH_METHODOLOGIE_SCIENTIFIQUE.md si présent
4. docs/RH_EXPERIMENTS.md et docs/RH_HYPOTHESES.md uniquement comme provenance/contrôles
5. CLAUDE.md uniquement comme gouvernance opérationnelle
6. corpus canonique RhGapCriterion pertinent
7. RiemannHypothesisProof actuel
```

`AGENTS.md` a été supprimé du dépôt et ne doit être ni recréé ni recherché.

Ordre d'autorité :

```text
MAÎTRE SÉMANTIQUE
→ MAÎTRE MATHÉMATIQUE
→ MAÎTRE MÉTHODOLOGIQUE
→ LEAN
→ EXPÉRIENCES / HYPOTHÈSES / AUDITS
```

Le maître sémantique est lecture seule. Le maître mathématique est lecture seule pendant cette mission.

Cette mission est END-TO-END : ne pas s'arrêter après une sous-réparation.

---

# 1. RÉTRACTIONS OBLIGATOIRES DE `7ebb99af`

## 1.1 Supprimer `CriticalObligations` du graphe actif

L'actuel `CriticalObligations.lean` remplace §25 par une proposition du type :

```text
∀ rho sigma,
  ZeroNonTrivial rho → ZeroNonTrivial sigma → rho ≠ sigma →
  GapForZero rho sigma ≠ 0
```

et le dépôt compile ensuite que cette proposition est équivalente à RH.

Cette proposition ne traduit PAS §25. Elle supprime l'événement premier, EncZ et M et transforme une conclusion terminale en prémisse.

Actions obligatoires :

```text
- retirer CriticalObligations de RiemannHypothesisProof.lean ;
- retirer son import de Universalisation.lean ;
- retirer toute dépendance active à ce fichier ;
- aucun terminal ne prend hC, PreservesNullity, PreservesDistinctMembers ou analogue ;
- aucune condition C0/C1/C2/C3/C4.
```

## 1.2 La branche tangentielle n'est PAS un blocker

Le maître sémantique §12 dit explicitement :

```text
« à branche et étage fixés »
```

Donc une branche `branch : ℤ` fixée est un paramètre légitime du contexte de contact.

Ne PAS chercher ni exiger une fonction universelle :

```text
zero → canonicalBranch
```

Interdit uniquement : choisir/changer la branche pour obtenir le premier, le résultat ou la contradiction.

---

# 2. VRAIS ZÉROS ET TYPAGE MEMBRE-SENSIBLE

Réutiliser directement :

```text
RhGap.IsNontrivialZetaZero
RhGap.IsTrivialZetaZero
RhGap.reflectConjZero
RhGap.zetaZeroMultiplicity
```

`ZeroNonTrivial`, `ZeroTrivial`, `MultiplicityForZero` doivent être des alias/interfaces exactes, pas des structures parallèles.

Toute opération réservée aux vrais zéros doit conserver le zerohood dans son type, idéalement :

```text
rho : {z : ℂ // ZeroNonTrivial z}
```

En particulier : miroir vrai, vrais contacts, Tour du vrai membre, grammaire membre-sensible.

Interdit : appeler « vrais contacts » une fonction définie uniformément sur tout `rho : ℂ`, donc aussi sur un contrôle synthétique.

---

# 3. CONTACTS — CONSERVER LA BONNE BRANCHE, RESTAURER LE BON OBJET

Réutiliser directement :

```text
RhGap.trueZeroTangentContact
RhGap.trueZeroTangentStageRight
RhGap.e44RecoveredGamma_tangentStage
RhGap.e44TangentRecoveredBeta_eq
RhGap.trueZero_beta_from_height_and_leftContact
RhGap.trueZeroTangentContact_eq_mirror_iff_critical
```

API fidèle :

```text
LeftContactForZero rho branch
RightContactForZero rho branch stage
ContactPairForZero rho branch stage
```

avec `rho` vrai zéro non trivial et `branch` fixée dans le contexte.

Tests de régression obligatoires :

```text
Z1 branch=4  stage=1 : L=2.711958785357 R=3.386956682246
Z2 branch=10 stage=1 : L=4.797132274455 R=5.570367919385
Z3 branch=14 stage=1 : L=6.175152195952 R=7.001627926974
Z4 branch=22 stage=1 : L=10.203703046819 R=11.313628568043
```

---

# 4. RESTAURER LE VRAI GZ

Supprimer comme représentations canoniques :

```text
ZeroGrammarPosition = (Beta,Gamma)
ZeroNeighborhood = same-Gamma set
TransitionForZero = compare Gamma
PatternForZero = paire de Ordering
FamilyForZero = FunctionalQuartetForZero
OrderForZero = Gamma strict seul
ZeroCountAtHeight = simple Set
```

Réutiliser :

```text
RhGap.zeroConstellationGrammarBlockOf
RhGap.canonicalZetaZeroSource
RhGap.orderedPositiveRepresentatives
RhGap.orderedInternalGapWithNext
RhGap.constellationGaps
```

GZ doit conserver réellement :

```text
members
heights
multiplicities
symmetries
gaps
transitions
pattern
family
entry
exitMember
memberOrder
transitionOrder
patternOrder
familyOrder
```

Réutiliser les `prime_determined_zero_*_eq_canonical` existants.

La collision OFF doit être une VRAIE entrée nulle de ce GZ canonique entre le membre et son miroir, pas une soustraction Gamma construite à côté.

Auditer en priorité :

```text
DirectMirrorZeroGap
MirrorGapFiberSpec
MirrorFiberPassageWitness
```

---

# 5. RESTAURER LE VRAI M

Réutiliser :

```text
RhGap.p
RhGap.piCount
RhGap.gnat
RhGap.CompleteGrammarBlock
RhGap.completeGrammarBlockOf
```

avec :

```text
M(n,k)=completeGrammarBlockOf piCount p gnat n k
```

Supprimer comme grammaire canonique :

```text
GapForPrime = distance absolue arbitraire
TransitionForPrime = compare
PatternForPrime = paire de Ordering
FamilyForPrime = valeur d'un seul gap
```

Les transitions, patterns, familles, retours et ordres sont les champs/projections de M.

---

# 6. ENCZ=M — RÉEXPOSER LA GRAMMAIRE COMPLÈTE DÉJÀ PROUVÉE

Conserver la rétraction correcte de `7ebb99af` : §17 est déjà matérialisé.

Réutiliser :

```text
RhGap.zerosPrimeCount
RhGap.zerosPrimePosition
RhGap.zerosPrimeGap
RhGap.zero_completeGrammarBlock_eq_prime_completeGrammarBlock
RhGap.ScientificRebuild20260828.vonMangoldtReconstructedGrammar
RhGap.ScientificRebuild20260828.canonicalPrimeGrammar
RhGap.ScientificRebuild20260828.vonMangoldt_grammar_lock
RhGap.ScientificRebuild20260828.vonMangoldt_grammar_positions_lock
RhGap.ScientificRebuild20260828.vonMangoldt_grammar_gaps_lock
RhGap.ScientificRebuild20260828.vonMangoldt_grammar_transitions_lock
RhGap.ScientificRebuild20260828.vonMangoldt_grammar_pattern_lock
RhGap.ScientificRebuild20260828.vonMangoldt_grammar_family_lock
RhGap.ScientificRebuild20260828.vonMangoldt_grammar_boundary_lock
RhGap.ScientificRebuild20260828.vonMangoldt_grammar_order_lock
```

Ne pas recréer des transitions/patterns/familles jouets dans `PrimeHistoryFromZeros.lean`.

---

# 7. CHEBYSHEV / VON MANGOLDT

Les théorèmes `DeterminesTransition/Pattern/Family` ne doivent pas être vrais seulement par `rfl` parce que les objets ont été redéfinis.

Réexposer les vraies rigidités de :

```text
RhGap.ScientificRebuild20260828.VonMangoldtRigidGrammar
```

---

# 8. CELLULE / CENTRE / PREMIER CENTRAL

Supprimer comme représentations canoniques :

```text
CenterForZero := PrimeCount(floor LeftContact)+1
CentralPrimeForZero := PrimeAtIndex CenterForZero
```

Ne PAS restaurer non plus :

```text
CenterForZero := (L+R)/2
```

Le centre est une position géométrique/algébrique de l'événement, pas un index naturel et pas la moyenne arithmétique des contacts.

À branche et étage fixés, construire/réexposer :

```text
vrais contacts
→ cellule du même membre
→ relation canonique contact/Tour/axe du même événement
→ centre unique
→ vrai premier canonique occupant ce centre
→ bloc local [p n, p(n+1), p(n+2)]
→ environnement de M
```

Réutiliser `RhGap.central_prime_unique` pour l'unicité une fois le bloc réel identifié.

Auditer en priorité :

```text
ScientificRebuild20260828.SameEventPivotVonMangoldtContactComposition
ScientificRebuild20260828.E44LocalVonMangoldtPivot
ScientificRebuild20260828.LocalGapVonMangoldtContactSpine
ScientificRebuild20260828.RealObjectsSpine
SemanticTransportClosure20260821.FullyAlignedSameEventContext
Round26FHCentralPrimePivotCarrier
```

Ne pas transformer un theorem générique en `n` en selector contact→n s'il n'en possède pas le type.

---

# 9. TOUR HARMONIQUE — RESTAURER LE TRANSPORT RÉEL

Supprimer l'idée :

```text
HarmonicTower := ContactPairForZero
```

Réutiliser :

```text
RhGap.towerCharacter
RhGap.transformedZeroScaleCocycle
RhGap.trueZero_tangentContact_to_prime_cocycle
```

et les vrais théorèmes de transport.

Les égalités `X=X` peuvent être des corollaires, jamais la preuve du transport du même membre.

---

# 10. §25 — CONSTRUIRE LA VRAIE ÉQUIVALENCE GRAMMATICALE EXACTE

NE PAS traduire §25 par :

```text
GapForZero = GapForPrime
```

ni par :

```text
∀ distinct zero members, GapForZero ≠ 0
```

Le second énoncé est déjà auditivement de force RH et ne peut pas devenir une prémisse intermédiaire.

Construire :

```text
ZeroPrimeGrammarCorrespondenceExact
```

à partir de la provenance du même événement :

```text
vrai passage GZ + membres exacts
→ vrais contacts du même membre
→ cellule/événement premier canonique
→ réalisation locale de la source zéro sur CE même événement
→ EncZ de CE même événement
→ EncZ=M
→ conservation du TYPE de relation grammaticale
   (présence, absence, ordre, voisinage, transition, pattern, famille, nullité)
```

Aucune égalité brute entre unités de domaines différents.

Ses corollaires `PreservesNullity`, `PreservesDistinctMembers`, etc. doivent être sans argument supplémentaire.

Auditer et réutiliser uniquement les parties fidèles de :

```text
ScientificRebuild20260829.MirrorGapFiberSpec
ScientificRebuild20260829.TrueEventSingletonPassage
ScientificRebuild20260829.SingletonPassageEncZFactorization
ScientificRebuild20260829.FinsetChannelFactorization
Round26BASemanticPassageRaccord
ConstellationPrimePatternCrosswalk
```

Attention : ne pas réintroduire les dépendances à un faux centre `(L+R)/2` ou à un champ terminal stocké.

---

# 11. CONTRADICTION 1 — COMPOSER IMMÉDIATEMENT

Dès §25 représenté fidèlement, compiler directement :

```lean
theorem NonCentralFunctionalMirrorContradictsPrimeGrammar
    (rho : ℂ)
    (hz : ZeroNonTrivial rho)
    (hoff : BetaForZero rho ≠ 1 / 2) : False
```

ou la version subtype exactement équivalente.

Chaîne obligatoire :

```text
OFF genuine zero
→ genuine mirror distinct same Gamma
→ actual null GZ passage
→ contacts keep both identities
→ exact same-event grammar correspondence
→ EncZ=M
→ corresponding relation in canonical M
→ strict prime order / gnat_pos / von-Mangoldt rigidity excludes nullity
→ False
```

Aucune hypothèse supplémentaire.

---

# 12. NON-COMPENSATION MEMBRE-SENSIBLE

Supprimer toute mention :

```text
niveau arithmétique = C4 ouvert
```

§30 signifie : l'agrégation n'efface pas l'existence/provenance individuelle relisible par contacts.

Il ne signifie PAS une non-annulation numérique absolue de toute contribution.

Réutiliser si fidèles :

```text
SingletonPassageEncZFactorization
FinsetChannelFactorization
crosswalkRefinementEntry
zeroPrimeStepContribution
```

Conserver une ligne/passage membre-sensible avant agrégation et sa provenance dans EncZ.

---

# 13. CONTRADICTION 2 — INDÉPENDANTE

Réexposer/construire fidèlement :

```text
NonCentralContactDeformationIsVisibleAtFiniteHarmonicTowerStage
```

à partir du même vrai membre, des vrais contacts, de la Tour canonique et d'une incidence arithmétique locale réellement modifiée.

Auditer notamment :

```text
offline_orbit_internal_defect_ge_two
MirrorGapFiberSpec
RealObjectsSpine
LocalGapVonMangoldtContactSpine
FullyAlignedContactBetaWeld
```

Puis compiler indépendamment :

```lean
theorem NonCentralContactDeformationContradictsPrimeHistory
    (rho : ℂ)
    (hz : ZeroNonTrivial rho)
    (hoff : BetaForZero rho ≠ 1 / 2) : False
```

Ne pas appeler la contradiction 1 pour fermer la route 2.

---

# 14. RÉGIME TRIVIAL

Compléter réellement :

```text
BorderRelationForZeroTrivial
ZeroTrivialTwoContactInteriorGeometryDegenerates
BorderRelationForZeroTrivialRecoversCanonicalNegativePosition
ZeroTrivialUsesOwnBorderRelation
NonTrivialFiniteContactGeometryDoesNotApplyToZeroTrivial
ZeroTrivialTowerTransportIsNotNonTrivialCentralNeutralTransport
```

Corriger `EveryCompensatingZeroMustBelongToCompleteNonTrivialZeroSource` pour qu'il conclue réellement l'appartenance à la source complète, pas seulement `¬ZeroTrivial`.

---

# 15. PREMIER RETOUR

L'actuel bloc de trois premiers est seulement la fenêtre locale de deux transitions, pas `PrimeBlock` universel.

`GrammarStateForPrime` doit être une projection de M canonique.

Prouver l'existence du premier retour dans le régime utilisé avant `FIRST_RETURN_STATUS=PROVED`.

Les théorèmes « AcrossFirstReturn » doivent relier explicitement leurs deux bords à `FirstReturnForPrime`, pas seulement à deux stages arbitraires.

Réexposer :

```text
PrimeHistoryFromZerosReconstructsFirstReturnForPrime
```

---

# 16. UNIVERSALISATION

Supprimer du graphe actif le terminal conditionnel :

```text
riemannHypothesis_of_ZeroPrimeGrammarCorrespondencePreservesGapRelation
```

quand sa prémisse est elle-même équivalente à RH.

Conserver les vrais lemmes de conjugaison et le pont Mathlib, puis composer :

```text
NonCentralFunctionalMirrorContradictsPrimeGrammar
→ ZeroNonTrivialIsCentralFromPrimeGrammar
→ ZeroNonTrivialIsCentral
→ RiemannHypothesis
```

et séparément la route 2.

---

# 17. RACINE ACTIVE — ORDRE FIDÈLE

Réordonner les imports pour refléter :

```text
zero objects
→ symmetries/quartet
→ true contacts
→ canonical GZ
→ canonical M
→ Chebyshev/von Mangoldt
→ EncZ=M
→ contact cell / central event / prime environment
→ exact grammatical correspondence
→ route 1
→ canonical Tower / deformation
→ member-sensitive non-compensation
→ route 2
→ first return
→ universalisation / RH
```

`CriticalObligations` ne doit plus apparaître.

---

# 18. AUDIT ANTI-FAÇADE OBLIGATOIRE

Échec automatique si l'un des cas suivants subsiste :

```text
FamilyForZero = quartet
PatternForPrime = pair Ordering
CenterForZero : Nat prime index
CenterForZero = (L+R)/2
HarmonicTower = ContactPair
true contacts définis sur ℂ sans zerohood
PreservesGapRelation équivalent RH utilisé comme prémisse
EncZ=M seulement sur positions mais certifié grammaire complète
first-return theorem sur stages arbitraires
EveryCompensatingZero... conclut seulement ¬ZeroTrivial
```

Pour chaque objet/théorème actif, produire :

```text
SEMANTIC_MASTER_CLAUSE=
MATH_MASTER_OBJECT_OR_THEOREM=
CANONICAL_EXISTING_SOURCE=
ACTIVE_LEAN_DECLARATION=
SOURCE_TYPE=
TARGET_TYPE=
EXACT_TYPE_MATCH=
EXACT_SEMANTIC_MATCH=
REGRESSION_DATA_MATCH=
REUSES_CANONICAL_PROOF=
USED_BY_NEXT_REQUIRED_STEP=
TERMINAL_STRENGTH_HIDDEN=
FAITHFUL=
```

---

# 19. BUILD ET TERMINAUX

Exécuter :

```text
lake build RhGapCriterion
lake build RiemannHypothesisProof
lake build
```

Auditer :

```text
sorry=0
admit=0
new axioms=0
#print axioms sur chaque seam theorem et terminal
```

Axiomes admis uniquement :

```text
[propext, Classical.choice, Quot.sound]
```

Terminals attendus :

```text
NonCentralFunctionalMirrorContradictsPrimeGrammar
NonCentralContactDeformationContradictsPrimeHistory
ZeroNonTrivialIsCentralFromPrimeGrammar
ZeroNonTrivialIsCentralFromContactDeformation
ZeroNonTrivialIsCentral
AllZeroNonTrivialAreOnCriticalLine
RiemannHypothesis
```

---

# 20. CERTIFICATION FINALE — PAS DE RAPPORT PARTIEL

Ne pas produire de certification finale avant d'avoir exécuté toutes les sections 1–19.

Rapporter exactement :

```text
HEAD_INITIAL=
HEAD_FINAL=
FILES_CHANGED=
SEMANTIC_MASTER_SHA_INITIAL=
SEMANTIC_MASTER_SHA_FINAL=
SEMANTIC_MASTER_CHANGED=false
MATH_MASTER_SHA_INITIAL=
MATH_MASTER_SHA_FINAL=
MATH_MASTER_CHANGED=false
AGENTS_MD_PRESENT=false

CRITICAL_OBLIGATIONS_IMPORTED=false
RH_EQUIVALENT_INTERMEDIATE_PREMISES=0
C0_C1_C2_C3_C4_ACTIVE=false
TRUE_ZERO_OPERATIONS_TYPED_BY_ZEROHOOD=true
TRUE_ZERO_CONTACTS_TYPED_BY_ZEROHOOD=true
CONTACT_BRANCH_EXPLICIT_CONTEXT=true
NO_BRANCH_SELECTOR_REQUIRED=true
NO_BRANCH_SEARCH=true
CONTACT_REGRESSION_Z1_Z4=PASS
GZ_CANONICAL_OBJECT_REUSED=true
TOY_ZERO_GRAMMAR_PRESENT=false
OFF_MIRROR_NULL_GAP_IS_ACTUAL_GZ_ENTRY=true
M_CANONICAL_COMPLETE_GRAMMAR_REUSED=true
TOY_PRIME_GRAMMAR_PRESENT=false
SECTION_17_STATUS=PROVED
ENCZ_FULL_COMPLETE_GRAMMAR_REUSED=true
ENCZ_EQ_M_STRUCTURAL_EQUALITY=true
CENTER_IS_AXIS_POSITION_NOT_INDEX=true
CENTER_IS_NOT_ARITHMETIC_MIDPOINT=true
NO_LEFT_CONTACT_PRIMECOUNT_SELECTOR=true
CONTACT_EVENT_BLOCK_PROVENANCE_PROVED=true
CENTRAL_PRIME_OCCUPIES_CANONICAL_CENTER=true
HARMONIC_TOWER_NOT_ALIAS_ONLY=true
CANONICAL_TOWER_TRANSPORT_REUSED=true
ZERO_PRIME_GRAMMAR_CORRESPONDENCE_EXACT_PROVED=true
SAME_EVENT_GZ_TO_ENCZ_PROVENANCE=true
ZERO_PRIME_CORRESPONDENCE_EXTRA_HYPOTHESES=0
NON_COMPENSATION_FULL_MEMBER_SENSITIVE_SCOPE=true
NO_GLOBAL_NONCANCELLATION_INVENTED=true
ROUTE_1_TERMINAL_PROVED=
ROUTE_1_EXTRA_HYPOTHESES=0
ROUTE_2_TERMINAL_PROVED=
ROUTE_2_EXTRA_HYPOTHESES=0
ROUTE_2_INDEPENDENT=true
TRIVIAL_BORDER_GEOMETRY_COMPLETE=true
FIRST_RETURN_EXISTENCE_AND_BINDING_VERIFIED=true
SORRY_COUNT=0
ADMIT_COUNT=0
NEW_AXIOMS=0
AXIOMS=[propext, Classical.choice, Quot.sound]
FULL_BUILD=
RIEMANN_HYPOTHESIS_PROVED=
```

Si `RIEMANN_HYPOTHESIS_PROVED=false`, ne créer aucun nouveau blocker mathématique. Rapporter seulement l'échec d'implémentation exact :

```text
SEMANTIC_CLAUSE=
MATH_THEOREM=
LEAN_GOAL_EXACT=
CANONICAL_OBJECTS_ALREADY_AVAILABLE=
THEOREMS_TRIED=
WHY_COMPOSITION_DOES_NOT_TYPECHECK=
NO_NEW_PREMISE_INTRODUCED=true
```
