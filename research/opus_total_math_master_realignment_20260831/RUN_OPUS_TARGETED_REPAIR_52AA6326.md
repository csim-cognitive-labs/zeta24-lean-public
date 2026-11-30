# OPUS — CORRECTION CIBLÉE DE `52aa6326` APRÈS AUDIT DE FIDÉLITÉ

## AUTORITÉS

Travailler uniquement sur `main`.

HEAD de départ attendu : descendant de `1b41da1d75265f03e743f2f4f08de09a1988dd21`.

Lire intégralement avant tout code :

1. `docs/RH_STRATEGIE_SEMANTIQUE.md` — autorité absolue, LECTURE SEULE.
2. `docs/RH_STRATEGIE_MATHEMATIQUE.md` — traduction normative renforcée après audit de `52aa6326`.
3. `CLAUDE.md` et `AGENTS.md` — gouvernance seulement.
4. le code canonique existant dans `RhGapCriterion/` AVANT de modifier `RiemannHypothesisProof/`.

Ne modifier ni le maître sémantique ni le maître mathématique pendant cette mission.

Enregistrer et certifier leurs blob SHA avant/après.

---

# OBJET DE CETTE MISSION

`52aa6326` compile, mais l'audit a montré une substitution systématique de modèles : plusieurs objets canoniques existants ont été remplacés par des définitions nouvelles plus faibles portant les bons noms. Le build vert ne certifie donc pas la fidélité.

La mission n'est PAS une nouvelle reconstruction à zéro. Elle est une **migration ciblée des preuves canoniques existantes vers l'API publique du maître**, puis la composition directe des deux contradictions.

Règle absolue :

```text
REUSE_CANONICAL_MATHEMATICS=true
REWRITE_CANONICAL_OBJECT_FROM_SCRATCH=false
SEMANTIC_FACADE_BY_RENAMING=false
```

Ne créer aucun C0/C1/C2/C3/C4, aucun nouveau verrou, aucun proxy de fermeture, aucun `def : Prop` servant de dette terminale.

---

# 1. SUPPRIMER L'ARCHITECTURE `CriticalObligations`

Le fichier actif :

```text
RiemannHypothesisProof/CriticalObligations.lean
```

contient encore l'architecture C0–C4 et déclare à tort `PrimeHistoryFromZeros` non définissable.

Actions obligatoires :

```text
- retirer CriticalObligations de la racine active ;
- retirer son import de Universalisation ;
- éliminer du graphe actif C0_consumed, PreservesDistinctMembers, PreservesNullity,
  strength_of_C1_and_C2 et toute qualification C0/C1/C2/C3/C4 ;
- conserver uniquement les lemmes arithmétiques réellement utiles sous leurs noms sémantiques,
  si et seulement s'ils sont consommés directement par la chaîne canonique ;
- déplacer les audits de force/raccourcis hors du graphe RH actif s'ils doivent être conservés.
```

`PrimeHistoryDistinctEventsCannotCarryNullCorrespondingRelation` peut rester comme conséquence arithmétique du §27, mais jamais comme C0 ou prémisse libre.

---

# 2. RÉTABLIR LES OBJETS CANONIQUES DE ZÉTA AU LIEU DE LES DUPLIQUER

`RiemannHypothesisProof/ZeroObjects.lean` redéfinit actuellement `ZeroTrivial`, `ZeroNonTrivial` et `MultiplicityForZero` alors que le corpus possède déjà les objets canoniques.

Auditer et réexposer notamment :

```text
RhGap.IsTrivialZetaZero
RhGap.IsNontrivialZetaZero
RhGap.reflectConjZero
RhGap.zetaZeroMultiplicity
```

L'API publique peut garder les noms du maître :

```text
ZeroTrivial
ZeroNonTrivial
FunctionalMirrorForZero
MultiplicityForZero
```

mais ils doivent être `abbrev`, notation, alias transparent ou interface accompagnée d'une équivalence exacte prouvée avec les objets canoniques, pas une seconde définition mathématique.

Réutiliser les bonnes preuves analytiques déjà obtenues dans `ZetaReflection.lean` / `ZeroSymmetries.lean` en les retargetant sur l'objet canonique.

Certifier :

```text
ZERO_NONTRIVIAL_PARALLEL_DEFINITION=false
ZERO_TRIVIAL_PARALLEL_DEFINITION=false
MULTIPLICITY_PARALLEL_DEFINITION=false
```

---

# 3. RÉPARER LES CONTACTS — NE PAS FORCER LA BRANCHE PRINCIPALE

`52aa6326` définit actuellement :

```text
contactPhase = arctan(Gamma/Beta)
LeftContactForZero = exp(contactPhase/Gamma)
RightContactForZero = exp((contactPhase + stage*pi)/Gamma)
```

Cette construction choisit implicitement la branche tangentielle principale et n'est pas l'objet canonique du projet.

Elle doit être supprimée comme définition publique.

Réutiliser/auditer :

```text
RhGap.trueZeroTangentContact
RhGap.trueZeroTangentStageRight
RhGap.e44RecoveredGamma
RhGap.e44TangentRecoveredBeta
```

La périodicité tangentielle peut nécessiter un indice interne. La règle « une seule vraie paire de contacts » signifie que l'événement canonique fixe cette occurrence ; elle ne signifie PAS `k=0`.

L'API `ContactPairForZero rho stage` doit être construite à partir des **contacts canoniques**, avec l'indice interne déterminé par le même événement/provenance canonique, ou exposer directement la paire canonique déjà obtenue.

Interdictions :

```text
NO_PRINCIPAL_BRANCH_FORCING=true
NO_CONTACT_VALUE_CHANGE=true
NO_INVERSION_BY_CONSTRUCTION=true
```

## Test de régression obligatoire

Vérifier contre `docs/RH_EXPERIMENTS.md`, sans utiliser ces valeurs comme définitions :

```text
Z1 beta=0.5 gamma=14.134725141735
L=2.711958785357 R=3.386956682246

Z2 beta=0.5 gamma=21.022039638772
L=4.797132274455 R=5.570367919385

Z3 beta=0.5 gamma=25.010857580146
L=6.175152195952 R=7.001627926974

Z4 beta=0.5 gamma=30.424876125860
L=10.203703046819 R=11.313628568043
```

Rapporter l'erreur numérique et `CONTACT_REGRESSION_Z1_Z4=PASS/FAIL`.

Aucune implémentation de contacts n'est fidèle si ce test échoue.

---

# 4. RÉPARER CELLULE / CENTRE / PREMIER CENTRAL

`52aa6326` contient actuellement :

```text
TowerContactWithAlgebraicAxis rho stage := PrimeCount floor(LeftContactForZero rho stage)
CenterForZero rho stage := TowerContactWithAlgebraicAxis rho stage + 1
CentralPrimeForZero rho stage := PrimeAtIndex (CenterForZero rho stage)
```

C'est infidèle au maître.

`CenterForZero` est le **centre géométrique/algébrique de la cellule du même membre**, pas un indice naturel dans la suite des premiers.

Actions :

```text
- donner à CenterForZero le type de position sur l'axe exigé par l'objet canonique ;
- réutiliser la vraie relation contact/cellule/centre déjà prouvée dans le corpus ;
- CentralPrimeForZero doit être le vrai premier qui OCCUPE ce centre ;
- prouver CenterForZeroIsOccupiedByCentralPrimeForZero avec la relation canonique ;
- TowerContactWithAlgebraicAxis ne doit pas être PrimeCount(floor L) sauf theorem indépendant d'égalité canonique ;
- supprimer CentralPrimeSeparatesIffPrimeCountSeparates et CentralPrimeDoesNotSeparate_of_noPrimeInSliver du chemin critique : ils analysent le sélecteur artificiel de 52aa et ne constituent pas le blocker du maître.
```

Ne pas réintroduire le vieux centre `(L+R)/2` s'il n'est pas le centre canonique du maître. Réutiliser seulement une ancienne preuve qui passe le test de type, de sens et les données de référence.

Certifier :

```text
CENTER_IS_GEOMETRIC_AXIS_POSITION=true
CENTER_IS_NAT_PRIME_INDEX=false
LEFT_CONTACT_PRIMECOUNT_SELECTOR_PRESENT=false
CENTRAL_PRIME_OCCUPIES_CANONICAL_CENTER=true
```

---

# 5. RESTAURER GZ — PAS DE GRAMMAIRE JOUET

Supprimer/remplacer les définitions simplifiées de `ZeroGrammar.lean` qui donnent :

```text
ZeroNeighborhood = fibre de même Gamma
TransitionForZero = compare Gamma
PatternForZero = paire de Ordering
FamilyForZero = FunctionalQuartetForZero
OrderForZero = Gamma strict seul
ZeroCountAtHeight = Set de membres sans multiplicité
```

Le GZ canonique du projet est :

```text
RhGap.zeroConstellationGrammarBlockOf RhGap.canonicalZetaZeroSource T n k
```

avec ses champs réels :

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

Réexposer les projections du maître depuis CET objet.

Réutiliser les théorèmes canoniques déjà présents, notamment les familles :

```text
primeDeterminedZeroSource_eq_canonical
prime_determined_zero_complete_grammar_eq_canonical
prime_determined_zero_members_eq_canonical
prime_determined_zero_heights_eq_canonical
prime_determined_zero_multiplicities_eq_canonical
prime_determined_zero_symmetries_eq_canonical
prime_determined_zero_gaps_eq_canonical
prime_determined_zero_transitions_eq_canonical
prime_determined_zero_patterns_eq_canonical
prime_determined_zero_families_eq_canonical
prime_determined_zero_member_order_eq_canonical
prime_determined_zero_transition_order_eq_canonical
prime_determined_zero_pattern_order_eq_canonical
prime_determined_zero_family_order_eq_canonical
```

Règles :

```text
FamilyForZero ≠ FunctionalQuartetForZero
ZeroCountAtHeight = vrai recensement compatible avec multiplicité
GapForZero = vraie entrée de gaps de GZ pour les membres concernés
```

Certifier :

```text
GZ_CANONICAL_OBJECT_REUSED=true
TOY_ZERO_GRAMMAR_PRESENT=false
ZERO_FAMILY_EQUALS_QUARTET=false
ZERO_COUNT_PRESERVES_MULTIPLICITY=true
```

---

# 6. RESTAURER M — PAS DE GRAMMAIRE PREMIÈRE JOUET

Le M canonique est :

```text
RhGap.completeGrammarBlockOf RhGap.piCount RhGap.p RhGap.gnat n k
```

Réutiliser :

```text
RhGap.p
RhGap.piCount
RhGap.gnat
RhGap.CompleteGrammarBlock
RhGap.completeGrammarBlockOf
```

Supprimer comme représentations canoniques :

```text
PatternForPrime = paire de Ordering.lt
FamilyForPrime = valeur d'un seul gap
TransitionForPrime = simple compare des valeurs si cela remplace Transform6 canonique
GapForPrime(m,n) = distance absolue arbitraire si le theorem vise le gap canonique successif
```

Les API publiques du maître doivent être des projections de M, pas de nouvelles définitions.

Certifier :

```text
M_CANONICAL_COMPLETE_GRAMMAR_REUSED=true
TOY_PRIME_GRAMMAR_PRESENT=false
```

---

# 7. RÉTABLIR ENCZ=M — LE « BLOCKER §17 » DE 52AA EST INVALIDÉ

Ne pas redévelopper une nouvelle somme explicite sur tous les zéros avant de reconnaître les acquis formels déjà présents.

Réutiliser directement :

```text
RhGap.zerosPrimeCount
RhGap.zerosPrimePosition
RhGap.zerosPrimeGap
```

et :

```text
RhGap.zero_completeGrammarBlock_eq_prime_completeGrammarBlock
RhGap.ScientificRebuild20260828.vonMangoldtReconstructedGrammar
RhGap.ScientificRebuild20260828.vonMangoldt_grammar_lock
RhGap.ScientificRebuild20260828.vonMangoldt_prime_count_lock
RhGap.ScientificRebuild20260828.vonMangoldt_prime_position_lock
RhGap.ScientificRebuild20260828.vonMangoldt_prime_gap_lock
RhGap.ScientificRebuild20260828.vonMangoldt_grammar_positions_lock
RhGap.ScientificRebuild20260828.vonMangoldt_grammar_gaps_lock
RhGap.ScientificRebuild20260828.vonMangoldt_grammar_transitions_lock
RhGap.ScientificRebuild20260828.vonMangoldt_grammar_pattern_lock
RhGap.ScientificRebuild20260828.vonMangoldt_grammar_family_lock
RhGap.ScientificRebuild20260828.vonMangoldt_grammar_order_lock
```

Exposer sous les noms du maître :

```text
PrimeHistoryFromZeros
ZerosReconstructPrimeCount
ZerosReconstructPrimePositions
ZerosReconstructGapForPrime
ZerosReconstructTransitionForPrime
ZerosReconstructPatternForPrime
ZerosReconstructFamilyForPrime
ZerosReconstructOrderForPrime
PrimeHistoryFromZerosEqualsPrimeHistory
```

sans façade `PrimeHistoryFromZeros := PrimeHistory` et sans rang zéro = rang premier.

Après migration :

```text
ENCZ_EXISTING_ZERO_CHANNEL_REUSED=true
ENCZ_EQ_M_REEXPOSED=true
SECTION_17_STATUS=PROVED
```

Il est interdit de rapporter à nouveau « PrimeHistoryFromZeros non définissable sous Mathlib » sans réfuter explicitement chacun des théorèmes ci-dessus par son type exact.

---

# 8. RÉPARER CHEBYSHEV / VON MANGOLDT

Ne pas compter comme preuve de rigidité un theorem `DeterminesX` obtenu par `rfl` uniquement parce que X a été redéfini de façon triviale.

Réutiliser `RhGap.ScientificRebuild20260828.VonMangoldtRigidGrammar` et ses locks structurels.

Chaque theorem public `VonMangoldtRelationDetermines*` doit être une réexposition/composition de la rigidité canonique correspondante.

---

# 9. RÉPARER HARMONICTOWER

`HarmonicTower rho stage := ContactPairForZero rho stage` ne suffit pas comme représentation de la Tour.

Réutiliser/auditer les lois canoniques :

```text
RhGap.towerCharacter
RhGap.transformedZeroScaleCocycle
```

et les théorèmes existants de transport exact, notamment ceux composant contacts, pivot/Tour et même membre.

Les théorèmes de conservation ne doivent pas être de simples `rfl : X = X` lorsque le maître exige une loi de transport.

La persistance de la déformation miroir doit être démontrée sur les contacts canoniques réparés.

Certifier :

```text
HARMONIC_TOWER_NOT_ALIAS_ONLY=true
CANONICAL_TOWER_TRANSPORT_REUSED=true
```

---

# 10. RÉPARER LA NON-COMPENSATION

Supprimer du code actif tout commentaire/architecture disant :

```text
non-compensation seulement contacts+ZeroGrammar ; observable arithmétique = C4 ouvert
```

Le §30 est un acquis membre-sensible complet.

Auditer et réutiliser, lorsqu'ils sont fidèles, les modules existants qui conservent la provenance individuelle vers EncZ, notamment :

```text
ScientificRebuild20260829/SingletonPassageEncZFactorization.lean
ScientificRebuild20260829/FinsetChannelFactorization.lean
ScientificRebuild20260829/ActualFiberedGrammar.lean
```

Ne réintroduire aucun `Fiber` dans l'API publique : réutiliser seulement leurs théorèmes sous les objets canoniques.

Produire directement `CollectiveCompensationDoesNotEraseIndividualZero` avec la portée du maître, puis consommer ce theorem dans la route 2.

---

# 11. COMPOSER `ZeroPrimeGrammarCorrespondenceExact` SANS C1/C2

Le theorem exact doit être construit par composition de :

```text
contacts canoniques membre-sensibles
+ GZ canonique
+ EncZ canonique
+ EncZ=M
+ M canonique rigidifié.
```

Puis ses projections : position, voisinage, gap relation, transition, pattern, famille, ordre, présence/absence, nullité, distinction des membres.

Elles ne doivent jamais apparaître comme arguments libres d'un theorem terminal.

Produire directement :

```lean
theorem NonCentralFunctionalMirrorContradictsPrimeGrammar
    (rho : ℂ)
    (hz : ZeroNonTrivial rho)
    (hoff : BetaForZero rho ≠ 1 / 2) : False
```

sans autre hypothèse.

Aucun transport Tour requis pour cette route.

---

# 12. COMPOSER LA ROUTE 2 DIRECTEMENT

À partir des objets canoniques réparés, produire directement :

```lean
theorem NonCentralContactDeformationContradictsPrimeHistory
    (rho : ℂ)
    (hz : ZeroNonTrivial rho)
    (hoff : BetaForZero rho ≠ 1 / 2) : False
```

sans C3/C4 ni appel de la route 1.

Consommer :

```text
contacts canoniques distincts
Tour canonique
persistance de la déformation
visibilité arithmétique finie acquise
non-compensation membre-sensible
EncZ=M
M immuable / von Mangoldt rigide.
```

Si une déclaration canonique existe déjà sous un ancien nom, la réexposer ; ne recréer aucun « blocker ».

---

# 13. RÉPARER LE RÉGIME TRIVIAL

`ZeroTrivialHasNoContactGeometry` ne suffit pas à §5.

Implémenter/réexposer :

```text
BorderRelationForZeroTrivial
BorderRelationForZeroTrivialRecoversCanonicalNegativePosition
ZeroTrivialUsesOwnBorderRelation
NonTrivialFiniteContactGeometryDoesNotApplyToZeroTrivial
ZeroTrivialTowerTransportIsNotNonTrivialCentralNeutralTransport
```

Corriger le theorem :

```text
EveryCompensatingZeroMustBelongToCompleteNonTrivialZeroSource
```

pour qu'il conclue réellement l'appartenance à la source non triviale sous ses hypothèses correctes ; ne pas laisser un theorem qui ne conclut que `¬ ZeroTrivial` sous ce nom.

---

# 14. RÉPARER LE PREMIER RETOUR

Ne pas identifier `PrimeBlock` universellement à la seule fenêtre de trois premiers. La fenêtre de deux transitions est un sous-bloc/localisation.

`GrammarStateForPrime` doit provenir de la grammaire M canonique, pas d'un triplet ad hoc.

Prouver l'existence du premier retour dans le régime où le maître l'utilise ; ne pas certifier `FIRST_RETURN_STATUS=PROVED` avec une hypothèse `∃ m` laissée au caller.

Les théorèmes :

```text
HarmonicTowerPreservesSameZeroAcrossFirstReturn
FirstReturnContactsRecoverSameGamma
FirstReturnContactsRecoverSameBeta
FirstReturnContactsRecoverSameZero
```

doivent relier explicitement les deux bords/stages au `FirstReturnForPrime` canonique. Deux stages arbitraires ne suffisent pas.

Réexposer également :

```text
PrimeHistoryFromZerosReconstructsFirstReturnForPrime
```

depuis EncZ=M.

---

# 15. NE PLUS ARCHIVER AVANT MIGRATION

Ne déplacer, supprimer ou retirer aucun nouveau module canonique de `RhGapCriterion` ou des archives tant que ses théorèmes utiles n'ont pas été :

```text
1. identifiés ;
2. typés ;
3. comparés au maître ;
4. réexposés sous l'API canonique ;
5. consommés par le successeur requis ;
6. compilés dans la racine active.
```

`RhGapCriterion` peut et doit être importé comme corpus de preuve canonique. La règle de nomenclature concerne l'API publique, pas l'interdiction de dépendances internes fidèles.

---

# 16. CERTIFICATION DE FIDÉLITÉ OBLIGATOIRE

Pour CHAQUE objet/théorème du chemin RH, fournir :

```text
SEMANTIC_MASTER_CLAUSE=
MATH_MASTER_OBJECT_OR_THEOREM=
CANONICAL_EXISTING_SOURCE=
ACTIVE_LEAN_DECLARATION=
EXACT_TYPE_MATCH=true/false
EXACT_SEMANTIC_MATCH=true/false
REGRESSION_DATA_MATCH=true/false/not_applicable
REUSES_CANONICAL_PROOF=true/false
USED_BY_NEXT_REQUIRED_STEP=true/false
FAITHFUL=true/false
```

Puis seulement le résumé global :

```text
HEAD_INITIAL=
HEAD_FINAL=
SEMANTIC_MASTER_SHA_INITIAL=
SEMANTIC_MASTER_SHA_FINAL=
SEMANTIC_MASTER_CHANGED=false
MATH_MASTER_SHA_INITIAL=
MATH_MASTER_SHA_FINAL=
MATH_MASTER_CHANGED=false

CRITICAL_OBLIGATIONS_IMPORTED=false
C0_C4_ACTIVE=false
SEMANTIC_FACADE_REDEFINITIONS=0
PARALLEL_ZERO_OBJECTS=0
PRINCIPAL_BRANCH_CONTACT_REWRITE_PRESENT=false
CONTACT_REGRESSION_Z1_Z4=PASS
CENTER_IS_GEOMETRIC_AXIS_POSITION=true
CENTER_IS_NAT_PRIME_INDEX=false
LEFT_CONTACT_PRIMECOUNT_SELECTOR_PRESENT=false
GZ_CANONICAL_OBJECT_REUSED=true
TOY_ZERO_GRAMMAR_PRESENT=false
ZERO_FAMILY_EQUALS_QUARTET=false
ZERO_COUNT_PRESERVES_MULTIPLICITY=true
M_CANONICAL_COMPLETE_GRAMMAR_REUSED=true
TOY_PRIME_GRAMMAR_PRESENT=false
ENCZ_EXISTING_ZERO_CHANNEL_REUSED=true
ENCZ_EQ_M_REEXPOSED=true
SECTION_17_STATUS=PROVED
HARMONIC_TOWER_NOT_ALIAS_ONLY=true
CANONICAL_TOWER_TRANSPORT_REUSED=true
NON_COMPENSATION_FULL_SCOPE=true
FIRST_RETURN_EXISTENCE_PROVED=true
FIRST_RETURN_STAGES_BOUND=true
ROUTE_1_NO_EXTRA_HYPOTHESES=true
ROUTE_2_NO_EXTRA_HYPOTHESES=true

SORRY_COUNT=0
ADMIT_COUNT=0
NEW_AXIOMS=0
AXIOMS=[propext, Classical.choice, Quot.sound]
FULL_BUILD=
RIEMANN_HYPOTHESIS_STATUS=
```

Un build vert ne permet pas de mettre `FAITHFUL=true` si une façade ou un modèle simplifié subsiste.

Si une migration précise échoue, rapporter :

```text
IMPLEMENTATION_FIDELITY_FAILURE
```

avec le type exact de la preuve canonique disponible et le type exact de l'API attendue. Ne jamais convertir cet échec en nouveau verrou mathématique ou en remise en question d'un acquis du maître.
