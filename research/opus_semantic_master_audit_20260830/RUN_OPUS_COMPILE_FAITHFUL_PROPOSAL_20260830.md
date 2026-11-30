# OPUS — COMPILER LA PROPOSITION LEAN FIDÈLE SANS DÉRIVER DE LA SÉMANTIQUE

## Autorité absolue

`docs/RH_STRATEGIE_SEMANTIQUE.md`

Le maître sémantique est verrouillé. Tu n'as PAS le droit de le modifier, de le réinterpréter à partir d'un échec Lean, ni de demander une nouvelle propriété sémantique pour résoudre un problème créé par l'implémentation.

La proposition à compiler est :

`formalization/rh_gap_criterion/RiemannHypothesisProofProposal.lean`

et le contrat détaillé :

`formalization/rh_gap_criterion/RiemannHypothesisProofProposal/README.md`

## Mission

1. Lis le maître sémantique EN PREMIER.
2. Lis `docs/RH_STRATEGIE_MATHEMATIQUE.md` EN SECOND.
3. Lis ensuite toute la proposition `RiemannHypothesisProofProposal/`.
4. Ne pars PAS du Lean actif `RiemannHypothesisProof/` pour décider ce que la preuve doit dire.
5. Utilise le Lean actif seulement comme source de preuves analytiques déjà saines : zêta, miroir, quartet, multiplicité, confinement.
6. Utilise les anciens théorèmes `RhGapCriterion` seulement comme provenance temporaire des résultats de reconstruction déjà démontrés ; réécris-les ensuite sous les noms directs de la proposition.
7. Compile la proposition module par module.
8. Tu peux modifier types, casts, `simp`, lemmes auxiliaires et organisation locale.
9. Tu ne peux PAS changer les énoncés sémantiques porteurs pour faire compiler.

## INTERDICTIONS

Interdit :

- `Fiber`, `Raccord`, `Carrier`, `Surface`, `Socket`, `Witness`, `DefectColumn`, `NullEntry`, `NullityTransport` ;
- l'ancienne route `(A)/(B)` ;
- `CenterPointSeparatesMirror` ;
- toute exigence « contacts différents => premier central numérique différent » ;
- tout `CenterPrimeEvent := ℂ → ℕ` qui perd l'environnement grammatical ;
- tout attachement artificiel `if mu = ... then p else ...` dans le terminal ;
- toute demande de nouvelle loi du centre au maître sémantique avant d'avoir implémenté la grammaire complète ;
- `sorry`, `admit`, nouvel axiome ;
- tout nouveau paramètre OFF dans la définition de l'histoire première ;
- toute égalité brute hauteur = gap premier ;
- rang zéro = rang premier ;
- nearest prime, moyenne, médiane ou autre règle de centre promue en loi universelle sans dérivation indépendante.

## ORDRE DE COMPILATION

### Phase A — objets analytiques / contacts / Tour

Compiler et certifier :

1. `TrueZeroContacts.lean`
2. `HarmonicTowerContacts.lean`
3. `TrueZeroGrammarEvent.lean`

Attendu :

- récupération Gamma ;
- récupération Beta ;
- paire de contacts injective ;
- miroir OFF => contacts distincts ;
- défaut radial indépendant de l'étage ;
- facteur de dilatation fixe ;
- facteur = 1 iff beta = 1/2 ;
- déformation persistante à toute branche/étage.

### Phase B — reconstruction et grammaires exactes

Compiler :

4. `DirectCanonicalPrimeGrammar.lean`
5. `CompleteZeroGrammar.lean`
6. `CanonicalPrimeEvent.lean`

`CompleteZeroGrammar.lean` est DEJA écrit dans la proposition. Ne crée pas une deuxième grammaire zéro.

Dans `DirectCanonicalPrimeGrammar.lean`, les imports historiques sont temporairement autorisés UNIQUEMENT pour confirmer les énoncés. Ensuite reconstruis les théorèmes dans la nouvelle racine sous exactement ces noms :

- `zeroSource_reconstructsCanonicalWeightedPrimeCount`
- `zeroSource_reconstructsCanonicalPrimeCountReal`
- `zeroSource_reconstructsCanonicalPrimeCount`
- `zeroSource_reconstructsCanonicalPrimePositions`
- `zeroSource_reconstructsCanonicalPrimeGaps`
- `zeroSource_reconstructsCanonicalPrimeGrammar`
- `zeroSource_reconstructsCanonicalPrimeGrammarPositions`
- `zeroSource_reconstructsCanonicalPrimeGrammarGaps`
- `zeroSource_reconstructsCanonicalPrimeTransitions`
- `zeroSource_reconstructsCanonicalPrimePatterns`
- `zeroSource_reconstructsCanonicalPrimeFamilies`
- `zeroSource_reconstructsCanonicalPrimeGrammarBoundary`
- `zeroSource_reconstructsCanonicalPrimeGrammarOrder`
- `zeroSource_reconstructsCanonicalLocalDeltaPsi`

Ne remplace jamais cette couche par le simple lemme `p != q -> max-min > 0`.

`CompleteZeroGrammar.lean` doit continuer à être uniquement la projection structurée de cette reconstruction : positions, gaps, transitions, pattern, familles, bords et ordres. Aucune nouvelle classification.

### Phase C — correspondance grammaticale membre-sensible

Compiler :

7. `ZeroPrimeGrammarCorrespondence.lean`

Les deux obligations provisoires :

```text
contactsPreserveDistinctPrimeEvents
zeroGrammarNullityIsPreservedInPrimeGrammar
```

DOIVENT devenir des théorèmes sans paramètres terminalement libres.

Route obligatoire :

```text
contacts -> même membre -> position grammaticale conservée
+ completeZeroGrammar
+ zeroSource_reconstructsCanonicalPrimeGrammar
+ positions/gaps/transitions/patterns/familles/ordre canoniques
=> événements correspondants conservés
=> nullité de la même relation conservée
```

Tu n'as pas le droit de dériver la distinction des événements de l'inégalité numérique de deux centres.

Si un objet auxiliaire est nécessaire, il doit être un objet sémantique DIRECT déjà présent dans le maître (membre, contact, événement premier, grammaire, Tour, bloc, premier retour). Aucun objet abstrait de provenance.

### Phase D — première contradiction

Le théorème :

`offlineMirror_zeroHeightGrammarContradiction`

est déjà composé correctement dans la proposition.

Une fois les deux théorèmes de Phase C démontrés, retire leurs arguments de la signature terminale.

Signature attendue à terme :

```text
offlineMirror_zeroHeightGrammarContradiction
  (e : TrueZeroGrammarEvent)
  (hoff : e.beta != 1/2) : False
```

Aucun `eventOf`, `hR3`, `hR4`, `(A)`, `(B)` dans la racine finale.

### Phase E — seconde contradiction

Compiler :

8. `OfflineContactDeformationContradiction.lean`

Démontrer :

- `offlineMirrorContactDeformation_visibleAtFiniteStage`
- `offlineContactDeformation_changesReconstructedPrimeGrammar`

La première peut utiliser le théorème des nombres premiers pour un sliver multiplicatif fixe si nécessaire.

La seconde doit conserver la provenance du même membre et de sa position grammaticale. La conclusion doit être une différence de bloc RECONSTRUIT qui contredit directement `zeroSource_reconstructsCanonicalPrimeGrammar`.

Aucune colonne de défaut et aucun indice choisi sans provenance.

### Phase F — premier retour

Compiler :

9. `CanonicalPrimeFirstReturn.lean`

Le premier retour doit rester une propriété de l'histoire première canonique. Le même membre est conservé aux deux bords par ses contacts et par la Tour ; ne crée aucun mécanisme abstrait de transport.

### Phase G — terminal

Compiler :

10. `RiemannHypothesis.lean`
11. `RiemannHypothesisProofProposal.lean`

Résultat attendu :

```text
RIEMANN_HYPOTHESIS_PROVED = true
```

avec une signature finale sans hypothèse terminale cachée.

Le seul argument externe toléré provisoirement est `NoRealZetaZeroInOpenUnitSegment` si le pont exact vers la définition Mathlib l'exige encore ; signale-le séparément comme pont classique orthogonal.

## Liberté laissée à Opus

Tu as les mains libres pour :

- corriger des erreurs de syntaxe de la proposition ;
- changer un `abbrev` en `def` ;
- choisir une représentation Lean plus ergonomique d'un événement DIRECT, à condition de ne perdre aucun champ sémantique ;
- ajouter des lemmes locaux nommés directement ;
- optimiser les preuves ;
- remplacer les imports historiques par des preuves neuves ;
- réordonner des fichiers si la dépendance l'exige.

Tu n'as PAS les mains libres pour :

- changer la stratégie ;
- supprimer une rigidité ;
- remplacer une relation grammaticale par une autre ;
- remettre en cause un acquis sémantique à partir du compilateur ;
- déclarer un nouveau « gap sémantique » ;
- modifier le maître sémantique.

## Rapport final obligatoire

Rends :

```text
HEAD_INITIAL=
HEAD_FINAL=
PUSHED=
FILES_CHANGED=
FULL_BUILD=
PROPOSAL_BUILD=
SORRY_COUNT=
ADMIT_COUNT=
NEW_AXIOMS=
AXIOMS=

TRUE_CONTACTS_COMPILE=
HARMONIC_TOWER_COMPILE=
ZERO_GRAMMAR_COMPLETE=
ZERO_SOURCE_RECONSTRUCTS_CANONICAL_PRIME_GRAMMAR=
CANONICAL_PRIME_EVENT_COMPLETE=
CONTACTS_PRESERVE_DISTINCT_PRIME_EVENTS=
ZERO_GRAMMAR_NULLITY_PRESERVED_IN_PRIME_GRAMMAR=
FIRST_OFF_CONTRADICTION_UNCONDITIONAL=
FINITE_STAGE_OFF_DEFORMATION_VISIBLE=
OFF_DEFORMATION_CHANGES_RECONSTRUCTED_GRAMMAR=
SECOND_OFF_CONTRADICTION_UNCONDITIONAL=
CANONICAL_PRIME_FIRST_RETURN_COMPILE=
ALL_NONTRIVIAL_ZEROS_ON_CRITICAL_LINE=
RIEMANN_HYPOTHESIS_PROVED=

LEGACY_IMPORTS_REMAINING=
EXTRA_SEMANTIC_OBJECTS_INTRODUCED=
LEAN_TO_SEMANTIC_REASONING_USED=false
SEMANTIC_MASTER_MODIFIED=false
```

Si un objectif ne compile pas, donne le but Lean exact et continue sur toutes les autres couches indépendantes. Ne reformule pas le maître pour faire disparaître le but.
