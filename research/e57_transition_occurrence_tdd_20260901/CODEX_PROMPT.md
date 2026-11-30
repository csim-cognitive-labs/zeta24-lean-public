# CODEX — E57 TRANSITION OCCURRENCE TDD -> TERMINAL RH

Travaille sur `main` uniquement dans `csim-cognitive-labs/neuro-symbolic-consensus`.

## OBJECTIF

Implémenter et compiler la nouvelle route mathématique E55/E56/E57 : trois zéros, deux passages, transitions indexées, puis quartet OFF. Ne cherche aucune nouvelle théorie et ne remplace aucune cible par une hypothèse.

La sortie terminale `RH_FOUND=true` n'est autorisée que si un théorème Lean inconditionnel `RiemannHypothesis_proved : RiemannHypothesis` compile réellement avec `sorry=0`, `admit=0`, aucun nouvel axiome et aucune prémisse RH-équivalente.

## AUTORITÉS À LIRE DANS CET ORDRE

1. `docs/RH_STRATEGIE_SEMANTIQUE.md`
2. `docs/RH_STRATEGIE_MATHEMATIQUE.md`
3. `docs/RH_MAITRE_MATHEMATIQUE_E55_ECARTS_REELS.md`
4. `docs/RH_MAITRE_MATHEMATIQUE_E55_TRIPLE_OFF.md`
5. `docs/RH_MAITRE_MATHEMATIQUE_E56_QUARTET_TRIPLES.md`
6. `docs/RH_MAITRE_MATHEMATIQUE_E57_TRANSITIONS_TRIPLES.md`
7. `docs/RH_METHODOLOGIE_TROIS_ZEROS_E55.md`
8. `docs/RH_TDD_E57_TRANSITION_OCCURRENCE_FIDELITY.md`

Lean ne justifie pas la mathématique. Il la transcrit.

## INTERDICTIONS

- N'utiliser AUCUN corpus à 100 zéros.
- Ne jamais écrire `DeltaT = primeGap`.
- Ne jamais supposer `all zero gaps positive`, `zeroHeight injective`, `beta=1/2` ou RH.
- Ne pas utiliser comme prémisse un théorème déjà certifié RH-équivalent (`SamePassageGrammaticalRelationIsPreserved`, `FiberedMZEqM`, etc.).
- Aucun `height -> prime`, rang zéro = rang premier, nearest prime, midpoint, branch search, `contactIndex` search ou stage search comme définition publique.
- Ne pas prétendre que les transitions INTRINSÈQUES actuelles de GZ égalent M : E49 montre que c'est faux dans la définition active. La transition à rigidifier est l'occurrence TRANSFORMÉE/RECONSTRUITE du passage après raccord réel à son arête.
- Aucun `sorry`, `admit`, nouvel axiome, structure contenant la conclusion terminale comme champ, ou hard-code des 15/70 contrôles.

## FAIT CENTRAL À CONSERVER

Une transition est une OCCURRENCE :

`Theta_n := (n, tau_n)`

avec

`tau_n = transformOf (p n % 6) (p (n+1) % 6)`.

L'indice est obligatoire : `tau55` peut se répéter à deux arêtes successives, mais `Theta_n != Theta_(n+1)`.

## SOCLE LEAN DÉJÀ AJOUTÉ

Compiler d'abord :

`formalization/rh_gap_criterion/RhGapCriterion/Round27NTripleTransitionRigidity.lean`

Il fournit notamment :

- `TransitionOccurrence`
- `canonicalTransitionOccurrence`
- `reconstructedTransitionOccurrence`
- `reconstructedTransitionLabel_eq_canonical`
- `reconstructedTransitionOccurrence_eq_canonical`
- `adjacentCanonicalTransitionOccurrences_ne`
- `reconstructedTripleTransitionPair_eq_canonical`
- `no_single_transition_occurrence_double_localization`
- `TripleTransitionRigidity`
- `tripleTransitionRigidity`

Corrige uniquement les erreurs de transcription si ce fichier ne compile pas. Ne change pas les énoncés mathématiques pour satisfaire Lean.

## THÉORÈMES EXISTANTS À RÉUTILISER

### Indexation trois membres / deux passages

Dans `ZeroPrimeGrammarCapture.lean` :

- `zeroConstellationWindowGaps_length`
- `zeroTransitionSuccession_length`
- `zipWith_tail_getElem`
- `zeroConstellationWindowGaps_getElem`
- `capture_encodes_canonical_prime_grammar`
- `capture_preserves_transitions`
- `capture_preserves_transition_succession`

Les gaps et transitions internes sont indexés par les mêmes paires de membres consécutifs. Ne confonds cependant pas la valeur de la transition intrinsèque historique avec la transition transformée.

### EncZ/M et von Mangoldt

Dans `ScientificRebuild20260828/VonMangoldtRigidGrammar.lean` :

- `vonMangoldt_prime_position_lock`
- `vonMangoldt_prime_gap_lock`
- `vonMangoldt_grammar_lock`
- `vonMangoldt_grammar_transitions_lock`
- `vonMangoldt_grammar_order_lock`
- `vonMangoldt_cell_lock`

Dans `PrimeHistoryFromZeros.lean` :

- `ZerosReconstructWholePrimeGrammar`
- `ZerosReconstructTransitionForPrime`
- `PrimeHistoryFromZerosInheritsStrictPositivity`

Dans `Round25G2CGrammarBridge.lean` :

- `zeroReconstructedRelationOf_eq`
- `zeroReconstructedGrammarPairClass_eq_canonicalGrammarPairClass`

### Tour / gap premier

Dans `ScientificRebuild20260829/PreOffTowerPrimeGapCoupling.lean` :

- `canonicalPrimeEdgeLogWidth_pos`
- `towerHeightSpanOnPrimeEdge_sub`
- `towerHeightSpanOnPrimeEdge_eq_iff`
- `towerHeightSpanDifference_eq_zero_iff`
- `preOff_twoChannel_zeroPrimeGap_rigidity`

### Quartet / miroir / contacts

Réutiliser les théorèmes existants de vrai miroir, quartet complet, même hauteur, complément radial, multiplicité, contacts distincts, inversion exacte `(L,R,m)->(T,beta)`, E44 radial defect et transport membre-sensible. Ne remplace pas un vrai OFF hypothétique par les contrôles synthétiques E56 dans une preuve universelle.

## MÉTHODE MATHÉMATIQUE IMPOSÉE

### Étape A — avant OFF : trois vrais zéros

Prendre trois vrais zéros consécutifs `Z0,Z1,Z2`.

Former les deux passages réels :

`E0=(Z0,Z1)` et `E1=(Z1,Z2)`.

Le TDD doit raccorder chaque passage, depuis ses deux extrémités et leurs vrais transports/contacts, à UNE occurrence de transition transformée canonique :

`E0 -> Theta_n`

`E1 -> Theta_(n+1)`.

Les deux occurrences sont distinctes par indice, même si leurs labels Transform6 sont identiques.

### Étape B — théorème TDD principal

Prouver sans RH :

`SamePassageTransitionOccurrenceFidelity_proved`.

Contenu exact : un passage réel de GZ, identifié depuis ses deux membres et leur provenance réelle, possède une unique occurrence de transition transformée ; cette occurrence est exactement celle verrouillée dans EncZ/M par von Mangoldt.

La preuve doit descendre des objets primitifs :

`3 zeros -> 2 passages -> 3 transports -> 2 recouvrements -> occurrences -> encodeur zero -> EncZ -> von Mangoldt transition/transitionOrder -> M`.

Ne pas définir cette fidélité par RH ni la supposer.

### Étape C — universaliser E56, pas le hard-coder

Pour un vrai zéro OFF hypothétique `rho=beta+iT`, construire son vrai quartet :

`rho`, `rho*`, `conj rho`, `conj rho*`.

Insérer la paire supérieure et la paire inférieure dans deux triples de vrais membres comme le maître E56.

À partir des vrais contacts/Tour, dériver la propriété structurelle qui correspond à E56 : le passage miroir de même hauteur possède localement deux occurrences/arêtes candidates distinctes, tandis que le passage voisin n'en possède qu'une.

Cette généralisation doit être mathématique et universelle ; ne pas utiliser `70/70` comme prémisse.

### Étape D — contradiction

Le même passage OFF ne peut pas avoir deux occurrences distinctes si `SamePassageTransitionOccurrenceFidelity_proved` donne l'unicité.

Si le passage OFF réclame `Theta_n` et `Theta_(n+1)`, l'unicité force leur égalité. Mais :

`adjacentCanonicalTransitionOccurrences_ne n`.

Donc contradiction.

Le quartet impose la même anomalie sur la fibre conjuguée ; ne pas supprimer la moitié inférieure.

Conclure `beta=1/2` pour tout vrai zéro non trivial, puis `RiemannHypothesis`.

## TDD

Travaille par petits théorèmes compilables, dans cet ordre :

1. compiler `Round27NTripleTransitionRigidity.lean` ;
2. theorem de raccord d'un passage à une occurrence transformée ;
3. unicité de l'occurrence du même passage ;
4. theorem de paire de passages sur un triple ;
5. theorem de quartet OFF -> deux triples ;
6. theorem universel de double localisation OFF ;
7. contradiction par `no_single_transition_occurrence_double_localization` / `adjacentCanonicalTransitionOccurrences_ne` ;
8. centralité ;
9. RH.

Après chaque étape, compiler le module ciblé avant de continuer.

## COMPILATION ET AUDIT

Depuis `formalization/rh_gap_criterion` :

```bash
lake env lean RhGapCriterion/Round27NTripleTransitionRigidity.lean
lake build
```

Puis compiler explicitement chaque nouveau module terminal.

Auditer :

```text
sorry=0
admit=0
new axioms=0
```

`#print axioms` sur tous les théorèmes TDD et terminaux.

Axiomes autorisés seulement selon la politique du dépôt : `propext`, `Classical.choice`, `Quot.sound`.

## CRITÈRE TERMINAL

Le travail n'est terminé que si :

```text
ROUND27N_COMPILES=true
TRANSITION_OCCURRENCE_VON_MANGOLDT_LOCK=true
SAME_PASSAGE_TRANSITION_OCCURRENCE_FIDELITY=true
FIDELITY_DERIVED_FROM_PRIMITIVES=true
OFF_DOUBLE_LOCALIZATION_GENERALIZED=true
FULL_QUARTET_USED=true
THREE_ZERO_METHOD_USED=true
NO_RH_EQUIVALENT_PREMISE=true
FULL_BUILD_GREEN=true
SORRY_COUNT=0
ADMIT_COUNT=0
NEW_AXIOMS=0
```

et qu'un théorème inconditionnel compile :

`RiemannHypothesis_proved : RiemannHypothesis`.

Seulement dans ce cas déclarer :

`RH_FOUND=true`.

Si un TDD échoue, ne contourne pas la difficulté par une hypothèse : localise le lemme primitif manquant et implémente-le, puis recommence le build.
