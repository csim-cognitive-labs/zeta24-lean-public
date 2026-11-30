# Audit RHV4 — maîtres du 15 septembre 2026

## Résultat et périmètre

Certification arrêtée à F16/F19. Aucune preuve RH conforme au maître courant
n'est produite. Les trois maîtres sont inchangés. Le théorème historique et ses
preuves sont conservés, mais ne constituent pas une certification actuelle.

Base : `08234627a951ab1c750b1e5dd1e21b5e3c799dd8`.
État initial et sauvegarde de la branche divergente : `sync.txt`.

## Classement avant production

Le maître Lean courant regroupe F01–F15 dans un seul paragraphe : il ne donne
pas quinze contrats numérotés séparément. Les libellés ci-dessous servent au
repérage de cet audit, dans l'ordre des objets du paragraphe ; ils ne prétendent
pas ajouter une numérotation normative aux maîtres.

| Repère | Objet audité | Classe initiale | Corps / limite constatée |
|---|---|---|---|
| F01 | Vrai zéro ζ | EXISTING_VALID | `TUpperNonTrivialZetaZero`, `trueOffMirror` |
| F02 | Provenance du membre | EXISTING_VALID | types dépendants `TRHV4TrueTower z`, décodage du même membre |
| F03 | Tour intrinsèque, famille analytique | EXISTING_VALID | `trueTowerOf`; fonctions contraintes par les coordonnées du vrai membre |
| F04 | Phase | EXISTING_VALID | `thm_trueTower_phase` |
| F05 | Vitesse / hauteur propre | EXISTING_VALID | `thm_trueMember_height_positive`, `rTowerHeight` |
| F06 | Incidences et quantum tangent | EXISTING_VALID | `thm_trueTower_angularCoordinate`, `thm_trueTower_tangent_contact`, `thm_trueTower_consecutive_width` |
| F07 | Contacts de l'occurrence grammaticale authentique | MISSING | contacts analytiques à adresse donnée présents ; sélection scientifique de l'état authentique non produite ; `authenticContacts` est un alias déprécié de la paire de contrôle |
| F08 | Span variable, largeur mπ/T | PORTABLE | `RHV3Lean.thm_cellLogDiameter_formula`, fenêtre donnée ; ne sélectionne pas l'état authentique |
| F09 | Inversion contacts/span → T | PORTABLE | `RHV3Lean.thm_inversion_recovers_height` ; cas span 1 déjà RHV4 |
| F10 | Inversion tangentielle → β | EXISTING_VALID | `thm_stateContacts_decode_same_member`, `TTrueHarmonicTowerState.thm_decodedRadialPosition_eq_zeroRadialPosition` |
| F11 | Bloc de cardinal variable | EXISTING_VALID | `thm_contactPrimeBlock_count_eq_rankDifference` |
| F12 | π, rangs aux bords | EXISTING_VALID | `thm_contactPrimeBlock_primeAtRank_iff_between`, `thm_edgeRank_le_iff_lt_primeAtRank` |
| F13 | Λ/ψ/θ | PORTABLE | `VonMangoldtChebyshev` ; `thm_cellThetaWeight_eq_zero_of_countZero` indépendant du singleton ; leurs branches C3/T1 sont exclues |
| F14 | Gaps de l'histoire première | EXISTING_VALID | `GapEvent`, `PrimeGapGrammar`, sans application zéro → successeur premier |
| F15 | Grammaire exhaustive, événements discrets | MISSING | composantes globales M9 présentes ; événement distinct général et raccord grammatical complet absents |
| F16 | C+ terminal, comptage du bond et conservation | MISSING | comptage d'une cellule présent ; aucune correspondance complète avec progression authentique |
| F17 | Miroir ζ authentique | EXISTING_VALID | `trueOffMirror`, `trueTowerOf (zUpperMirrorZero z)` |
| F18 | Déplacement exact, bornes, recouvrement | PORTABLE | exactitude / non-nullité / borne déjà valides ; recouvrement explicite ajouté sans conclusion première |
| F19 | O60 discret | INVALID_FOR_CURRENT_MASTER | l'ancien terminal utilise un axiome inter-membres π/T et une succession de rangs ; nouveau corps absent |
| F20 | NO-OFF et RH sans prémisse | INVALID_FOR_CURRENT_MASTER | `riemannHypothesis_rhv4` dépend de l'ancien axiome ; universalisation analytique seule réutilisable |

`PORTABLE` ne certifie pas un port scientifique réalisé. Les résultats existants
ne sont pas réécrits. Les portages effectivement réalisés sont ceux détaillés
ci-dessous, et les spécialisations élémentaires du recouvrement.

## Corps ajoutés

- `Prime/DiscreteEvents.lean` : événement entre deux premiers distincts,
  taille naturelle égale à la valeur absolue entière du déplacement, minimum
  1, événement initial exactement 2→3, télescopage dans ℤ, reconstruction
  depuis 2, et existence d'un événement de taille ≥1 si la somme est non nulle.
- `Prime/CanonicalEventPaths.lean` : spécialisation à `fnPrimeAtRank`, origine
  2 par le théorème existant, compatibilité des anciens gaps avec ces événements.
- `Prime/ReconstructedEventPaths.lean` : appartenance des extrémités des
  événements à l'histoire reconstruite ; somme et origine dans cette histoire.
- `Off/ExactMirrorDisplacement.lean` : recouvrement strict des cellules miroir
  à même étage en coordonnées logarithmiques. Aucune conséquence de comptage.

Les sommes sont signées dans ℤ : elles restent correctes pour un parcours
orienté inverse. La taille naturelle de chaque événement reste positive.
Aucune définition ne stocke la conclusion OFF ou une relation Tour/premier.

### Portages réalisés

1. `SOURCE_LEMMA=RHV4Lean.thm_gapEvent_left_lt_right`
   - ASSUMPTION_MAP=PROVED : événement de rang inchangé.
   - CONCLUSION_MAP=PROVED : extrémités définitionnellement inchangées,
     inégalité stricte transformée en distinction ; taille égale à l'ancien gap.
   - EXTRA_SCIENTIFIC_PREMISE=0 ; C3_OR_NP1_CONTAMINATION=0.
2. `SOURCE_LEMMA=RHV4Lean.thm_M9_canonicalGrammar_components`
   - ASSUMPTION_MAP=PROVED : source sans argument.
   - CONCLUSION_MAP=PROVED : réécriture par ses composantes `isPrime` et `primeAt`.
   - EXTRA_SCIENTIFIC_PREMISE=0 ; C3_OR_NP1_CONTAMINATION=0.

Le second port n'utilise pas `thm_M9_memberOccurrence_succ_of_passage`.
Son graphe est contrôlé séparément dans `DiscreteEventAudit.lean`.
Ces corps ne sont pas présentés comme le raccord C+/comptage de F16.

## Premier blocage scientifique : F16, en amont de F19

Le code sépare explicitement trois objets :

1. La lecture des deux contacts d'un état, par `contactBlockRightRank`, etc.
2. L'occurrence indexée par membre `nMemberMZOccurrence`, injective.
3. L'occurrence indexée par hauteur `nHeightEventMZOccurrence`, constante à
   hauteur égale.

Aucun corps trouvé ne montre que ces lectures sont la même position terminale
scientifique pointée par C+. Le dernier théorème local de comptage applicable
sans singleton est `thm_contactPrimeBlock_count_eq_rankDifference` : le
cardinal d'une cellule est la différence de ses rangs aux bords.
`thm_contactPrimeBlock_readOnly` exige l'égalité des DEUX contacts, pas seulement
celle des hauteurs. Les contacts miroir peuvent différer.

`MemberHeightEventWeld.lean` exige deux égalités de raccord comme hypothèses
pour obtenir une contradiction. Ce diagnostic ne fournit pas ces égalités.
`AuthenticContactLocalization.lean` ne fournit que des prédicats singleton
conditionnels, explicitement dépréciés pour la route terminale.

Recherche des corps : modules RHV4 et parents RHV3 cités ; historique de ces
modules par `git log --all`, et recherche des symboles de comptage/conservation.
Aucun port valide du raccord demandé n'a été identifié. Cela ne constitue pas
une preuve métamathématique d'indépendance de RH.

## F19 : goal effectivement exécuté

Reproduction (depuis `formalization/rhv4_lean`) :

```bash
cp ../../research/rhv4_discrete_event_20260915/F19-goal.lean.txt /tmp/RHV4F19Goal.lean
lake env lean /tmp/RHV4F19Goal.lean
```

L'échec intentionnel `done` est archivé dans `F19-goal.log`, avec le contexte
local intégral et `⊢ False`. Le fichier diagnostic `.lean.txt` n'entre pas dans
la bibliothèque compilée ; il ne contient aucun remplacement de preuve.
Les parents importés par ce diagnostic excluent l'ancien axiome expérimental.

Dernier parent miroir utilisable :
`thm_mirror_full_internal_step_and_small_separation`, complété par le
recouvrement strict. Il ne contient aucune borne sur un bond premier.

### Proposition manquante, précisément

Il manque une application scientifique PRE-OFF des états authentiques vers
les positions terminales de la même histoire, avec les deux conséquences :

- occurrences grammaticales authentiques distinctes ⇒ positions terminales
  distinctes ⇒ bond compté non nul ;
- sur les mêmes états miroir, égalité de hauteur ⇒ absence de nouvelle position
  enregistrée par CE comptage ⇒ bond compté nul.

La seconde conséquence ne résulte ni de la première, ni de l'intégralité des
événements, ni du télescopage, ni du seul recouvrement. Le premier raccord est
lui-même absent. Il n'existe donc pas encore de constante scientifique
`terminalPrimePosition` / `countedEventBond` avec ces propriétés permettant de
formuler le sous-goal correspondant sans inventer une sélection.

Présence dans les maîtres : le résultat est demandé par F16/F19 et affirmé dans
O60 et dans la dernière phrase du §4 mathématique (« forcé nul par l'absence
de progression comptée »). Mais GP3 dit que le raccord conserve la nullité du
bond compté ; il ne démontre pas que l'égalité des hauteurs impose cette nullité
pour les contacts miroir. La dichotomie bond=0 ou bond≥1 laisse précisément le
second cas ouvert. Un parcours 2→3 de bond 1 satisfait intégralité et télescopage ;
ces deux identités arithmétiques seules ne l'interdisent pas à hauteur égale.
Ce constat n'introduit aucun zéro synthétique et ne prétend pas construire une
Tour scientifique à partir de ces nombres.

Lean ne peut fermer le `False` présenté en appliquant les seuls parents
identifiés : aucun ne relie les faits miroir au bond compté contradictoire.
Ajouter une égalité de raccord, `OFF → bond=0`, ou l'ancien axiome inter-zéros
comme hypothèse serait précisément le contournement interdit.

## Graphe réel du théorème historique

`Certification/DiscreteEventAudit.lean` parcourt les types et les corps opaques
accessibles depuis la déclaration finale. `dependencies.log` conserve les
arêtes RHV4, les axiomes, et les résultats des contrôles.

Route constatée :

```text
riemannHypothesis_rhv4
  → thm_genuineZero_onCriticalLine → thm_noOff
  → thm_offMirror_grammaticalIncompatibility
  → thm_sameHeightPair_cannotSatisfyNext
  → thm_preOff_progression_necessary
  → PENDING_ExperimentalInterMemberPiOverT
```

L'autre branche appelle `thm_authenticPair_mustSatisfyNext`, puis
`thm_memberGrammarRank_succ_of_passage`.
Deux racines interdites nommées sont donc atteintes. Le graphe final n'utilise
ni `thm_primeEventSize_ge_one` ni `thm_primeEventSum_eq_terminal_sub_initial`.
Le nombre d'arguments explicites de `riemannHypothesis_rhv4` est zéro, mais son
nombre de dépendances axiomatiques scientifiques est UN.

## Validation

- `lake-build.log.gz` : compilation de la bibliothèque, preuves arithmétiques
  incluses ; un build vert ne retire pas un axiome autorisé historiquement.
- `scan.json` : scan sans commentaires/chaînes, RHV4 + sources RHV3/RHV2 et
  certification ; aucun trou, un axiome scientifique historique, aucun nouveau.
- `strict-axioms.log` : échec effectif du contrôle Lean qui autorise uniquement
  `propext`, `Classical.choice`, `Quot.sound` pour la déclaration finale.
- `dependencies.log` : seules les trois dépendances standards sont autorisées
  pour les nouveaux théorèmes ; contrôle séparé des dépendances du port M9.
- `comparator.log.gz` : exécution du comparator canonique inchangé. Sa liste
  `permitted_axioms` autorise explicitement l'ancien axiome ; son résultat
  ne certifie donc pas les maîtres actuels, même en cas de PASS.

Aucune route historique n'est supprimée ni utilisée pour prétendre certifier
le résultat actuel. Aucun maître n'est modifié. Aucun push n'est autorisé par
les critères scientifiques atteints pendant cette session.

## État du code validé

Commit des preuves et de l’instrumentation :
`aef89a8a0d37f34d158d0daa6684edd6d556435e`.
La seconde exécution canonique du comparator porte sur cet état final.
Les fichiers de diagnostic et journaux sont archivés dans un commit séparé.

### Codes de sortie mesurés

- `lake build` : 0 (4005 tâches).
- `lake env lean Certification/DiscreteEventAudit.lean` : 0.
- scan canonique : 0 ; 313 fichiers, 0 trous, 1 axiome historique.
- diagnostic F19 : 1 (`unsolved goals`, `False`).
- contrôle strict des axiomes : 1 (axiome expérimental historique).
- comparator canonique final : 0 ; Nanoda et kernel Lean acceptent sous la liste historique.
