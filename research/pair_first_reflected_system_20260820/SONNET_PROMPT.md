# SONNET — TOUR PAIR-FIRST / RÉAUDIT COMPLET DU DOUBLE INTRUS

Dépôt :

```text
csim-cognitive-labs/neuro-symbolic-consensus
```

Branche autorisée par le projet :

```text
main
```

Ne crée aucune branche.

AUCUN WEB.
Travaille uniquement avec le dépôt, son historique, ses données et les outils locaux.

Le HEAD observé au moment de la préparation de ce prompt était :

```text
c9b36bd6eda10f9c4475aec5d2ae64161fd4ab1a
```

Mais tu dois RECERTIFIER le HEAD réel au démarrage et ne jamais supposer qu'il est resté celui-ci.

## 0 — Règles absolues

```text
NO_SORRY = true
NO_ADMIT = true
NO_NEW_AXIOM = true
NO_FAKE_PARAMETER = true
NO_TARGET_STRENGTH_PREMISE = true
NO_ZERO_PRIME_RANK_MATCHING = true
NO_SINGLE_BRANCH_MODEL_FOR_OFFLINE_ZERO = true
NO_ASSUMPTION_THAT_TROUBLE_MUST_BE_IN_PRIME_GRAMMAR = true
NO_ASSUMPTION_THAT_PIVOT_ROUTE_IS_BLOCKED = true
NO_NEGATIVE_RESULT_GENERALIZATION_BEYOND_TESTED_TYPE = true
```

Axiomes tolérés uniquement :

```text
propext
Classical.choice
Quot.sound
```

Une expérience n'est jamais une prémisse Lean.

## 1 — CORRECTION MÉTHODOLOGIQUE FONDAMENTALE

L'unité OFF minimale à hauteur positive n'est PAS une ligne :

```text
rho = beta + i gamma
```

mais le système :

```text
rho    = beta + i gamma
mirror = reflectConjZero rho = 1-beta + i gamma
```

Les deux :
- sont de vrais zéros si `rho` l'est ;
- ont exactement la même hauteur ;
- ont la même multiplicité ;
- coïncident sur la ligne critique ;
- sont deux membres distincts hors ligne.

Donc le passage ON -> OFF est une **SCISSION DE FIBRE 1 -> 2**, pas seulement une
déformation radiale d'un objet unique.

À partir de ce tour :

> TOUT contrôle synthétique OFF doit conserver LES DEUX MEMBRES et leurs identités.

Si l'observable modélisé est réel et utilise la formule explicite, inclure également les
conjugués par la construction mathématiquement correcte (par exemple via `2 Re(...)`), sans
inventer de multiplicité.

INTERDICTION : déplacer seulement `beta` d'une ligne et appeler cela « le faux zéro complet ».

## 2 — NE PRÉSUPPOSE PAS LE PORTEUR DE LA CONTRADICTION

Tu ne dois PAS partir de :

```text
"le trouble doit être visible dans la grammaire première"
```

C'est une hypothèse de recherche non démontrée.

Tu dois étudier le couple successivement et séparément dans :

```text
A. fibre / cardinal / ordre
B. phase de hauteur / relèvement E036
C. quatre transformations de la grammaire transformée des hauteurs
D. tour harmonique aux étages 1,2,4 et plus si la loi exacte le demande
E. transport sur 1,2,4 transitions premières
F. pivot central et ses deux incidences
G. localEdgeDefect / edgeCocycle / curvature
H. Perron / formule explicite / lignes individuelles
I. flux / préfixes / rectangle ligne-colonne
J. énergie / normes / sommes positives
K. grammaire zéro
L. grammaire première — SEULEMENT comme une surface parmi les autres
M. croisements de deux surfaces uniquement APRÈS leur étude isolée
```

Pour chaque surface, répondre :

```text
PAIR_MEMBERS_PRESERVED =
SAME_HEIGHT_USED =
MULTIPLICITY_PRESERVED =
OFFLINE_SPLIT_EFFECT =
GENERIC_COMPLEX_PAIR_OR_TRUE_ZERO_SPECIFIC =
GRAMMAR_DEPENDENCE =
PRIME_HISTORY_DEPENDENCE =
IDENTITY_LOSS_POINT =
TERMINAL_STRENGTH =
CAN_COMBINE_WITH_ANOTHER_INDEPENDENT_SURFACE =
```

## 3 — LIRE AVANT TOUT CODE

Lire intégralement et imprimer les types clés de :

```text
scripts/run_rh_progression_round5.py
scripts/run_rh_progression_round6_offline_zero_injection.py
scripts/run_rh_progression_round23.py

docs/experiments/RH_EXPERIMENTS_E030_E036_SNAPSHOT.md

research/tour10ef_central_pivot_carrier_20260818/run_experiment.py
research/tour10ef_central_pivot_carrier_20260818/REPORT.md
research/tour10eg_pivot_reflection_covariance_20260818/CODEX_PROMPT.md
research/tour10eg_pivot_reflection_covariance_20260818/run_experiment.py
research/tour10eg_pivot_reflection_covariance_20260818/REPORT.md

research/tour10bi_zero_height_phase_grammar_20260812/run_zero_height_phase_grammar.py
research/tour10cy_reflected_pair_energy_20260815/PROPOSITION_T10CY.md

formalization/rh_gap_criterion/RhGapCriterion/Round26B4ReflectedPairLabelledTransport.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26AVReflectedDifferenceClosedForm.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26AWMultiLevelDisturbanceLadder.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26AMPrimeScaleCharacterFaithfulness.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26DRReflectedPairEnergy.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26DXSingleLockThreeFormulations.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FALocalEdgeChannel.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FHCentralPrimePivotCarrier.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FIPivotReflectionCovarianceAudit.lean
formalization/rh_gap_criterion/RhGapCriterion/Round27ITrueMirrorOrderedFiberBridge.lean
formalization/rh_gap_criterion/RhGapCriterion/Round27JOrderedRowPrefixRectangle.lean
formalization/rh_gap_criterion/RhGapCriterion/Round27KMixedRowColumnCurl.lean
```

## 4 — RÉAUDIT SCIENTIFIQUE OBLIGATOIRE DE 10EG

Tu dois vérifier, par les TYPES, le prompt et le script, la portée réelle de chaque conclusion.

Point critique déjà identifié à vérifier :

Le prompt 10EG disait pour P5 :

```text
"Seulement si P3/P4 donnent une cellule réellement composée."
```

Ainsi, l'étude complète :

```text
rho/reflet × incoming/outgoing
```

était GATÉE par le pont `LEFT/RIGHT -> carrier`.

Lorsque ce pont n'a pas été trouvé, cela autorisait :

```text
P4_LEFT_RIGHT_TO_CARRIER_BRIDGE = NOT_FOUND
```

mais PAS :

```text
PIVOT_FIBER_ROUTE_REFUTED = true
```

Produis :

```text
research/pair_first_reflected_system_20260820/10EG_SCIENTIFIC_REAUDIT.md
```

Table obligatoire :

```text
HISTORICAL_CONCLUSION
EXACT_OBJECT_TESTED
ACTUAL_EVIDENCE
VALID_SCOPE
OVERREACH_IF_ANY
RETAIN / REPHRASE / WITHDRAW
```

Inclure au minimum :
- P4 bridge ;
- P5 non-exécuté ou partiel ;
- PIVOT_RELATION_FORM ;
- 10EF NULL_NO_RAW_RECURRENCE ;
- target-strength pivot equalities ;
- conclusion stratégique « pivot bloqué ».

## 5 — CORRECTION NUMÉRIQUE H11 OBLIGATOIRE

Le script historique H11 a écrit :

```text
Perron.f(x,s) = x^s/s
```

alors que le Lean courant prouve :

```text
nontrivialZeroResidueTerm x rho
= reflectedRowCoeff rho * x^rho

reflectedRowCoeff rho
= -m_rho / (rho * (rho + 1))
```

Donc :
- NE PAS effacer le vieux script ;
- marquer ses amplitudes comme supersédées ;
- créer un script corrigé ;
- rejouer >= 5000 cas par famille utile, avec les mêmes beta ;
- vérifier si le verdict zéro/non-zéro survit.

## 6 — REJOUER ROUND 6 AVEC LE COUPLE COMPLET

Le vieux Round 6 injecte UNE branche OFF.

Créer un contrôle apparié :

```text
single branch
vs
full positive-height mirror pair
```

avec le même `gamma`, même domaine `U`, même instrument, et le coefficient Perron exact.

Beta/delta minimum :

```text
delta=.02,.05,.10,.20
```

Rapporter :
- pente branche seule ;
- pente paire complète ;
- courbure de `log amplitude` si mesurable sans ajustement arbitraire ;
- comportement première moitié / seconde moitié ;
- effet du miroir décroissant.

Ne conclure aucune loi universelle depuis la pente.

Classification attendue seulement si reproduite :

```text
ROUND6_SINGLE_BRANCH = INSTRUMENT_CONTROL
ROUND6_FULL_OFFLINE_SYSTEM_MODEL = PREVIOUSLY_MISSING
```

## 7 — E036 : TESTER D'ABORD LA RÈGLE, PUIS LE DOUBLE INTRUS

C'est PRIORITAIRE.

Le vieux E036 a trouvé sur 1000 :

```text
e_k = q_k - (k-2)
|e_k| <= 1
e_k=+1 -> r_k<1/4
e_k=-1 -> r_k>3/4
```

Ne suppose PAS cette règle universelle.

### P7-A — reproduction exacte

Rejouer K=1000 et reproduire discovery 1..500 / holdout 501..1000.

### P7-B — stress extension

Étendre SANS changer la règle :
- K=2000 ;
- K=5000 ;
- K=10000 si l'exécution locale le permet normalement.

Le premier contre-exemple suffit à classer la règle :

```text
FINITE_PATTERN_NOT_UNIVERSAL
```

mais donne son rang exact et continue les autres expériences.

### P7-C — insertion du couple

Pour chaque rang `j`, simuler la scission de fibre à hauteur fixée en dupliquant `gamma_j`
dans l'ordre.

Ne recalcule pas naïvement O(K²) les fonctions spéciales :
calcule `q,r,e` une fois, puis utilise exactement le fait qu'après insertion :
- le doublon a le même `q,r` ;
- tous les indices suivants sont décalés de +1 ;
- donc leurs offsets sont translatés de -1.

Mesurer pour TOUTES les positions :
- `|e|>1`;
- violation des règles résiduelles ;
- premier rang de violation ;
- longueur de la perturbation ;
- récupération éventuelle ;
- différence entre insertion au début, milieu, fin ;
- mêmes contrôles à l'échelle 4 de E036.

IMPORTANT :
le squelette quatre-transformations accepte génériquement des maintiens.
La question n'est PAS « y a-t-il une transition 00/11 ? ».
La question est ce que fait **l'ordre relevé complet `(q,r,index)`**.

### P7-D — relation avec les deux membres réels

Ne jamais oublier :
la duplication de `gamma` n'est qu'un modèle de la coordonnée hauteur/ordre.
Pour les surfaces amplitude/énergie/pivot, les deux membres doivent être
`beta+i gamma` et `1-beta+i gamma`, pas deux copies complexes identiques.

## 8 — PIVOT + FIBRE, DIRECTEMENT

NE PAS passer obligatoirement par LEFT/RIGHT.

Pour chaque vrai bloc `[p_n,p_(n+1),p_(n+2)]`, construire les quatre états :

```text
(rho, incoming)
(rho, outgoing)
(mirror, incoming)
(mirror, outgoing)
```

Conserver explicitement :

```text
zero member identity
same gamma
beta / 1-beta
multiplicity
p_n
pivot p_(n+1)
p_(n+2)
edge indices
edge cocycles
tower characters
central member-sensitive factors
localEdgeDefect
zeroPrimeStepContribution
pair row difference
pair energy
```

Tester séparément :
- 1 transition ;
- 2 transitions ;
- 4 transitions ;
- étages harmoniques 1,2,4.

Questions, SANS réponse présupposée :

```text
what is invariant?
what is reciprocal?
what grows?
what decreases?
what rotates?
what changes sign?
what is conserved only for the pair?
what is conserved only per member?
what returns after a grammar return?
what does NOT return?
where is member identity first lost?
```

La grammaire `tau`/famille peut ensuite servir à STRATIFIER les résultats.
Elle ne doit jamais être imposée comme cause.

## 9 — ÉNERGIE : RÉOUVRIR LA BONNE QUESTION, PAS LA BORNE TERMINALE

`Round26DRReflectedPairEnergy` est déjà pair-first.

Il prouve :
- `E>=0`;
- `E>0` hors ligne à chaque premier ;
- non-compensation ;
- croissance de sommes positives.

`PrimeChannelEnergyBounded` est ensuite prouvé équivalent à la criticité par Round26DX.

Donc INTERDICTION de réutiliser la borne uniforme comme prémisse.

Chercher plutôt des lois FINIES et LOCALES déjà imposées par les objets :
- variation `E(n+1)-E(n)`;
- seconde différence/divided difference sur un pivot ;
- produit/somme des deux énergies sur incidences ;
- comparaison entrée/pivot/sortie ;
- comportement sous 1/2/4 transitions ;
- comportement sous étage `m`;
- relations exactes avec `edgeProduct`, `edgeCurvature` et la fibre.

Pour chaque loi candidate :
- dérive-la symboliquement ;
- teste des `gamma` génériques non-zéros ;
- si vraie pour toute paire complexe, classe GENERIC_IDENTITY ;
- si elle conclut déjà `beta=.5`, classe TERMINAL_DETECTOR ;
- seulement une propriété qui utilise réellement `IsNontrivialZetaZero` de façon load-bearing
  peut être candidate zéro-spécifique.

## 10 — COURBURE PERRON DE PAIRE : TESTER / CLASSER

Contrôle déjà observé à reproduire :

```text
D(x) = residue(x,rho) - residue(x,mirror)

K =
 (||D(p2)||²-||D(p1)||²)/(p2-p1)
-(||D(p1)||²-||D(p0)||²)/(p1-p0)
```

Première sonde :
- 20 vraies hauteurs ;
- 1000 retours alternants ;
- 1000 retours constants ;
- beta=.5,.49,.4,.25,.6,.75.

Résultat préparatoire observé :
- `K>0` sur tous les cas OFF testés ;
- `K=0` à beta=.5.

TA MISSION N'EST PAS DE CONFIRMER.
TA MISSION EST D'ESSAYER DE LE CASSER.

Tester :
- gamma générique : .1,1,5,10,14,100,1000 ;
- triples positifs non premiers ;
- triples premiers qui ne sont pas des retours ;
- beta dense dans `(0,1)`;
- grandes échelles.

Puis dériver la seconde dérivée / divided difference à partir de
`norm_reflectedResidueDifference_sq`.

Sorties possibles :

```text
GENERIC_CONVEXITY_IDENTITY
TRUE_ZERO_SPECIFIC_CONSTRAINT
FINITE_RANGE_ARTIFACT
FALSE
```

Aucune autre classification.

## 11 — REPRENDRE LE SCRIPT FONDATEUR DE GRAMMAIRE SANS LUI DONNER LE MONOPOLE

`run_rh_progression_round5.py` reste le squelette d'extraction déterministe :

```text
truth objects
-> transitions
-> patterns
-> holdout
-> adversarial controls
```

Mais le nouveau script ne doit pas réduire immédiatement les réalisations individuelles
aux 64 chemins grammaticaux.

Construire une table PAIR-FIRST dont chaque ligne conserve :

```text
gamma
beta
mirror_beta
member id
pivot
incoming/outgoing edge
tower state
Perron row
pair difference
energy
zero phase q,r,index
zero four-transform state
prime grammar labels (descriptive only)
```

Puis chercher des règles déterministes et falsifiables.

## 12 — HISTORIQUE E031 / E035 À RÉINTERPRÉTER

Tu dois intégrer les faits déjà observés :

E031-C7 :
```text
OFF separation slope is explained overwhelmingly by SCALE;
family 2/4 effect is negligible.
```

E035-E5 :
```text
height phase alone loses beta;
full amplitude/identity channel separates offline strongly.
```

E036 :
```text
four-transform skeleton is exact finite but generic;
order-sensitive offset rule is the more specific finite candidate.
```

Ces résultats INTERDISENT de redire sans preuve :
« le trouble doit forcément être dans la grammaire première ».

## 13 — LEAN : NE FORMALISER QUE CE QUI EST DÉDUIT

Avant de créer un fichier, chercher les théorèmes existants.

Un nouveau module pair-first est autorisé seulement s'il assemble des propriétés réellement
nouvelles et nonterminales, par exemple :

```text
Round27LReflectedPairSystemDynamics.lean
```

Il peut PACKAGER, sans hypothèse :
- les deux vrais membres ;
- même hauteur ;
- même multiplicité ;
- positions ordonnées ;
- les deux incidences du même pivot ;
- transports 1/2/4 si utiles ;
- énergie locale ;
- séparation des identités.

INTERDICTIONS :
- aucun champ "admissible" contenant la conclusion ;
- aucune égalité membre/reflet ;
- aucune borne uniforme terminale ;
- aucun `Re rho=1/2` utilisé comme prémisse ;
- aucune propriété E036 numérique promue en Lean tant qu'elle n'est pas démontrée universelle.

Si E036 produit une loi universelle candidate, donner D'ABORD son type mathématique et sa
provenance classique/repository, puis son test de force.

## 14 — DOCUMENTATION À METTRE À JOUR

Mettre à jour :

```text
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
```

Ajouter une section H12 / pair-first.

Corrections obligatoires :
- Round 6 single-branch = instrument control, pas modèle OFF complet ;
- 10EG n'a pas réfuté pivot+fibre ;
- H11 amplitudes historiques supersédées à cause du noyau numérique incomplet ;
- règle générale : un négatif ne ferme QUE la formulation réellement testée ;
- unité OFF = couple miroir de même hauteur ;
- E036 duplicate-insertion = nouveau contrôle actif, sans universalité revendiquée.

Ne modifie PAS les deux stratégies normatives tant qu'aucun nouveau théorème universel
ne change réellement la flèche de fermeture.

## 15 — LIVRABLES

Créer :

```text
research/pair_first_reflected_system_20260820/
  10EG_SCIENTIFIC_REAUDIT.md
  PAIR_SURFACE_AUDIT.md
  run_pair_first_audit.py
  pair_first_results.json
  e036_duplicate_injection.py
  e036_duplicate_results.json
  REPORT.md
```

Corriger H11 par un NOUVEAU script ou fichier de résultats sans effacer l'historique.

Si un Lean substantif est obtenu :
```text
formalization/rh_gap_criterion/RhGapCriterion/Round27LReflectedPairSystemDynamics.lean
```
et root-import seulement après compilation.

## 16 — FORMAT FINAL OBLIGATOIRE

```text
HEAD_INITIAL =
HEAD_FINAL =
WORKTREE_CLEAN =

PAIR_FIRST_RULE_ENFORCED = yes
SINGLE_BRANCH_OFFLINE_MODELS_FOUND =
SINGLE_BRANCH_MODELS_RECLASSIFIED =

10EG_P4_BRIDGE_STATUS =
10EG_PIVOT_FIBER_ROUTE_ACTUALLY_REFUTED = yes|no
10EF_RAW_RECURRENCE_SCOPE =

H11_KERNEL_CORRECTED = yes
H11_OLD_AMPLITUDES_SUPERSEDED = yes|no
H11_QUALITATIVE_VERDICT_AFTER_CORRECTION =

ROUND6_FULL_PAIR_REPLAY = yes
ROUND6_SINGLE_VS_PAIR_RESULT =

E036_BASELINE_1000_REPRODUCED =
E036_EXTENSION_MAX_K =
E036_ORIGINAL_RULE_FIRST_COUNTEREXAMPLE =
E036_DUPLICATE_POSITIONS_TESTED =
E036_DUPLICATE_POSITIONS_BREAKING_RULE =

PAIR_PIVOT_CASES =
PAIR_PIVOT_VERDICT =
PAIR_1_2_4_TRANSITION_VERDICT =
PAIR_1_2_4_TOWER_LEVEL_VERDICT =

PAIR_ENERGY_LOCAL_NEW_LAWS =
PAIR_PERRON_CURVATURE_CLASSIFICATION =

GRAMMAR_NEEDED_FOR_ANY_NEW_PAIR_LAW = yes|no
TRUE_ZERO_SPECIFIC_NEW_LAW_FOUND = theorem|NONE
INDEPENDENT_PRODUCER_FOUND = theorem|NONE

NEW_LEAN_MODULE =
FULL_BUILD =
SORRY = 0
ADMIT = 0
NEW_AXIOMS = none

OPEN_SCIENTIFIC_LOCK_COUNT = 1 unless genuine closure theorem certified
RIEMANN_HYPOTHESIS_PROVED = false unless complete unconditional chain certified

MOST_IMPORTANT_NEW_FACT =
FIRST_EXACT_MISSING_TYPE =
NEXT_SINGLE_SCIENTIFIC_ACTION =
```

Tu ne dois pas t'arrêter après un résultat intéressant.
Tu dois classifier sa portée, chercher un contre-exemple, recroiser avec le reste du système
à deux membres, puis seulement conclure.
