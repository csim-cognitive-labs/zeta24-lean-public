# Codex — compilation et certification de la correction sémantique Lean 2026-08-22

Travaille directement sur `main` dans :

```text
csim-cognitive-labs/neuro-symbolic-consensus
```

Le `main` de départ doit contenir au minimum les corrections suivantes :

```text
7211a81844a96795a77c75434d69e143f2e355db  formal(rh): weld transformed transport to actual partnered carrier
a88bde2f43d9552bbe1c606c600a01fc58a9867b  formal(rh): repair actual partnered transport imports and same-height weld
ee7f1e40d508bb5290a7683894c60704d40e499a  formal(rh): bridge rebuilt semantics to project zero and carrier
a214030cc64086c14e6ff12c0ca66621d6d0520c  formal(rh): root-import project semantic bridge
```

Ne crée pas de branche de travail. Ne réécris pas la stratégie. Ne cherche pas à « fermer RH » en ajoutant une prémisse.

## Autorité sémantique

Lis d'abord intégralement :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
research/semantic_transport_commutation_20260821/PROVENANCE_AUDIT.md
research/full_semantic_lean_reimplementation_20260819/ANALYSIS.md
research/round27_semantic_alignment_repair_20260820/ANALYSIS.md
```

La stratégie sémantique du 21 août est l'autorité. Lean doit l'implémenter ; Lean ne doit pas redéfinir la sémantique.

## Nouveaux fichiers à certifier

Les corrections suivantes viennent d'être ajoutées et n'ont PAS encore reçu de compilation locale certifiée :

```text
formalization/rh_gap_criterion/RhGapCriterion/SemanticTransportClosure20260821/ActualPartneredTransport.lean
formalization/rh_gap_criterion/RhGapCriterion/SemanticTransportClosure20260821/ProjectSemanticBridge.lean
formalization/rh_gap_criterion/RhGapCriterion/SemanticTransportClosure20260821.lean
```

Leur objectif est précis :

1. remplacer la juxtaposition entre `TransformedReturnCase` abstrait et le vrai partenariat par un transport construit depuis le MÊME `LocalizedMirrorPairPrimeWeldCase W` ;
2. souder `radialTransport W.partnership.block.ratio W.partnership.defect.radial` aux deux entrées réelles de `W.partnership.operator` ;
3. conserver le bloc premier réel, le défaut réel, le vrai zéro, son miroir, le trouble ordonné et le pivot dans le même porteur ;
4. distinguer strictement le pivot géométrique réel d'un retour grammatical réellement prouvé ;
5. distinguer strictement covariance/réciprocité de naturalité ;
6. prouver que les prédicats et objets du rebuild indépendant coïncident avec ceux du projet au lieu de maintenir deux univers parallèles.

## Interdictions absolues

Aucun des moyens suivants n'est autorisé pour faire compiler :

```text
sorry
admit
axiom
opaque fact non prouvé
postulat
hypothèse terminale ajoutée dans une structure
Re ρ = 1/2 comme prémisse
RiemannHypothesis comme prémisse
MirrorBranchCoincidence comme prémisse
orientedFidelitySurface comme prémisse
field33 comme prémisse
normalité / auto-adjonction / unitarité lorsqu'elles sont seulement des readouts terminaux
égalité directe des deux branches comme prémisse
```

Ne remplace jamais le vrai porteur `W : LocalizedMirrorPairPrimeWeldCase T` par un `TransformedReturnCase` synthétique pour simplifier une preuve.

Ne rends jamais `ActualAssemblyReturn W` inconditionnel par définition. Il doit rester la proposition réelle :

```lean
grammarTransformIndicator Transform6.tau51 W.assemblyBlock.pStart = 1 ∧
grammarTransformIndicator Transform6.tau15 (W.assemblyBlock.pStart + 1) = 1
```

Ne rends jamais `ActualPartneredNaturality W` vraie par construction. Elle doit rester :

```lean
NaturalUnderReversal (actualPartneredRadialTransport W)
```

et `actualPartneredNaturality_iff_critical` reste un théorème de mesure de force, jamais le producteur.

## Compilation ciblée obligatoire

Depuis :

```bash
cd formalization/rh_gap_criterion
```

exécute dans cet ordre :

```bash
lake env lean RhGapCriterion/SemanticTransportClosure20260821/TransformedReturnAlgebra.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/MirrorGeometry.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ActualPartneredTransport.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/TrueZeroClosure.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProjectSemanticBridge.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/FiniteGrammar.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/TransformedGrammarLift.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/KnownRigidityCountermodel.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821.lean
lake env lean RhGapCriterion.lean
```

Puis :

```bash
lake build
```

Si un nouveau fichier échoue, corrige uniquement les erreurs d'élaboration, qualification de namespace, coercition, réécriture, import ou API Mathlib. Tu peux réorganiser une preuve. Tu ne peux ni affaiblir son énoncé ni ajouter une hypothèse mathématique.

## Assertions sémantiques à préserver exactement

Après correction éventuelle, les théorèmes suivants doivent garder leur sens :

```text
actualPartneredDefect_eq_zeroRadial
actualPartnered_direct_eq_operator
actualPartnered_reflected_eq_operator
actualPartnered_mirrorReversal
actualPartnered_radialReturn
actualPartnered_everyStageReturns
actualPartnered_reversalInvolutive
actualAssembly_grammarComposition
actualAssemblyReturn_iff_pivotSignWord
actualAssemblyReturn_product_eq_one
actualPartneredNaturality_iff_critical
actualPartneredNaturality_fails_offLine
provedActualPartneredRigidities_holds
provedActualPartneredRigiditiesWithReturn_of_actualReturn
isTrueNontrivialZero_iff_project
mirrorPoint_eq_projectMirror
zeroRadialTransport_eq_actualPartneredTransport
zeroRadialNaturality_iff_actualPartneredNaturality
```

## Audit R1–R12 sur le vrai objet

Après compilation, certifie les rigidités sur le MÊME `W`, et non par juxtaposition de théorèmes portant sur des objets différents.

Vérifie explicitement :

```text
R1  vrai zéro                         : W.zero.property
R2  vrai miroir                       : W.partnership.mirror.property / reflectConjZero
R3  même hauteur                      : W.partnership.same_height
R4  trouble ordonné                   : W.trouble.orderedGap_eq_zero
R5  partenariat zéro-premier          : W.partnership + weld pair/block
R6  même grammaire première           : W.capturePrimeSide_eq_pairPrimeGrammar + projections de P
R7  déformation transportée           : actualPartneredRadialTransport + operator weld
R8  composition réelle                : actualAssembly_grammarComposition
R9  pivot/contexte commun             : assemblyBlock / assemblyPivot / same start
R10 retour grammatical réel           : NE PAS déclarer acquis sans producteur de ActualAssemblyReturn W
R11 réflexion du transport            : actualPartnered_mirrorReversal
R12 naturalité/commutation             : NE PAS déclarer acquise sans producteur indépendant
```

Un résultat générique sur `splitReturnBlock` ne certifie PAS R10 sur `W`.

## Recherche contrôlée des deux relations ouvertes

Une fois le build vert, audite le dépôt existant sans inventer de nouvel objet terminal.

### A. R10 — retour au bloc réel

Cherche s'il existe déjà un théorème qui force, pour le bloc d'assemblage réellement sélectionné par le défaut pair-spécifique :

```text
tau51 à W.assemblyBlock.pStart
puis tau15 à W.assemblyBlock.pStart + 1
```

ou une formulation strictement équivalente dérivée de l'histoire première réelle.

Le théorème conditionnel :

```text
alternatingAssembly_edges_iff_pivotSignWord
```

n'est PAS un producteur de son hypothèse.

Si aucun producteur n'existe, retourne exactement :

```text
R10_ACTUAL_RETURN_PROVED = false
FIRST_R10_MISSING_THEOREM = ActualAssemblyReturn W
```

### B. R12 — naturalité du transport réel

Cherche s'il existe déjà une propriété indépendante de la construction du carrier réel qui prouve :

```text
ActualPartneredNaturality W
```

c'est-à-dire la naturalité du même transport, pas seulement :

```text
reverse T_d = T_-d
returnProduct T_d = 1
T_d² = I
```

Ne déduis jamais naturalité de covariance, retour, involution, réciprocité ou persistance multi-étages : le contre-modèle compilé montre que ces propriétés restent compatibles avec `d ≠ 0`.

Si aucun producteur indépendant n'existe, retourne exactement :

```text
R12_NATURALITY_PROVED = false
FIRST_R12_MISSING_THEOREM = independent producer of ActualPartneredNaturality W
RIEMANN_HYPOTHESIS_PROVED = false
```

## Audit anti-contournement

Sur tous les fichiers nouveaux ou modifiés de ce tour :

```bash
grep -RInE '\bsorry\b|\badmit\b|\baxiom\b' \
  RhGapCriterion/SemanticTransportClosure20260821 \
  RhGapCriterion/SemanticTransportClosure20260821.lean
```

Inspecte également les nouveaux imports : aucun import ne doit servir uniquement à récupérer un théorème terminal équivalent à RH.

## Audit des axiomes

Conserve/ajoute les `#print axioms` et rapporte leur sortie pour au minimum :

```text
actualPartnered_direct_eq_operator
actualPartnered_reflected_eq_operator
actualPartnered_mirrorReversal
actualPartnered_radialReturn
actualAssemblyReturn_product_eq_one
actualPartneredNaturality_iff_critical
provedActualPartneredRigidities_holds
isTrueNontrivialZero_iff_project
zeroRadialTransport_eq_actualPartneredTransport
zeroRadialNaturality_iff_actualPartneredNaturality
radial_naturality_iff_defect_zero
cumulative_rigidities_admit_offline_case
partneredNaturality_iff_riemannHypothesis
```

Aucun nouvel axiome n'est accepté au-delà de la politique fondationnelle déjà admise par le dépôt (`propext`, `Classical.choice`, `Quot.sound` lorsqu'ils apparaissent via Mathlib).

## Commit

Si et seulement si les corrections d'élaboration sont mathématiquement neutres et le build correspondant est vert, commit directement sur `main` avec un message précis. Ne fusionne rien et ne crée pas de branche.

## Rapport final obligatoire

Retourne exactement cette structure, avec les commandes réellement exécutées et leurs résultats :

```text
HEAD_INITIAL =
HEAD_FINAL =
FILES_CHANGED =

ACTUAL_PARTNERED_TRANSPORT_COMPILE =
PROJECT_SEMANTIC_BRIDGE_COMPILE =
SEMANTIC_ENTRYPOINT_COMPILE =
ROOT_ENTRYPOINT_COMPILE =
FULL_BUILD =

SORRY_COUNT =
ADMIT_COUNT =
NEW_AXIOMS =
AXIOM_LISTS =

R1_TRUE_ZERO =
R2_MIRROR =
R3_SAME_HEIGHT =
R4_ORDERED_TROUBLE =
R5_ZERO_PRIME_PARTNERSHIP =
R6_GRAMMAR_IDENTITY =
R7_ACTUAL_TRANSFORMED_TRANSPORT =
R8_ACTUAL_COMPOSITION =
R9_ACTUAL_PIVOT_CONTEXT =
R10_ACTUAL_RETURN_PROVED =
R11_ACTUAL_MIRROR_REVERSAL =
R12_NATURALITY_PROVED =

EXACT_MIRROR_PAIR_ADJACENT_ZERO_GAP_PROVED =
FIRST_R10_MISSING_THEOREM =
FIRST_R12_MISSING_THEOREM =
INDEPENDENT_NATURALITY_PRODUCER_THEOREM =
RIEMANN_HYPOTHESIS_PROVED =
```

Tout `true` doit être accompagné du nom exact du théorème Lean qui le certifie. Tout `false` doit être conservé comme verrou ouvert ; aucun remplacement par une hypothèse n'est autorisé.
