# CODEX — C10 LOCAL EDGE CARRIER + AV REPLAY + TERMINAL ATTEMPT

## Mission

Continuer exclusivement la stratégie sémantique active S0–S15 après C9. Ne pas rouvrir les routes historiques de réserve.

Le verdict de départ est :

```text
C9 = ROOT_CERTIFIED / DERIVED_UNCONSUMED
LEAN_TERMINAL_DERIVATION_FOUND = false
NONCLOSURE_CERTIFIED = false
CURRENT_STRATEGY_REFUTED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

Lire obligatoirement avant code :

```text
CLAUDE.md
docs/RH_FORMAL_EXCELLENCE_STANDARD.md
docs/RH_PROTOCOL_FERMETURE_CERTIFICATION.md
docs/RH_AUDIT_C9_VERDICT_ET_SUITE_20260823.md
docs/RH_TABLEAU_CERTIFICATION_SEMANTIQUE_LEAN_20260823.md
research/current_semantic_s15_composition_20260823/REPORT_EXCELLENCE_C9_CODEX_20260823.md
```

## Bootstrap

Selon AGENTS/CLAUDE : fetch, main, fast-forward only, worktree clean, HEAD=origin/main.

## A. Recertification initiale

Exécuter :

```bash
scripts/rh_formal_excellence_audit.sh
```

puis root `lake build` si le script ne le fait pas déjà. Enregistrer HEAD, jobs, axiomes.

Ne pas déclarer le checker Lean de comparator comme `external independent kernel`.

Statuts distincts obligatoires :

```text
COMPARATOR_CONTROLLED_REPLAY
EXTERNAL_INDEPENDENT_KERNEL_REPLAY
```

## B. C10-A — carrier local sur les DEUX arêtes terminales

Le théorème `centeredPerronResidueSignature_ratio_eq_carrier_holonomy` est générique en `M <= N`.

L'instancier explicitement sur :

```text
M = X.start, N = X.start+1
M = X.last,  N = X.finish = X.last+1
```

pour `X.zero` ET `X.mirror`.

Produire des théorèmes same-event nommés qui donnent les quatre holonomies locales exactes. Ne pas se limiter au bloc entier.

Aucune égalité entre première et dernière holonomie n'est permise sans dérivation.

## C. C10-B — raw edge ↔ centered local carrier

À partir des définitions existantes de :

```text
nontrivialZeroResidueTerm
centeredPerronResidueSignature
canonicalCarrier.toBlockHolonomy
```

prouver l'identité exacte qui réécrit UNE arête brute Perron en termes de :

```text
valeur centrée au point de base
facteur exact de centrage aux deux échelles
holonomie locale du carrier
```

Ne pas introduire `sqrt` si la définition exacte utilise `exp(log P / 2)`; conserver la convention du projet.

Faire la même chose pour le miroir.

Puis instancier sur first et last et réécrire `X.firstReturnTotalCurl` entièrement via les deux holonomies locales et les quatre valeurs/centrages nécessaires.

### Audit informationnel obligatoire

Décider par preuve/type exact si cette représentation est :

```text
SAME_INFORMATION_AS_C9
```

ou si un théorème existant ajoute réellement une contrainte indépendante.

Ne pas confondre changement de représentation et information nouvelle.

## D. C10-C — composition multiplicative du bloc

Exposer formellement la décomposition :

```text
H_block = H_first * H_interior * H_last
```

avec la convention d'orientation exacte de `toBlockHolonomy`.

Si `finish=start+2`, traiter le produit intérieur vide correctement. Sinon conserver le produit intérieur.

Règle :

```text
interior grammar weights = 0
DOES NOT imply
interior holonomy = 1
```

Chercher dans le corpus uniquement des théorèmes EXISTANTS qui contraignent `H_interior` depuis le premier retour, AW/BG, reconstruction ou M^Z=M. Si aucun n'existe, classer `DERIVED_UNCONSUMED`, pas `DOES_NOT_CLOSE`.

## E. C10-D — reflected local carrier relation

Dériver depuis les théorèmes Tower/carrier existants la relation exacte entre :

```text
H_zero(n,n+1)
H_mirror(n,n+1)
```

Classifier le résultat exact :

```text
COVARIANCE_ONLY
RECIPROCAL
CONJUGATE_RECIPROCAL
OTHER_EXACT_RELATION
```

Ne jamais renforcer cette relation en :

```text
H_zero = H_mirror
commutation
naturality
normality
unitarity
```

sans théorème indépendant.

## F. C10-E — oriented edge test

Le carrier possède :

```text
signedTransition
toOrientedEdge
edgeCocycle
```

Auditer tous les théorèmes EXISTANTS qui relient `toOrientedEdge` ou `signedTransition` aux données Perron/grammarVoice du même bord.

Instancier sur `X.start` et `X.last`, dont les orientations grammaticales sont opposées.

Question scientifique précise :

> Existe-t-il une relation déjà prouvée sur les deux `toOrientedEdge` terminaux qui fournit une contrainte sur les holonomies locales au-delà de leur définition Perron/Tower ?

Si oui, composer et tester contre C9. Si non, ne pas inventer cette relation.

## G. AV full source replay

Continuer `Audit/AVSourceReplay.lean` SANS importer AV ni ses descendants.

Rejouer par étapes :

1. `conj_cpow_ofReal_pos` analogue frais si nécessaire;
2. cancellation phase reflet;
3. positivité coefficients;
4. norm-square exact;
5. lemme réel de monotonie éventuelle;
6. monotonie du profil reflected;
7. passage aux échelles premières;
8. `ReflectedDifferenceEventuallyStrictOnPrimes`;
9. producteur de `defectTailStrict` fully-aligned si cela peut être fait sans descendant circulaire.

Chaque étage doit avoir `#print axioms`.

Si une étape scientifique réelle ne peut pas être rejouée depuis les sources inférieures, STOP pour cette chaîne et rapporter l'étape exacte. Ne jamais affaiblir le statement.

## H. External kernel

Tester installation/exécution de `nanoda` ou d'un autre kernel externe compatible dans un environnement isolé.

Ne pas modifier les dépendances du projet pour forcer l'installation.

Statut possible :

```text
EXTERNAL_INDEPENDENT_KERNEL_REPLAY = PASS / NOT_AVAILABLE / FAILED
```

Pour l'instant il n'existe aucune preuve terminale à y rejouer; tester au minimum R12/C8 si disponible.

## I. Recomposition C1–C10

Assembler explicitement sur le même `X` :

```text
C1 lift/rectangle
C5 global defect
C6 metric inertia
C7 integrated H11
C8 strict barycentric
C9 Perron four-point
C10 local carrier form
```

R11–R14 ne doivent être marqués `LOAD_BEARING` pour C9/C10 que si un theorem weld les consomme réellement.

Chercher une paire de calculs indépendants du MÊME datum.

Si une incompatibilité apparaît sous `hoff`, tenter immédiatement :

```lean
hoff -> False
```

et appliquer intégralement le protocole de fermeture : `closure_core`, instanciation, dependency DAG, source replay, vacuity, constructor audit, automation audit, ablation, hostile audit. Ne jamais proclamer RH avant tous les gates.

## J. Verdicts autorisés

Sans dérivation terminale :

```text
PROVED_NONTERMINAL
DERIVED_UNCONSUMED
UNDECIDED
REFUTED_EXACT_TYPE
```

`NOT_FOUND`, `TYPE_MISMATCH`, `NO_EXISTING_CONSUMER` ne signifient jamais `NONCLOSURE_CERTIFIED`.

## K. Rapport obligatoire

Créer :

```text
research/current_semantic_s15_composition_20260823/REPORT_C10_LOCAL_CARRIER_20260823.md
```

avec :

```text
START_HEAD
FINAL_HEAD
ROOT_FULL_BUILD
SORRY
ADMIT
NEW_AXIOM
AXIOMS
COMPARATOR_CONTROLLED_REPLAY
EXTERNAL_INDEPENDENT_KERNEL_REPLAY
C10_LOCAL_HOLONOMIES
C10_RAW_CENTERED_EDGE_BRIDGE
C10_BLOCK_DECOMPOSITION
C10_REFLECTED_RELATION
C10_ORIENTED_EDGE_CONSTRAINT
C10_INFORMATION_CLASS
AV_SOURCE_REPLAY_STATUS
C1_C10_JOINT_STATUS
LEAN_TERMINAL_DERIVATION_FOUND
CLOSURE_CERTIFIED=false unless all closure gates pass
NONCLOSURE_CERTIFIED=false unless exact non-implication proof exists
CURRENT_STRATEGY_REFUTED=false unless exact semantic refutation exists
RIEMANN_HYPOTHESIS_PROVED=false unless terminal proof + all gates pass
```

Corrections Lean purement techniques autorisées si types et mathématiques ne changent pas. Toute modification scientifique non prévue par ce prompt doit être rapportée, pas improvisée.
