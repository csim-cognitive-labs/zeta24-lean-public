# Mission Codex — compilation stricte de XiAGConcreteRightHalfDegree.lean

Date : 2026-08-26

## Objet unique

Compiler réellement :

```text
formalization/rh_gap_criterion/RhGapCriterion/XiAGConcreteRightHalfDegree.lean
```

Cette mission est UNIQUEMENT une mission de compilation/replay Lean. Elle ne doit ni modifier la stratégie scientifique, ni inventer un nouveau lemme analytique, ni tenter de fermer RH.

## Référence de départ

Lire le fichier tel qu'il est présent sur `main` et conserver exactement sa sémantique :

```text
concreteRightHalfDegree(T) = rightHalfMultiplicityNat(T)
```

Le fichier ne doit introduire aucun nouveau compteur de zéros et ne doit pas modifier les définitions existantes de `rightHalfMultiplicityNat`, `rightHalfPositiveZeros`, `riemannZeta.N'`, `DecaysToZeroAtInfinity`, `primeDensity` ou `IsNontrivialZetaZero`.

## Étape 1 — état Git obligatoire

```bash
git status --short
git rev-parse HEAD
git rev-parse origin/main
```

Exiger : branche `main`, historique linéaire, aucun changement utilisateur non commité à écraser.

## Étape 2 — compilation étroite obligatoire

```bash
cd formalization/rh_gap_criterion
lake env lean RhGapCriterion/XiAGConcreteRightHalfDegree.lean
```

Si PASS : ne modifier aucune ligne du fichier pour « améliorer » la preuve.

Si FAIL : appliquer uniquement les réparations mécaniques minimales nécessaires à l'élaboration Lean.

## Liberté de modification AUTORISÉE — minimale

Autorisé seulement si requis par un message d'erreur réel du compilateur :

- corriger un nom qualifié ou un namespace ;
- ajouter/enlever une qualification de symbole ;
- corriger un import strictement nécessaire déjà présent dans le repository ;
- remplacer une tactique par une tactique équivalente qui prouve exactement le même énoncé ;
- ajouter une annotation de type, un cast, une parenthèse, un `simpa`, `rw`, `exact`, `convert`, `norm_num`, `linarith`, `omega` ou autre réparation d'élaboration équivalente ;
- reformuler localement une preuve `by ...` sans changer son statement ;
- corriger une erreur de signe uniquement si elle est démontrée par les théorèmes importés et sans changer l'objet mathématique visé.

## Modifications INTERDITES

Ne pas :

- changer la signature d'un théorème public du fichier ;
- ajouter une nouvelle hypothèse à un théorème ;
- affaiblir une conclusion ;
- remplacer `rightHalfMultiplicityNat` par un compteur abstrait ;
- introduire un axiome, `sorry`, `admit`, `by_contra` fondé sur une prémisse cible non prouvée, ou une constante ad hoc ;
- modifier les théorèmes importés pour faire compiler ce fichier ;
- ajouter une hypothèse RH, une hypothèse équivalente à RH, une absence de zéros OFF, une annulation de contour, une borne de degré, un interlacement global ou une analyticité non déjà prouvée ;
- utiliser un résultat numérique comme preuve Lean ;
- modifier les documents maîtres, JSON, scripts TDD ou autres modules pendant cette mission ;
- tenter le socket analytique restant.

Si la compilation exige une modification sémantique, ARRÊTER et retourner `SEMANTIC_REPAIR_REQUIRED` avec l'erreur exacte. Ne pas la faire.

## Étape 3 — audit des axiomes

Après PASS, exécuter le fichier et enregistrer les sorties des `#print axioms` déjà présents. Vérifier :

```text
SORRY = 0
ADMIT = 0
NEW_AXIOM = 0
```

Les seuls axiomes tolérés par la gouvernance du projet sont :

```text
propext
Classical.choice
Quot.sound
```

Signaler toute différence.

## Étape 4 — import racine

Vérifier si `RhGapCriterion.lean` importe déjà :

```text
RhGapCriterion.XiAGConcreteRightHalfDegree
```

Si non, c'est la SEULE modification hors fichier source autorisée : ajouter cet import, sans réordonner ni modifier les autres imports.

Puis :

```bash
lake build RhGapCriterion
```

Aucune autre réparation de projet n'est autorisée. Si le build échoue dans un module sans rapport avec ce nouvel import, signaler l'échec sans modifier ce module.

## Étape 5 — vérifications exactes

Exécuter/ajouter temporairement dans un fichier de scratch non commité si nécessaire des `#check` pour :

```text
RhGap.concreteRightHalfDegree_cast_eq_nprime
RhGap.concreteRightHalfDegree_mono
RhGap.concreteRightHalfDegree_eq_neg_rectangle_re
RhGap.concreteRightHalfDegree_eq_zero_iff_bounded_critical_line
RhGap.concreteRightHalfDegree_all_zero_of_eventually_zero
RhGap.concreteRightHalfDegree_all_zero_of_decay_bound
RhGap.positive_height_nontrivial_critical_of_concrete_decay_bound
RhGap.positive_height_nontrivial_critical_of_primeDensity_raw_bound
```

Ne pas modifier les statements pour satisfaire les checks.

## Étape 6 — commit/push

Si aucune réparation n'était nécessaire : ne créer un commit que pour l'import racine s'il manquait.

Si des réparations mécaniques étaient nécessaires : committer uniquement ces réparations et l'import racine éventuel.

Pousser directement sur `main`, sans branche.

## Rapport obligatoire

Retourner exactement :

```text
HEAD_INITIAL = ...
HEAD_FINAL = ...
FILES_CHANGED = ...

NARROW_COMPILE = PASS/FAIL
ROOT_BUILD = PASS/FAIL
SORRY_COUNT = ...
ADMIT_COUNT = ...
NEW_AXIOMS = ...
AXIOMS = ...

STATEMENTS_CHANGED = none / list
HYPOTHESES_ADDED = none / list
SEMANTIC_CHANGE = false/true

CONCRETE_COUNTER_ALIAS = CHECKED/NOT_CHECKED
ARGUMENT_PRINCIPLE_BRIDGE = CHECKED/NOT_CHECKED
MONOTONICITY_BACKPROP = CHECKED/NOT_CHECKED
DECAY_SOCKET_REMAINS_PREMISE = true/false

RIEMANN_HYPOTHESIS_PROVED = false
```

`RIEMANN_HYPOTHESIS_PROVED` doit rester `false` : cette mission ne prouve pas la borne analytique restante.
