# Mission Codex — COMPILATION UNIQUEMENT du module terminal écrit par OpenAI

Date : 2026-08-27

## Règle absolue

Tu NE FAIS PAS de recherche mathématique et tu NE PRODUIS PAS de nouveau Lean scientifique.
Le module a déjà été écrit. Ta mission est exclusivement :

1. compiler ;
2. réparer mécaniquement l'élaboration si nécessaire ;
3. auditer les axiomes ;
4. ajouter l'import racine seulement si le module compile ;
5. relancer le build racine.

Aucun changement de sens mathématique ou scientifique n'est autorisé.

## Fichier unique

```text
formalization/rh_gap_criterion/RhGapCriterion/XiAGTerminalClosureEquivalences.lean
```

HEAD attendu au départ : au moins le commit contenant ce fichier (`ca9e4e120d5ebdc20b950137c0a0b576e2da0f76`) ou un descendant linéaire.

## 1. Préflight

```bash
git status --short
git rev-parse HEAD
git rev-parse origin/main
```

Ne détruis aucun changement utilisateur non commité.

## 2. Compilation étroite

```bash
cd formalization/rh_gap_criterion
lake env lean RhGapCriterion/XiAGTerminalClosureEquivalences.lean
```

Si PASS : ne modifie pas le fichier.

Si FAIL : seules les réparations mécaniques suivantes sont autorisées :

- qualification de namespace ;
- import déjà existant requis par l'élaborateur ;
- annotation de type/cast ;
- parenthèses ;
- orientation d'un `rw` ;
- remplacement d'une tactique par une tactique logiquement équivalente ;
- `simpa`, `exact`, `convert`, `norm_num`, `linarith`, `omega`, `ring`, `field_simp` ;
- adaptation à un nom exact de théorème déjà présent ;
- modification du CORPS d'une preuve sans modification de son énoncé.

INTERDIT :

- changer une définition publique ;
- changer le statement d'un théorème ;
- ajouter une hypothèse ;
- retirer une conclusion ;
- remplacer `↔` par `→` ;
- introduire un `axiom`, `sorry`, `admit`, `by_contra` fondé sur RH ou une hypothèse cachée ;
- supposer `RiemannHypothesis` dans le sens certificat -> RH ;
- supposer le compteur nul ;
- supposer le contour nul ;
- supposer l'absence de zéro OFF ;
- introduire une donnée numérique ;
- modifier un autre module mathématique pour faire passer artificiellement cette compilation ;
- créer un nouveau lemme scientifique absent du fichier fourni.

Si une réparation nécessite de changer le sens mathématique, ARRÊTE et retourne :

```text
SEMANTIC_REPAIR_REQUIRED = true
```

avec l'erreur Lean exacte.

## 3. Théorèmes à vérifier

Après compilation, exécute des `#check` temporaires ou utilise le fichier tel quel pour confirmer :

```text
RhGap.allConcreteRightHalfCountsZero_iff_riemannHypothesis
RhGap.eventuallyConcreteRightHalfCountSubunit_iff_riemannHypothesis
RhGap.strictRightDecayCertificate_iff_riemannHypothesis
RhGap.rawRightHalfContourDecayCertificate_iff_strictRightDecayCertificate
RhGap.rawRightHalfContourDecayCertificate_iff_riemannHypothesis
```

Le sens scientifique doit rester exactement :

```text
all right-half counts zero                    <-> RH
eventual raw count < 1                       <-> RH
nonnegative decaying raw-count certificate   <-> RH
nonnegative decaying exact contour certificate <-> RH
```

## 4. Audit axiomes

Exiger :

```text
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
AXIOMS ⊆ {propext, Classical.choice, Quot.sound}
```

Les `#print axioms` déjà présents dans le fichier doivent être lus et reportés.

## 5. Import racine

UNIQUEMENT après `NARROW_COMPILE=PASS`, ajouter dans :

```text
formalization/rh_gap_criterion/RhGapCriterion.lean
```

la ligne :

```lean
import RhGapCriterion.XiAGTerminalClosureEquivalences
```

Ne change rien d'autre dans le root.

Puis :

```bash
lake build RhGapCriterion
```

Si un échec du build est extérieur à ce nouvel import, ne modifie pas le fichier extérieur ; rapporte l'échec.

## 6. Commit/push

Si et seulement si compilation étroite + build root passent :

- commit uniquement les réparations mécaniques réellement nécessaires et l'import root ;
- push directement sur `main` ;
- pas de branche.

## 7. Rapport obligatoire

```text
HEAD_INITIAL = ...
HEAD_FINAL = ...
FILES_CHANGED = ...

NARROW_COMPILE = PASS/FAIL
ROOT_IMPORT_ADDED = true/false
ROOT_BUILD = PASS/FAIL
ROOT_BUILD_JOBS = ...

STATEMENTS_CHANGED = none / list
DEFINITIONS_CHANGED = none / list
HYPOTHESES_ADDED = none / list
SEMANTIC_CHANGE = false/true

SORRY_COUNT = ...
ADMIT_COUNT = ...
NEW_AXIOMS = ...
AXIOMS = ...

ALL_COUNTS_ZERO_IFF_RH = CHECKED/FAIL
EVENTUAL_SUBUNIT_IFF_RH = CHECKED/FAIL
RAW_DECAY_CERTIFICATE_IFF_RH = CHECKED/FAIL
CONTOUR_DECAY_IFF_RAW_DECAY = CHECKED/FAIL
CONTOUR_DECAY_IFF_RH = CHECKED/FAIL

RIEMANN_HYPOTHESIS_PROVED_UNCONDITIONALLY = false
```

La dernière ligne doit rester `false` : le module CLASSIFIE exactement la force du dernier certificat ; il ne fabrique pas son habitant.
