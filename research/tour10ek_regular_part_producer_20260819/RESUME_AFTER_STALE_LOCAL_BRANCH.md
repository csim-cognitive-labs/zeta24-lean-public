# Tour 10EK — reprise après audit de la branche locale 10EH

Ce fichier est une instruction corrective autoritaire pour reprendre le Tour 10EK après le stop propre causé par la branche locale historique `agent/tour-10eh-audit-evidence`.

Il REMPLACE uniquement la règle de stop sur cette branche locale dans la section 0 de `CODEX_PROMPT.md`. Toutes les autres exigences de `CODEX_PROMPT.md`, `AGENTS.md`, `docs/RH_TOUR_EXECUTION_PROTOCOL.md` et du TDD restent intégralement applicables.

```text
ABORTED_ATTEMPT_HEAD = b0966186b26edf2bbc527536f2508e7b90d092c0
STALE_LOCAL_BRANCH = agent/tour-10eh-audit-evidence
STALE_LOCAL_COMMIT = 53aa7ce54ab54c0ab283132b01ff2e2140a368bd
STALE_COMMIT_MESSAGE = Add Tour 10EH single-lock audit evidence
DECISION = DELETE_LOCAL_BRANCH_AFTER_PAYLOAD_SUBSUMPTION_CHECK
MERGE_STALE_COMMIT = false
CHERRY_PICK_STALE_COMMIT = false
```

Le SHA de départ de la NOUVELLE exécution 10EK est fourni extérieurement par l'opérateur et doit être le `origin/main` courant après ce correctif. Ne réutilise pas `b0966186...` comme `HEAD_INITIAL` si `origin/main` a avancé.

---

## A. Synchroniser le VPS sur le SHA exact courant

Dans le dépôt VPS réel :

```bash
git switch main
git fetch --prune origin
git status --short
git branch --show-current
git rev-parse HEAD
git rev-parse origin/main
git ls-remote origin refs/heads/main
```

Si le worktree est propre et local `main` est seulement en retard :

```bash
git pull --ff-only origin main
```

Puis exige :

```text
BRANCH = main
WORKTREE = clean
HEAD = origin/main = ls-remote(origin/main)
HEAD = EXPECTED_RUNTIME_HEAD_INITIAL fourni par l'opérateur
```

Définis seulement alors :

```bash
HEAD_INITIAL="$(git rev-parse HEAD)"
```

---

## B. Prouver que `53aa7ce5...` est subsumé, pas à fusionner

Le commit local unique a modifié exactement les dix chemins suivants :

```text
CLAUDE.md
docs/RH_EXPERIMENTS.md
docs/RH_Hypotheses.md
docs/RH_MASTER_FORMAL_SOLUTION.md
docs/RH_MASTER_TRANSFORMED_ZERO_GRAMMAR_PROOF_LOCK.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_TOWER_GRAMMAR_COMPLETE_CHAIN.md
formalization/rh_gap_criterion/RhGapCriterion.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26FJSingleLockComposition.lean
```

### B1 — vérifier l'identité du commit local

```bash
test "$(git rev-parse agent/tour-10eh-audit-evidence)" = "53aa7ce54ab54c0ab283132b01ff2e2140a368bd"
```

Si ce test échoue : STOP et rapporte le nouveau SHA ; cette décision ne s'applique pas à un autre commit.

### B2 — vérifier que le vrai module FJ est EXACTEMENT déjà dans main

Le blob attendu, vérifié sur GitHub lors de la préparation, est :

```text
FJ_BLOB_EXPECTED = e6da37014df1e12fe42a69b8da13fde374a1d241
```

Exécute :

```bash
OLD_FJ_BLOB="$(git rev-parse 53aa7ce54ab54c0ab283132b01ff2e2140a368bd:formalization/rh_gap_criterion/RhGapCriterion/Round26FJSingleLockComposition.lean)"
MAIN_FJ_BLOB="$(git rev-parse HEAD:formalization/rh_gap_criterion/RhGapCriterion/Round26FJSingleLockComposition.lean)"
printf 'OLD_FJ_BLOB=%s\nMAIN_FJ_BLOB=%s\n' "$OLD_FJ_BLOB" "$MAIN_FJ_BLOB"
test "$OLD_FJ_BLOB" = "e6da37014df1e12fe42a69b8da13fde374a1d241"
test "$MAIN_FJ_BLOB" = "$OLD_FJ_BLOB"
```

Cette identité de blob est la preuve forte que le contenu Lean principal du commit local n'est pas perdu en supprimant la branche.

### B3 — vérifier que le root importe déjà FJ et les successeurs

```bash
grep -F 'import RhGapCriterion.Round26FJSingleLockComposition' formalization/rh_gap_criterion/RhGapCriterion.lean
grep -F 'import RhGapCriterion.Round26FKCanonicalCorrelationReflection' formalization/rh_gap_criterion/RhGapCriterion.lean
grep -F 'import RhGapCriterion.Round26FLGenericPrimeCell' formalization/rh_gap_criterion/RhGapCriterion.lean
grep -F 'import RhGapCriterion.Round26FMXiLocalReflectionAudit' formalization/rh_gap_criterion/RhGapCriterion.lean
```

### B4 — vérifier la subsomption documentaire 10EH

Les documents du commit local ont depuis été prolongés par 10EI/10EJ et les correctifs TDD. Ils ne doivent PAS être restaurés à leur ancienne version.

Vérifie seulement que la trace 10EH est présente dans chacun des documents concernés :

```bash
for f in \
  CLAUDE.md \
  docs/RH_EXPERIMENTS.md \
  docs/RH_Hypotheses.md \
  docs/RH_MASTER_FORMAL_SOLUTION.md \
  docs/RH_MASTER_TRANSFORMED_ZERO_GRAMMAR_PROOF_LOCK.md \
  docs/RH_STRATEGIE_MATHEMATIQUE.md \
  docs/RH_STRATEGIE_SEMANTIQUE.md \
  docs/RH_TOWER_GRAMMAR_COMPLETE_CHAIN.md
do
  echo "=== $f ==="
  grep -nE '10EH|Round26FJ|carrierOrientedResidue_reflect|canonicalCarrier_toBlockHolonomy_reflect|REFLECTED_BLOCK|single-lock' "$f" | head -20
 done
```

Puis vérifie les invariants actuels dans les maîtres :

```text
TDD_FIELD_COUNT = 33
REAL_CARRIER = 32/33
OPEN_LOCK_COUNT = 1
ORIENTED_FIDELITY_DERIVED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

Ne réintroduis jamais une ancienne version documentaire simplement pour rendre les blobs égaux.

### B5 — remote ref

```bash
git ls-remote --heads origin agent/tour-10eh-audit-evidence
```

Acceptable :
- aucune sortie, OU
- la ref distante pointe exactement sur le `origin/main` courant.

Si elle pointe sur un autre commit unique : STOP et audite ce commit avant suppression distante.

---

## C. Décision exécutoire

SI B1, B2, B3, B4 et B5 sont satisfaits :

```bash
git branch -D agent/tour-10eh-audit-evidence
```

S'il existe encore une ref distante de ce nom ET qu'elle pointe exactement sur `origin/main` :

```bash
git push origin --delete agent/tour-10eh-audit-evidence
git fetch --prune origin
```

NE FAIS PAS :

```text
git merge 53aa7ce5...
git cherry-pick 53aa7ce5...
git rebase de cette branche
restauration des anciens documents depuis 53aa7ce5...
```

Le commit est historiquement unique par SHA mais son payload utile est déjà intégré/supersédé sur `main`.

Pour toute autre vieille branche locale, applique désormais la règle de subsomption de `AGENTS.md` : ne stoppe que si un payload substantif est réellement absent de `main`.

État exigé après nettoyage :

```bash
git branch -a
git status --short
git rev-parse HEAD
git rev-parse origin/main
```

`main` doit rester inchangé par la suppression locale et le worktree doit rester propre.

---

## D. REPRENDRE IMMÉDIATEMENT LE TOUR 10EK

Une fois C terminé, NE TERMINE PAS LE TOUR.

Reprends immédiatement `research/tour10ek_regular_part_producer_20260819/CODEX_PROMPT.md` à partir de son build de référence et de son audit scientifique. Le nettoyage de branche n'est pas un résultat scientifique et ne doit pas consommer le tour.

Ordre obligatoire :

```text
1. build global de référence
2. audit 0 sorry / 0 admit / axiomes
3. réaudit FL/FM/FJ/FK
4. front principal : partie régulière canonique du canal premier au vrai zéro
5. réflexion exacte de ce datum
6. soudure au carrier / accumulationConstant / holonomie
7. si insuffisant : premier jet local canonique dans le MEME tour
8. Corr seulement si une vraie borne suffisante est désormais prouvée
9. composer tout nouveau Q jusqu'au socket orientedFidelitySurface
10. build global final
11. mise à jour des quatre documents maîtres + matrice
12. commit/push direct main
13. preuve Git finale
```

Aucun résultat ne peut être déclaré comme progrès de fermeture s'il ne passe pas l'audit :

```text
DERIVED_FROM_REAL_OBJECTS = true
USES_TRUE_ZERO_ESSENTIALLY = true
RADIAL_SENSITIVE = true
USES_FREE_CORR = false
USES_CHOSEN_NORMALIZATION = false
NOT_EQUIVALENT_TO_RH = true
NOT_EQUIVALENT_TO_ORIENTED_FIDELITY = true
SEMANTIC_MATH_LEAN_MATRIX_ALIGNED = true
```

Le TDD terminal existant doit continuer à compiler jusqu'à `RiemannHypothesis` pendant tout le tour.

---

## E. Sortie supplémentaire obligatoire

En plus de la sortie de `CODEX_PROMPT.md`, imprime :

```text
STALE_10EH_LOCAL_BRANCH_AUDITED = true|false
STALE_10EH_LOCAL_BRANCH_PAYLOAD_SUBSUMED = true|false
FJ_BLOB_OLD = sha
FJ_BLOB_MAIN = sha
STALE_10EH_LOCAL_BRANCH_DELETED = true|false
STALE_10EH_REMOTE_REF_DELETED_OR_ABSENT = true|false
TOUR_10EK_RESUMED_AFTER_BRANCH_CLEANUP = true|false
```

Le but est de ne plus confondre `commit unique` avec `contenu unique`.