# Codex — synchroniser le checkout puis exécuter l'audit sémantique Lean

Le précédent passage n'a rien compilé parce que le checkout local était resté sur :

```text
662eef1e11e124898aa4ec82731f62f7b4312669
```

alors que `origin/main` était déjà sur :

```text
9f69070ab583c93f0ee6ef31f9d9136fb02d28d2
```

GitHub confirme que `662eef1e...` est l'ancêtre exact de `9f69070a...` et que `origin/main` est 7 commits en avance. Il s'agit donc d'un fast-forward, pas d'une divergence à résoudre.

## 1. Synchronisation obligatoire

Depuis la racine du dépôt :

```bash
git status --porcelain
git fetch origin main
git switch main
git merge --ff-only origin/main
git rev-parse HEAD
git rev-parse origin/main
git status --porcelain
```

Conditions impératives avant de poursuivre :

```text
HEAD == origin/main
working tree clean
```

Le HEAD attendu immédiatement après synchronisation est au minimum :

```text
9f69070ab583c93f0ee6ef31f9d9136fb02d28d2
```

Si `origin/main` a avancé depuis, utilise le nouveau `origin/main` uniquement s'il est descendant de `9f69070a...`. Ne reviens jamais à `662eef1e...`.

N'utilise pas `git reset --hard`. Le fast-forward suffit.

## 2. Vérification des fichiers qui manquaient dans l'ancien checkout

Vérifie que ces fichiers existent maintenant :

```bash
test -f formalization/rh_gap_criterion/RhGapCriterion/SemanticTransportClosure20260821/ActualPartneredTransport.lean
test -f formalization/rh_gap_criterion/RhGapCriterion/SemanticTransportClosure20260821/ProjectSemanticBridge.lean
test -f research/semantic_transport_actual_weld_20260822/CODEX_COMPILE_PROMPT.md
```

Puis vérifie que l'entrypoint importe bien les deux nouvelles couches :

```bash
grep -n "ActualPartneredTransport\|ProjectSemanticBridge" \
  formalization/rh_gap_criterion/RhGapCriterion/SemanticTransportClosure20260821.lean
```

## 3. Exécution de la mission originale

Lis maintenant intégralement :

```text
research/semantic_transport_actual_weld_20260822/CODEX_COMPILE_PROMPT.md
```

Puis exécute cette mission EN ENTIER, sans t'arrêter après le préflight.

Le fait que le checkout initial ait été ancien n'est PAS un résultat scientifique et ne doit plus apparaître comme motif d'arrêt une fois le fast-forward effectué.

## 4. Compilation minimale obligatoire avant tout audit logique

Depuis :

```bash
cd formalization/rh_gap_criterion
```

exécute au minimum :

```bash
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ActualPartneredTransport.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821/ProjectSemanticBridge.lean
lake env lean RhGapCriterion/SemanticTransportClosure20260821.lean
lake env lean RhGapCriterion.lean
lake build
```

Si une erreur apparaît, corrige seulement les erreurs d'élaboration/API/import/coercion/réécriture en préservant strictement les énoncés et les contraintes du prompt original.

## 5. Interdiction de nouveau faux arrêt

Ne retourne plus :

```text
NOT_RUN
NOT_AUDITED
```

pour la seule raison que `HEAD_INITIAL` était ancien. La première action de cette mission est précisément de synchroniser le checkout propre.

Un statut `NOT_RUN` n'est acceptable qu'en présence d'une impossibilité technique nouvelle et explicite après synchronisation, avec commande, stderr et cause exacte.

## 6. Rapport final

Utilise exactement le format du fichier :

```text
research/semantic_transport_actual_weld_20260822/CODEX_COMPILE_PROMPT.md
```

et ajoute au début :

```text
PRE_SYNC_HEAD =
POST_SYNC_HEAD =
ORIGIN_MAIN =
FAST_FORWARD_SUCCESS =
WORKTREE_CLEAN_AFTER_SYNC =
```

Ensuite fournis tous les statuts de compilation, axiomes et R1-R12 demandés par la mission originale.
