# CODEX — G13/G14 PERSISTENT REPLAY CAPSULE — R12/C8

## 0. Bootstrap

Synchroniser `main` selon `AGENTS.md`, enregistrer `HEAD_INITIAL`, exiger worktree propre et `HEAD=origin/main`.

## 1. Lire les cinq maîtres

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
```

Mission purement formelle/reproductibilité : aucune recherche de fermeture.

## 2. Périmètre

Recertifier exactement les wrappers déjà certifiés :

```text
RhGapTrusted.R12PartitionStatement
RhGapTrusted.C8BarycentricStatement
```

avec les solutions existantes :

```text
RhGap.SemanticTransportClosure20260821.trustedR12Partition
RhGap.SemanticTransportClosure20260821.trustedC8Barycentric
```

Ne modifier aucun statement scientifique.

## 3. Outils pinés attendus

Reprendre et vérifier les commits documentés :

```text
Lean v4.31.0
Mathlib fabf563a7c95a166b8d7b6efca11c8b4dc9d911f
comparator fd2e25de155523dbce1f35d410511f9f63998461
comparator landrun fix 9badaf470d8f724346d33738bd273efacd78df76
lean4export 8554815c2dc6b7abe99ec1f08849c9759ba77947
landrun 811cfff51ceaf3d9843708aa6d22e9b84ccac8b4
nanoda 6ae1f0cd962f081f6c423454c5da729d841236a7
```

Si une version diffère, arrêter et rapporter avant d’appeler le replay équivalent.

## 4. G13 — capsule persistante

Créer :

```text
formalization/rh_gap_criterion/audit/certificates/R12_C8_20260823/
```

contenant au minimum :

```text
MANIFEST.json
COMMANDS.txt
comparator.stdout.txt
comparator.stderr.txt
sha256sums.txt
toolchain.json
statement_manifest.json
generate_challenge.py
```

Le générateur doit reconstruire déterministiquement les fichiers temporaires :

```text
Challenge.lean
Solution.lean
config.json
```

Les placeholders éventuels restent générés hors de la formalisation active et ne doivent pas introduire de `sorry` dans `RhGapCriterion/`.

Le manifest enregistre :

```text
repo_head
lean_toolchain
mathlib_sha
challenge_statement_names
solution_theorem_names
permitted_axioms
comparator commit/tree
lean4export commit
landrun commit
nanoda commit
binary SHA256s
Challenge SHA256
Solution SHA256
config SHA256
stdout/stderr SHA256
exit code
```

## 5. Replay normal

Exécuter comparator avec :

```text
enable_nanoda = true
permitted axioms = propext, Quot.sound, Classical.choice
```

Conserver intégralement stdout/stderr dans la capsule.

Résultats exigés pour PASS :

```text
STATEMENT_EQUALITY_R12 = PASS
STATEMENT_EQUALITY_C8 = PASS
PERMITTED_AXIOMS = PASS
LEAN_KERNEL = PASS
NANODA = PASS
```

## 6. G14 — clean-room replay

Créer un environnement propre hors dépôt de travail :

1. fresh clone exact au `HEAD_INITIAL` ;
2. aucune `.olean` solution préexistante ;
3. reconstruire la capsule et les challenges depuis le générateur versionné ;
4. exécuter sous utilisateur non privilégié ;
5. utiliser le sandbox comparator/landrun conforme à ses préconditions ;
6. replay Lean ;
7. replay nanoda ;
8. comparer les SHA256 des inputs générés à ceux de la capsule.

Conserver un transcript séparé :

```text
cleanroom.stdout.txt
cleanroom.stderr.txt
cleanroom_sha256s.txt
```

## 7. Non-régression

Après ajout de la capsule :

```bash
cd formalization/rh_gap_criterion
../..//scripts/rh_formal_excellence_audit.sh || scripts/rh_formal_excellence_audit.sh
lake build
```

Adapter uniquement le chemin de script, pas le contenu scientifique.

Exiger :

```text
ROOT_FULL_BUILD = PASS
SORRY = 0
ADMIT = 0
NEW_AXIOM = 0
AXIOMS = [propext, Classical.choice, Quot.sound]
```

## 8. Interdictions

```text
NO_NEW_RH_CLOSURE_LEAN
NO_CHANGE_TO_TRUSTED_STATEMENTS
NO_CHANGE_TO_R12_C8_THEOREM_TYPES
NO_NEW_SCIENTIFIC_HYPOTHESIS
NO_MASTER_DOC_EDIT
NO_CLOSURE_CLAIM
```

## 9. Rapport

Créer :

```text
research/certification_framework_20260823/REPORT_G13_G14_R12_C8_CODEX.md
```

avec :

```text
HEAD_INITIAL
HEAD_FINAL
ROOT_FULL_BUILD
G13_CAPSULE = PASS/FAIL
G14_CLEAN_ROOM = PASS/FAIL
STATEMENT_EQUALITY_R12
STATEMENT_EQUALITY_C8
LEAN_KERNEL
NANODA
PERMITTED_AXIOMS
INPUT_HASH_REPRODUCIBILITY
WORKTREE_CLEAN
HEAD_EQUALS_ORIGIN_MAIN
```

## 10. Commit/push

Committer uniquement la capsule, les éventuels scripts de certification et le rapport. Push direct sur `main`, puis vérifier HEAD final et worktree propre.