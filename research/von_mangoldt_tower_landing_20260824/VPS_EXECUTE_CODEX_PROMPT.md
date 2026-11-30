# PROMPT VPS — mettre à jour puis exécuter la campagne Codex

Travaille directement sur le VPS dans le clone local de :

```text
csim-cognitive-labs/neuro-symbolic-consensus
```

## Objectif

1. mettre le clone à jour sur `origin/main` sans perdre aucun travail local ;
2. vérifier que le commit contenant la campagne `9de3b2425c4e70179700e9c6b641a54a3b76764c` est dans l'historique ;
3. lire entièrement puis exécuter :

```text
research/von_mangoldt_tower_landing_20260824/RUN_VON_MANGOLDT_TOWER_LANDING_CODEX.md
```

4. exécuter toutes les phases A à J et produire tous les artefacts demandés ;
5. committer et pousser uniquement les résultats de la campagne sur `main` ;
6. rendre tous les flags finaux sans surinterprétation.

## Mise à jour sûre

Commence exactement par :

```bash
git status --short
git branch --show-current
git rev-parse HEAD
git fetch origin
git checkout main
git pull --ff-only origin main
git status --short
git rev-parse HEAD
git merge-base --is-ancestor 9de3b2425c4e70179700e9c6b641a54a3b76764c HEAD && echo CAMPAIGN_COMMIT_PRESENT=true
```

Si le premier `git status --short` n'est pas vide :

```text
STOP destructive operations.
Do not reset --hard.
Do not clean.
Do not overwrite.
Do not silently stash.
Report the exact local files and preserve them before continuing.
```

Le worktree doit être propre avant l'exécution scientifique.

## Vérification du prompt

```bash
test -f research/von_mangoldt_tower_landing_20260824/RUN_VON_MANGOLDT_TOWER_LANDING_CODEX.md
cat research/von_mangoldt_tower_landing_20260824/RUN_VON_MANGOLDT_TOWER_LANDING_CODEX.md
```

Lis aussi intégralement les maîtres demandés par ce prompt avant de coder.

## Exécution

Exécute le prompt **sans en réduire les phases**.

Points non négociables :

```text
- conserver terme par terme les branches rho/rho*
- conserver p et m
- conserver centered q^m ET full Von-Mangoldt atom
- comparer OFF pair et ON double
- étudier d -> 0 avec m ~ 1/|d|
- ne jamais utiliser moyenne/statistique comme preuve
- auditer séparément chaque somme
- auditer domaines de convergence/continuation
- ne jamais appeler un raw tsum une continuation analytique sans théorème
- réauditer anthropics/zeta-23-lean en lecture seule
- ne jamais promouvoir un détecteur en contradiction
- ne créer aucun nouveau théorème RH terminal
- ne modifier aucun des cinq documents maîtres pendant cette exécution
```

Pour `anthropics/zeta-23-lean`, utiliser un clone externe read-only, par exemple :

```bash
rm -rf /tmp/zeta-23-lean-audit
git clone --depth 1 https://github.com/anthropics/zeta-23-lean.git /tmp/zeta-23-lean-audit
cd /tmp/zeta-23-lean-audit
git rev-parse HEAD
cd -
```

Cette suppression est autorisée uniquement pour `/tmp/zeta-23-lean-audit`, jamais dans le repository utilisateur.

## Build / Lean

Compiler les modules existants si le prompt en a besoin pour confirmer les types et domaines. Ne pas modifier les énoncés pour faire passer un résultat.

Toute création Lean d'audit doit rester temporaire/research-only et ne doit pas introduire :

```text
sorry
admit
axiom
RH-strength premise
```

## Fin de run

Avant commit :

```bash
git status --short
```

Vérifier que les changements concernent seulement :

```text
research/von_mangoldt_tower_landing_20260824/
```

sauf nécessité technique explicitement documentée par le prompt.

Puis :

```bash
git add research/von_mangoldt_tower_landing_20260824
git commit -m "RH: run Von Mangoldt tower landing campaign"
git push origin main
git status --short
git rev-parse HEAD
git log -1 --oneline
```

## Rapport final obligatoire

Recopier exactement les flags de `CODEX_RESULTS.md` :

```text
HEAD_INITIAL
HEAD_FINAL
WORKTREE_CLEAN
FULL_BUILD_IF_RUN
LOCAL_PRIME_POWER_ATOM_IDENTITY
ZEROHOOD_FIRST_ENTRY
ZEROHOOD_FIRST_LOSS
FINITE_ZEROHOOD_EXTRACTION_FOUND
FINITE_EXTRACTION_NAMES
PAIR_OFF_VS_DOUBLE_ON_SEPARATED_BY_EXTRACTION
CENTERED_RELATIVE_AMPLIFICATION
FULL_ATOM_ABSOLUTE_DAMPING
TIGHT_SCALING_SURVIVES_RELATIVELY
AGGREGATION_FIRST_MEMBER_IDENTITY_LOSS
AGGREGATION_FIRST_SIGNED_D_LOSS
GLOBAL_POLE_CARRIAGE
ORIENTED_SECTOR_CONTINUATION_STATUS
CANONICAL_CORR_FOUND
ZETA23_CLASSIFICATION
ZETA23_NEW_REUSABLE_OBJECTS
INFINITY_STATUS
CONTRADICTION_FOUND
CONTRADICTION_COUNT
CONTRADICTION_NAMES
SMALLEST_MISSING_LAWS
TARGET_STRENGTH_REJECTIONS
SMOOTHING_REJECTIONS
RH_PROVED
```

Puis donner :

```text
FILES_CREATED
FILES_MODIFIED
COMMIT_SHA
PUSH_STATUS
HEAD_EQUALS_ORIGIN_MAIN
```

Ne mettre :

```text
CONTRADICTION_FOUND=true
```

que si deux lois indépendantes et incompatibles ont été établies sur le même objet avec G18/G19 satisfaits.

Ne mettre :

```text
RH_PROVED=true
```

que si cette contradiction est universalisée à tout zéro non trivial et ne contient aucun trou scientifique.