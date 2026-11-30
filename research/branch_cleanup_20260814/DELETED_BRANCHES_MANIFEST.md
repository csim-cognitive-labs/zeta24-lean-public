# Manifeste de nettoyage des branches locales — 2026-08-14

Contexte : `main` est à jour avec `origin/main` (HEAD @ `86b412cf`). L'utilisateur veut
ne conserver que `main` en local. Ce manifeste est le filet de sécurité écrit AVANT toute
suppression : même supprimée, chaque branche listée ici reste retrouvable par son SHA
complet via `git show <SHA>` ou `git checkout -b <nom> <SHA>` tant que le SHA reste
accessible (reflog / objets non garbage-collectés).

Procédure de vérification : pour chaque branche, `git merge-base --is-ancestor <branche> main`
détermine si tous ses commits sont déjà des ancêtres de `main` ; `git rev-list --count main..<branche>`
compte les commits qui existent UNIQUEMENT sur la branche (absents de `main`).

## Tableau récapitulatif

| Branche | SHA complet | Contenue dans main | Commits uniques |
|---|---|---|---|
| archive/tour10k-invalid-percentage-run-20260804 | 2ad91a9bc457b1282f3552edd1665b2469525dde | NON | 1 |
| assistant/global-prime-law-audit | af40820678efdad7fb19e9e8b281cd75b001dc3e | OUI | 0 |
| audit/p4-4c-horizontal-logderiv-wip | cdf123a4945a6733772304a548b9435a0d10008f | OUI | 0 |
| audit/p4-5-left-vertical-wip-20260720 | e699f67f1e6af83cc484e24a964c10c5c072f503 | OUI | 0 |
| claude-10ar-superseded-a4049176 | a4049176841f944ce469b140c9a80af8a51d5e87 | NON | 2 |
| codex/fix-and-validate-p4-known-pattern-gate | 01e819674209bfafd7ee083bd1815fe94ef20197 | OUI | 0 |
| feat/wiki-v2-slm-chat | 0b492b81aac0ea80950023d32d1104539a00e555 | OUI | 0 |
| safety/vps-state-before-round23-audit-20260721T035818Z | 022ab74c32d89420c07d7a691767771af6af9df4 | OUI | 0 |
| worktree-agent-a65b7102a48cf743b | 1ccb5239d35ef50e9b575e52fff3758d8fe82b6d | OUI (0 commit unique) — mais checked out dans un worktree | 0 |

## Détail des branches NON contenues dans main (travail non fusionné)

### archive/tour10k-invalid-percentage-run-20260804 (SHA 2ad91a9bc457b1282f3552edd1665b2469525dde)

1 commit unique :

```
2ad91a9b archive: preserve semantically invalid Tour 10K percentage run
```

### claude-10ar-superseded-a4049176 (SHA a4049176841f944ce469b140c9a80af8a51d5e87)

2 commits uniques :

```
a4049176 research: Tour 10AR relational rigidity recovery by composition only
a9158638 build: certify Round26AO/AP rigidity packaging under lake build
```

## Décision d'application

- Branches à 0 commit unique (contenues dans main) : suppression avec `git branch -d`
  (sûre — refuse si non fusionné), SAUF `worktree-agent-a65b7102a48cf743b` qui est
  actuellement occupée par un worktree actif
  (`/opt/NeuroSymbolicModel/.claude/worktrees/agent-a65b7102a48cf743b`) et ne peut donc
  pas être supprimée par `git branch -d`/`-D` sans retirer d'abord le worktree — action
  laissée à l'utilisateur.
- Branches avec commits uniques (NON contenues) : **conservées**, non touchées. Décision
  de suppression laissée à l'utilisateur.
