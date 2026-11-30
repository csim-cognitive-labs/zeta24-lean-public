# VPS — EXÉCUTER LA CAMPAGNE DE RUPTURE CAUSALE

Travaille dans le clone VPS de `csim-cognitive-labs/neuro-symbolic-consensus`.

## 1. Mise à jour sûre

```bash
git status --short
git branch --show-current
git rev-parse HEAD
git fetch origin
git checkout main
git pull --ff-only origin main
git status --short
git rev-parse HEAD
git merge-base --is-ancestor b74cf5a64a6e389e2dbccf2d7566220630c97274 HEAD && echo CAUSAL_CAMPAIGN_PRESENT=true
```

Si le premier `git status --short` n'est pas vide : ne fais ni `reset --hard`, ni `clean`, ni stash silencieux. Protège et rapporte les fichiers locaux avant de continuer.

## 2. Lecture obligatoire

```bash
cat research/causal_rupture_20260824/CAUSAL_PROOF_CONTRACT.md
cat research/causal_rupture_20260824/RUN_CAUSAL_RUPTURE_CAMPAIGN_CODEX.md
```

Puis exécute INTÉGRALEMENT :

```text
research/causal_rupture_20260824/RUN_CAUSAL_RUPTURE_CAMPAIGN_CODEX.md
```

Ne remplace aucune phase par un résumé.

## 3. Discipline scientifique

```text
A detector is not a contradiction.
An amplification is not a contradiction.
A missing law is not a contradiction.
A target-equivalent bound is forbidden.
Every contradiction must pass G20 on the same exact object.
Do not re-run unchanged grammar/pivot tests as a primary result.
Do not conflate tau15/tau51 sector orientation with rho/rho* member identity.
Do not conflate zero-conditioned Laurent localization with prime-side recovery of zerohood.
```

## 4. Fin

Commit/push campaign results on `main`, ensure clean worktree, and return every flag required by the campaign prompt plus exact commit SHA and file list.
