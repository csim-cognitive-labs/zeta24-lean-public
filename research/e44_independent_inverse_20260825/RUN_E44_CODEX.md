# RUN E44 CODEX — RESET SCIENTIFIQUE POST-E38

Repository: `csim-cognitive-labs/neuro-symbolic-consensus`
Branch: `main` only
Date: 2026-08-25

# MISSION

E38 est DISQUALIFIÉE. Aucune conclusion positive ne peut en dériver.

Tu dois :

1. lire les cinq maîtres actuels ;
2. confirmer que le programme actif de contacts ne conserve que E44 comme inverse algébrique ;
3. exécuter le replay autonome E44 sur 10 vrais zéros numériques ;
4. certifier que ce replay n'utilise aucun premier, rang, pivot ou fenêtre première ;
5. certifier que l'inverse lit uniquement `(L,R,m)` ;
6. classer le replay `ROUNDTRIP_ONLY` puisque le forward lit le point connu ;
7. auditer le repository pour chercher un producteur réellement indépendant de `(L,R,m)` ;
8. ne promouvoir aucun candidat qui lit `beta`, `rho.re`, E38, un pivot conditionnel ou une source zéro contenant beta ;
9. si aucun producteur indépendant n'existe, écrire le premier type exact manquant ;
10. mettre à jour les cinq maîtres, compiler les Lean non terminaux pertinents, auditer sorry/admit/axioms, commit et push.

# 0. BOOTSTRAP

```bash
git fetch origin main
git status --short
git branch --show-current
git rev-parse HEAD
git rev-parse origin/main
git merge-base --is-ancestor HEAD origin/main
```

Si propre et `main` :

```bash
git merge --ff-only origin/main
```

Enregistrer `HEAD_INITIAL`.

# 1. AUTORITÉS

Lire intégralement :

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
AGENTS.md
```

Règle absolue :

```text
E38 scientific authority = zero
E38 positive descendants = zero
E44 inverse = retained
```

# 2. REPLAY E44 AUTONOME

Exécuter :

```bash
python research/e44_independent_inverse_20260825/run_e44_standalone.py
```

Le script doit avoir :

```text
STAGE fixed globally before data
BRANCH_INDEX fixed globally before data
no prime generation
no rank-to-prime rule
no pivot
no prime window
no branch chosen to enclose anything
```

Vérifier le code source, pas seulement le JSON.

Le forward lit `beta,gamma` uniquement pour tester l'inverse. Le verdict obligatoire est donc :

```text
E44_INVERSE_IMPLEMENTATION = VERIFIED | FAILED
E44_REPLAY = ROUNDTRIP_ONLY
INDEPENDENT_BETA_MEASUREMENT = false
RH_EVIDENCE = false
```

# 3. FORMALISER E44 DIRECTEMENT

Créer si possible un module indépendant de tout fichier E38 :

```text
RhGapCriterion/E44ContactInverse.lean
```

Objectif : formaliser les équations du modèle E44 sans premier/pivot/rang.

Définir au minimum un type ou prédicat de paire de contacts consécutifs avec données :

```text
beta gamma : ℝ
m : ℕ
L R : ℝ
```

et hypothèses positives nécessaires.

Prouver algébriquement, lorsque les équations de contacts E44 sont satisfaites :

```text
gamma = pi*m / log(R/L)
```

et une version robuste de la récupération de beta. Si `tan`/branches rendent la preuve fragile, préférer une relation division-free ou une caractérisation locale avec hypothèses explicites.

INTERDIT : importer des données E38 pour instancier le theorem.

# 4. RECHERCHE DU PRODUCTEUR INDÉPENDANT

Chercher dans le repository des théorèmes/objets pouvant réellement produire `(L,R,m)`.

Réservoir autorisé à auditer, mais sans présumer qu'il produit des contacts :

```text
Perron.f
zeroPrimeStepContribution
ZeroPrimeTerminalReconstruction
ZeroPrimeGrammarCapture
SemanticMirrorPairPrimeWeld
towerCharacter
localEdgeDefect
Round26FHCentralPrimePivotCarrier
DefectAnchoredReturnData
ExhaustiveSameObjectOfflineContext
```

Pour chaque candidat, répondre :

```text
WHAT ARE ITS INPUTS?
DOES IT READ rho.re?
DOES IT READ AN OBJECT CONTAINING rho.re?
DOES IT PRODUCE TWO REAL NUMBERS L<R?
DOES IT PRODUCE A STAGE m?
DOES IT PROVE THE E44 CONTACT EQUATIONS?
IS THE OUTPUT IDENTICAL FOR rho AND mirror FROM SHARED INPUTS ONLY?
```

Ne pas conclure depuis le nom `contact`, `tower`, `pivot`, `weld` ou `Perron`.

# 5. KILL TESTS

Rejeter tout producteur qui :

```text
reads beta/rho.re
uses E38/E43/E45 data
uses rank-aligned pivot convention
selects a branch after seeing a pivot/prime
uses primeDeterminedZeroSource and then reads beta
assumes same mirror contacts
assumes criticality
is equivalent to RH as a premise
only outputs contactRatio/norm/defect without theorem to actual E44 L,R,m
```

# 6. FORME DE FERMETURE AUTORISÉE

Seulement si un producteur indépendant `P` est PROUVÉ :

```text
rho true zero
rho* true mirror
same allowed inputs
P -> same L,R,m
E44 fidelity for rho
E44 fidelity for rho*
E44 inverse -> beta = beta_hat and 1-beta = beta_hat
-> beta=1/2
```

Avant tout Lean terminal, écrire cette preuve complète dans `docs/RH_STRATEGIE_MATHEMATIQUE.md` et auditer target-strength.

Sinon :

```text
PAPER_CONTRADICTION_COMPLETE = false
TERMINAL_LEAN_CREATED = false
RIEMANN_HYPOTHESIS_PROVED = false
```

# 7. SORTIE

Créer :

```text
research/e44_independent_inverse_20260825/CODEX_RESULTS.md
```

avec :

```text
HEAD_INITIAL =
HEAD_FINAL =
FILES_CHANGED =

E38_REFERENCES_USED_AS_POSITIVE_EVIDENCE = 0
E44_REPLAY_STATUS =
E44_MAX_BETA_ERROR =
E44_MAX_GAMMA_ERROR =
E44_INVERSE_ONLY_INPUTS_CERTIFIED =

E44_LEAN_CREATED =
E44_LEAN_TARGETED_BUILD =
E44_LEAN_AXIOMS =

INDEPENDENT_PRODUCER_FOUND =
PRODUCER_EXACT_STATEMENT =
PRODUCER_READS_BETA =
PRODUCER_E44_FIDELITY_PROVED =
MIRROR_SAME_OUTPUT_PROVED =

PAPER_CONTRADICTION_COMPLETE =
TERMINAL_LEAN_CREATED =
RIEMANN_HYPOTHESIS_PROVED =

SORRY_COUNT =
ADMIT_COUNT =
NEW_AXIOMS =
FULL_BUILD =
SCIENTIFIC_VERDICT =
FIRST_EXACT_MISSING_TYPE =
```

# 8. FINAL

Commit direct `main`, push, vérifier :

```bash
git rev-parse HEAD
git rev-parse origin/main
git status --short
```

Livrer seulement avec worktree propre et `HEAD=origin/main`.
