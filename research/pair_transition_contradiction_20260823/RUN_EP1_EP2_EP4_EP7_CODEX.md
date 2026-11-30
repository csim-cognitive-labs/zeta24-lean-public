# CODEX — EP1 / EP2 / EP4 / EP7 — PAIR–TRANSITION CONTRADICTION CAMPAIGN

## 0. Bootstrap obligatoire

```bash
git fetch origin main
git status --short
git branch --show-current
git rev-parse HEAD
git rev-parse origin/main
git merge-base --is-ancestor HEAD origin/main
git merge --ff-only origin/main
git status --short
git rev-parse HEAD
git rev-parse origin/main
```

Continuer uniquement si :

```text
branch = main
worktree clean
HEAD = origin/main
```

Enregistrer ce commit comme `HEAD_INITIAL`.

## 1. Lire les cinq maîtres, dans cet ordre

```text
docs/RH_STRATEGIE_SEMANTIQUE.md
docs/RH_STRATEGIE_MATHEMATIQUE.md
docs/RH_Hypotheses.md
docs/RH_EXPERIMENTS.md
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
```

Aucun ancien document ne peut remplacer ces cinq maîtres.

## 2. Nature de la mission

```text
MISSION_TYPE = NUMERIC_SYMBOLIC_FALSIFICATION_ONLY
NEW_RH_CLOSURE_LEAN = FORBIDDEN
LEAN_SCIENTIFIC_SOURCE_CHANGE = FORBIDDEN
DIRECT_HOFF_TO_FALSE_SEARCH = FORBIDDEN
EXPERIMENT_IS_PROOF_PREMISE = false
```

Tu peux créer scripts Python, CSV/JSON, rapports markdown et artefacts de reproductibilité sous :

```text
research/pair_transition_contradiction_20260823/
```

Tu ne modifies pas les cinq documents maîtres. Le rapport sera ensuite audité et consolidé par ChatGPT.

## 3. Objet mathématique à reproduire

Pour une paire synthétique complète :

```text
rho  = 1/2 + d + i gamma
rho* = 1/2 - d + i gamma
lambda = gamma - i d
```

Pour une transition entre deux premiers successifs :

```text
t_n = log(p_(n+1)/p_n)
u_n = cos(lambda * t_n)
```

Écrire :

```text
u = x + i y
x_n = cos(gamma t_n) cosh(d t_n)
y_n = sin(gamma t_n) sinh(d t_n)
```

Pour un bloc B et multiplicité m=1 pour l’instrument :

```text
K_pair = 2 * (x x^T - y y^T)
```

Pour deux transitions :

```text
Delta = x1*y2 - x2*y1
c = (-x2, x1)
q = c^T K_pair c
```

Le théorème papier prédit sous `d != 0` qu’il existe des transitions avec :

```text
Delta != 0
q < 0
```

Au contrôle `d=0`, le mécanisme transverse donne `y=0`.

## 4. Données

Priorité aux données déjà présentes dans le dépôt. Ne pas utiliser le web.

### Hauteurs gamma

Chercher les hauteurs de vrais zéros déjà stockées/certifiées dans le projet. Utiliser au moins :

```text
20 premières hauteurs pour le run rapide
100 premières hauteurs pour le run principal si disponibles localement
```

Documenter exactement leur source repo et son SHA256.

### Premiers

Utiliser une table existante du projet si disponible, sinon générer déterministiquement les premiers en Python.

Run principal recommandé : au moins les 100 000 premiers si le temps reste inférieur à 30 minutes par expérience ; sinon choisir le plus grand échantillon reproductible sous ce budget.

## 5. Grille de défauts synthétiques

Pair-first obligatoire. Ne jamais injecter une branche seule comme système OFF complet.

Utiliser au minimum :

```text
d = 0
d = 1e-6
d = 1e-5
d = 1e-4
d = 1e-3
d = 1e-2
d = 5e-2
d = 1e-1
d = 2.5e-1
```

`d=0` est contrôle critique, les autres sont contrôles d’instrument et non prétendus vrais zéros.

## 6. EP1 — pair vs single-member ablation

Pour chaque gamma, d et bloc testé, calculer séparément :

```text
single direct branch features
single reflected branch features
full reflected pair block
```

Mesurer :

```text
norm
condition number when defined
rank numerical
min/max eigenvalue of pair block
Delta
q = c^T K c
```

Objectif : quantifier ce qui n’est visible ou stable qu’après assemblage de la paire.

Ne conclure aucune loi universelle depuis l’expérience.

## 7. EP2 — pivot / curvature on real prime triples

Pour chaque triple de premiers successifs :

```text
q_n = p_(n+1)^2 / (p_n * p_(n+2))
log_curvature = log(q_n)
predicted_pair_log_modulus_ratio = -2*d*log(q_n)
```

Vérifier numériquement la formule directe/réfléchie depuis les probes/carrier déjà définis dans les scripts du projet quand possible.

Rapporter :

```text
min/max/median |log_curvature|
count q_n = 1 exactly
sign distribution
sensitivity versus d
canonical 5,7,11 case separately
```

Contrôles : triples permutés et faux pivots.

## 8. EP4 — theorem-A-matrix instrument replay

### EP4-A — arbitrary transition pairs

Pour chaque gamma/d non nul :

1. prendre des transitions tardives où `t_n` est petit ;
2. calculer `r_n = tan(gamma*t_n)*tanh(d*t_n)` ;
3. rechercher explicitement deux indices `n1,n2` avec `r_n1 != r_n2` ;
4. calculer `Delta` ;
5. construire `c=(-x2,x1)` ;
6. vérifier `q=c^T K_pair c < 0`.

Rapporter la marge numérique :

```text
Delta
q
q / ||c||^2
smallest eigenvalue
```

Le but est de reproduire quantitativement le théorème papier, pas de le prouver numériquement.

### EP4-B — first-return structured blocks

Détecter les premiers retours de la grammaire modulo 6.

Pour chaque retour, conserver :

```text
incoming transition
outgoing transition
```

Tester si ces deux transitions seules donnent `Delta != 0` et `q<0`.

Rapporter le taux de succès pour chaque gamma/d et chaque orientation grammaticale.

### EP4-C — pivot and next enriched blocks

Construire successivement :

```text
incoming + outgoing
incoming + pivot + outgoing
incoming + pivot + outgoing + next
```

Pour les blocs >2, calculer l’inertie complète de `K_pair` et la plus petite valeur propre.

Question principale : l’ajout du pivot ou de `next` augmente-t-il la robustesse de la direction négative ?

## 9. EP7 — next-transition memory

Comparer pour chaque premier retour :

```text
block without next
block with next
```

Mesurer :

```text
minimum eigenvalue
negative index
rank
condition number
change in most-negative Rayleigh quotient
```

Classer les retours où la transition suivante :

```text
amplifies
preserves
reduces
cancels numerically
```

la signature négative.

## 10. Contrôles destructifs obligatoires

Sur un sous-échantillon fixé avant lecture des résultats, refaire EP4-C avec :

1. `d=0` ;
2. gamma déplacé de `+0.123456789` ;
3. premiers permutés mais mêmes valeurs ;
4. ordre des états modulo 6 permuté ;
5. longueurs `t_n` permutées ;
6. pseudo-transitions positives ayant même distribution approximative ;
7. miroir supprimé ;
8. orientation de retour inversée quand le bloc le permet.

Rapporter exactement ce qui change ou ne change pas. Ne pas qualifier un candidat de prime-specific s’il survit intact à la destruction de l’arithmétique réelle.

## 11. Multi-précision

Pour au moins 100 cas choisis déterministiquement, recalculer les quantités critiques avec `mpmath` à :

```text
80 digits
160 digits
320 digits
```

Vérifier stabilité de :

```text
sign(Delta)
sign(q)
smallest eigenvalue sign
```

Si le signe change avec la précision, classer le cas `NUMERICALLY_ILL_CONDITIONED` et ne pas l’utiliser comme evidence positive ou négative.

## 12. Discovery / validation / holdout

Avant calcul : partitionner déterministiquement les blocs :

```text
50% discovery
25% validation
25% holdout
```

Toute formule ou métrique nouvelle découverte sur discovery doit être figée avant ouverture validation/holdout.

Ne pas optimiser une formule après lecture du holdout.

## 13. Sorties obligatoires

Créer au minimum :

```text
research/pair_transition_contradiction_20260823/scripts/run_ep1_ep2_ep4_ep7.py
research/pair_transition_contradiction_20260823/results/ep1_summary.json
research/pair_transition_contradiction_20260823/results/ep2_summary.json
research/pair_transition_contradiction_20260823/results/ep4_summary.json
research/pair_transition_contradiction_20260823/results/ep7_summary.json
research/pair_transition_contradiction_20260823/results/destructive_controls.json
research/pair_transition_contradiction_20260823/results/multiprecision_checks.json
research/pair_transition_contradiction_20260823/REPORT_EP1_EP2_EP4_EP7_CODEX.md
```

Ajouter SHA256 des scripts, données et résultats au rapport.

## 14. Rapport scientifique demandé

Le rapport doit répondre sans extrapolation :

```text
EP1_PAIR_ADVANTAGE = ...
EP2_PIVOT_CURVATURE_FORMULA_REPRODUCED = true/false
EP4_ARBITRARY_TRANSITION_NEGATIVE_DIRECTION_REPRODUCED = true/false
EP4_FIRST_RETURN_TWO_EDGE_SUCCESS_RATE = ...
EP4_PIVOT_ENRICHMENT_EFFECT = ...
EP7_NEXT_TRANSITION_EFFECT = ...
D0_CONTROL = PASS/FAIL
DESTRUCTIVE_CONTROLS = ...
MULTIPRECISION_STABILITY = ...
NEW_EXACT_IDENTITY_CANDIDATES = [...]
EXACTLY_FALSIFIED_FORMS = [...]
UNDECIDED = [...]
```

Aucun `CLOSURE_CERTIFIED`, `NONCLOSURE_CERTIFIED` ou `RH_PROVED`.

## 15. Interdictions

```text
NO_WEB
NO_NEW_LEAN_CLOSURE
NO_SORRY
NO_AXIOM
NO_MASTER_DOC_EDIT
NO_PROMOTION_OF_NUMERIC_PATTERN_TO_THEOREM
NO_SINGLE_BRANCH_OFF_SYSTEM
NO_TARGET_STRENGTH_ASSUMPTION
```

## 16. Commit / push

Après exécution, committer uniquement scripts, résultats et rapport de cette mission.

Puis :

```bash
git push origin main
git rev-parse HEAD
git rev-parse origin/main
git status --short
git merge-base HEAD_INITIAL HEAD
```

Rapporter :

```text
HEAD_INITIAL
HEAD_FINAL
HEAD_EQUALS_ORIGIN_MAIN
WORKTREE_CLEAN
EXPERIMENT_RUNTIME
FILES_CREATED
VERDICTS
```
