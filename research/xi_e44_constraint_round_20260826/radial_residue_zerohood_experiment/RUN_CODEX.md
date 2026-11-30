# Mission Codex — expérience directe résidu radial × zerohood

## Objet

Exécuter exactement le protocole pré-enregistré dans :

```text
research/xi_e44_constraint_round_20260826/radial_residue_zerohood_experiment/PREREGISTRATION.md
```

Ne pas modifier les seuils, les rangs, les grilles ou les critères après lecture du holdout.

Cette mission est EXPERIMENTALE. Elle ne doit pas tenter de prouver RH en Lean avant d'avoir produit les résultats numériques complets.

## Principe scientifique

Tester directement, zéro par zéro et sans somme :

```text
riemannZeta(1/2+x+i*gamma)=0  ET  4*x^2>0
```

Les objets synthétiques sont des POINTS DE CONTRÔLE, jamais appelés zéros.

Interdictions :

```text
aucune somme entre zéros pour décider le verdict
aucun budget Anthropic/RvM comme substitut à zerohood
aucune moyenne qui puisse compenser gauche/droite
aucun fit sur les rangs 121..200
aucune modification de seuil après ouverture du holdout
aucune hypothèse beta=1/2 utilisée pour rechercher une racine 2D
aucune conclusion universelle à partir du seul résultat numérique
```

## Étape 0 — intégrité

```bash
git status --short
git rev-parse HEAD
git rev-parse origin/main
```

Worktree propre requis avant modification. Travailler directement sur main.

Lire la méthodologie :

```text
docs/RH_METHODOLOGIE_SCIENTIFIQUE.md
research/xi_e44_constraint_round_20260826/radial_residue_zerohood_experiment/PREREGISTRATION.md
research/final_zeta_admissibility_checks_20260826/REPORT.md
```

## Étape 1 — reproductibilité contrôle consommé

Rejouer d'abord, sans le mélanger au holdout :

```text
rangs 1..15
beta=.4,.5,.6
```

Vérifier que les 30 contrôles OFF restent non nuls et que les 15 positions centrales restent nulles à la précision de travail.

Si ce contrôle échoue : ARRÊT, statut `EXPERIMENT_INVALID`.

## Étape 2 — holdout A : perturbation radiale individuelle 121..200

Pour chaque `n=121..200`, obtenir `gamma_n` par l'API numérique standard déjà utilisée dans le projet.

À hauteur exactement `gamma_n`, évaluer les deux côtés :

```text
beta = 1/2 +/- x
x in {1e-6,1e-5,1e-4,1e-3,1e-2,.05,.1,.2,.3,.4,.49}
```

Stocker pour CHAQUE point :

```text
n
gamma
beta
x
E_rad=4*x^2
Re(zeta)
Im(zeta)
|zeta|
```

Aucune agrégation ne remplace le tableau individuel.

Tester aussi le comportement local :

```text
|zeta(1/2+x+i gamma_n)|/|x|
```

pour `x=1e-6,1e-5,1e-4`, et comparer à `|zeta'(rho_n)|`.

Cette comparaison est un diagnostic du mécanisme local, pas le critère de zerohood.

## Étape 3 — holdout B : recherche 2D depuis graines OFF

Pour chaque `n=121..200`, résoudre simultanément :

```text
Re zeta(beta+i*t)=0
Im zeta(beta+i*t)=0
```

à partir des 15 graines pré-enregistrées :

```text
beta in {.51,.55,.60,.70,.90}
delta_t in {-.20,0,+.20}
t0=gamma_n+delta_t
```

Ne jamais contraindre beta vers 1/2.

Pour chaque convergence, vérifier ensuite la racine à >=80 chiffres avec une nouvelle évaluation indépendante.

Classification exacte :

```text
CENTER_ROOT      si |beta-.5| <= 1e-25
OFF_CANDIDATE    si |beta-.5| > 1e-12 et |zeta| <= 1e-30
FAILED_AMBIGUOUS sinon
```

Si un OFF_CANDIDATE apparaît :

1. ne pas le rejeter ;
2. augmenter la précision ;
3. construire un petit contour autour du candidat ;
4. calculer son winding ;
5. vérifier le miroir fonctionnel ;
6. enregistrer le résidu radial individuel `4*(beta-.5)^2`.

## Étape 4 — holdout C : argument-principe par bandes

Domaine :

```text
270 <= t <= 400
```

Deux familles de rectangles :

```text
STRICT_RIGHT : beta in [.5001,.999]
CONTROL      : beta in [.4999,.999]
```

Découper en bandes de hauteur au maximum 10. Ne JAMAIS calculer uniquement un winding global : une bande non nulle ne doit pas pouvoir être annulée par une autre bande.

Pour chaque rectangle :

```text
winding
max adjacent phase increment
min |zeta| on boundary
number of adaptive refinements
```

Précision : >=80 digits.

Critère numérique :

```text
max adjacent phase increment <= pi/4
```

sinon raffiner.

Le CONTROL doit retrouver le nombre de zéros centraux attendu dans la même fenêtre. Ne pas dériver ce nombre du STRICT_RIGHT.

## Étape 5 — recroisement sans somme

Pour chaque éventuel événement OFF détecté par B ou C, produire une fiche individuelle :

```text
beta
gamma
zeta(beta+i gamma)
E_rad
mirror beta
gamma miroir
zeta(mirror)
local winding
```

Le verdict ne dépend pas d'une compensation globale.

## Étape 6 — résultats

Créer :

```text
research/xi_e44_constraint_round_20260826/radial_residue_zerohood_experiment/run_experiment.py
research/xi_e44_constraint_round_20260826/radial_residue_zerohood_experiment/RESULTS.json
research/xi_e44_constraint_round_20260826/radial_residue_zerohood_experiment/REPORT.md
```

Le JSON doit contenir toutes les lignes individuelles ou des fichiers JSONL référencés, pas seulement des statistiques agrégées.

Verdict autorisé :

```text
REFUTED_EXPERIMENTALLY
SUPPORTED_ON_HOLDOUT
INCONCLUSIVE
```

`REFUTED_EXPERIMENTALLY` uniquement si un OFF_CANDIDATE est confirmé indépendamment.

`SUPPORTED_ON_HOLDOUT` uniquement si :

```text
control 1..15 = PASS
A : aucun point off radial n'est zéro
B : aucun OFF_CANDIDATE confirmé
C : tous strict-right windings = 0
C : controls positifs cohérents
aucune frontière ambiguë
```

Même alors :

```text
RIEMANN_HYPOTHESIS_PROVED = false
```

## Étape 7 — APRÈS seulement, hypothèses causales

Après obtention du verdict expérimental, et seulement après, analyser quelle loi locale pourrait expliquer le résultat.

Priorité : comparer, zéro par zéro, le comportement de

```text
A(y,t)
G(y,t)
E_rad=4y
|zeta|
zeta'
phase-speed
```

près des racines centrales et des minima OFF.

Ne pas utiliser H12, un budget global ou une borne RH-equivalente comme explication.

L'objectif post-expérience est d'identifier une relation falsifiable du type :

```text
E_rad>0 -> obstruction locale mesurable -> zeta != 0
```

et non d'écrire directement l'implication universelle comme prémisse.

## Audit final

Retour obligatoire :

```text
HEAD_INITIAL
HEAD_FINAL
CONTROL_REPLAY
HOLDOUT_A_POINTS_TESTED
HOLDOUT_A_ZERO_WITH_ERAD_POSITIVE
HOLDOUT_B_STARTS
HOLDOUT_B_CENTER_ROOTS
HOLDOUT_B_OFF_CANDIDATES
HOLDOUT_B_FAILED
HOLDOUT_C_BANDS
HOLDOUT_C_STRICT_RIGHT_NONZERO_WINDINGS
HOLDOUT_C_CONTROL_COUNT
NUMERIC_PRECISION
MAX_PHASE_INCREMENT
MIN_BOUNDARY_ABS_ZETA
VERDICT
NEXT_CAUSAL_HYPOTHESIS
RIEMANN_HYPOTHESIS_PROVED=false
```

Committer et pousser sur main uniquement après exécution complète et génération des artefacts reproductibles.
