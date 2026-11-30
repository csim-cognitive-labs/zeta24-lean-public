# TOUR 10AH — PRE-ENREGISTREMENT

```text
STARTING_MAIN_SHA = b13ee51a911c6ed46ec7fe13e230669b6504f1a4
DATE = 2026-08-09
CURRENT_SEMANTIC_STEP = SEM-5
CURRENT_MATHEMATICAL_NODE = MATH-5
STRATEGIC_ACTIVE_LOCK = TERMINAL_FORCE_OF_PROVED_RIGIDITY
RIEMANN_HYPOTHESIS_COMPILED = false
```

Ce document est écrit AVANT tout nouveau calcul. Aucune métrique, aucun seuil et
aucun critère de succès n'est modifié après lecture des résultats.

---

## 1. HYPOTHESES

### R0-H0 — la composition terminale existe déjà dans le corpus

```text
STATEMENT = une composition de théorèmes déjà compilés donne RIGIDITY-0 → ligne critique
EXPERIMENT_REQUIRED = false
METHOD = audit du graphe de théorèmes, courant + historique
```

### R0-H1 — injectivité terminalement discriminante

```text
STATEMENT = ADMISSIBLE S + S préserve RIGIDITY-0 → critical-line(S)
EXPERIMENT_REQUIRED = false (audit de circularité d'abord)
```

### R0-H2 — rigidité grammaticale spécifique à la ligne

```text
STATEMENT = une combinaison compilée d'ordre/transitions/patterns/familles/successions
            est incompatible avec une perturbation hors ligne, mais PAS avec toute
            modification non canonique de la source
EXPERIMENT_REQUIRED = true
```

### R0-H3 — signature finie de la reconstruction source→premiers

```text
STATEMENT = la chaîne source des zéros → premiers reconstruits possède une signature
            finie séparant OFF de ON apparié
EXPERIMENT_REQUIRED = true
```

### R0-H4 — collision d'écarts

```text
STATUS = TERMINAL_CONTROL (jamais promue en route intermédiaire)
```

---

## 2. HYPOTHESE MECANISTE PRE-ENREGISTREE (le cœur du tour)

Le tour doit expliquer **pourquoi 8 configurations de Tour 10K survivaient** et si la
détection observée est `LINE-SPECIFIC` ou seulement `NON-CANONICITY-SPECIFIC`.

Hypothèse mécaniste pré-enregistrée, dite **LOI D'AMPLITUDE** :

> La détectabilité d'une perturbation de la source n'est gouvernée ni par l'ordre, ni
> par les familles, ni par les transitions, mais uniquement par l'amplitude analytique
> que la perturbation injecte dans la reconstruction, à savoir `x^β / (|ρ| · log x)`.

Formule gelée AVANT calcul. La reconstruction utilisée par Tour 10K est

```text
J(x) = J_base(x) − Σ_m Re Ei(ρ_m · log x)
π(x) = Σ_k (μ(k)/k) · J(x^{1/k})
```

Avec `Ei(ρ log x) ~ x^ρ / (ρ log x)`, l'amplitude injectée est

```text
A(x) = Σ_m  x^{β_m} / (|ρ_m| · log x)
```

où la somme porte sur TOUS les membres injectés (quartet hors ligne : 4 membres aux
parties réelles `β, β, 1−β, 1−β` ; contrôle apparié sur la ligne : 4 membres à `0.5`).

Seuil de détection gelé : la reconstruction identifie les événements premiers par
arrondi à l'entier le plus proche, donc une perturbation devient visible lorsque

```text
A(x) ≥ 0.5
```

### 2.1 Prédiction pré-enregistrée P1 (grille Tour 10K)

Pour chacune des 25 configurations d'intrus de Tour 10K, prédire

```text
DETECTED_BEFORE_BASELINE_BREAK = (A(53) ≥ 0.5)
```

`53` est le premier canonique à l'indice de rupture de base (`BASELINE_FIRST_DIFFERENT_INDEX = 16`).

```text
PASS_CRITERION  = la loi d'amplitude reproduit ≥ 22 / 25 des issues observées
FAIL_CRITERION  = < 22 / 25
```

Si PASS : la détection de Tour 10K est expliquée intégralement par une amplitude
analytique, sans aucun contenu grammatical → la détection est
`NON-CANONICITY-SPECIFIC` modulée par `β`, et non une rigidité.

### 2.2 Prédiction pré-enregistrée P2 (spécificité de ligne)

```text
LINE_SPECIFIC_DISCRIMINATION (LSD) sur les comparaisons appariées de Tour 10L
LSD(d) = ( #{OFF rompt plus tôt que ON} − #{ON rompt plus tôt que OFF} ) / n(d)
```

où `d = |β − 1/2|` et où les paires ON/OFF de Tour 10L sont appariées en :
nombre de membres (4), hauteurs, multiplicités, symétrie de conjugaison ; seule la
partie réelle diffère.

```text
RIGIDITY_PASS_CRITERION  = LSD(d) > 0 pour TOUT d > 0, y compris les plus petits
RIGIDITY_FAIL_CRITERION  = LSD(d) = 0 sur un intervalle [0, d0] avec d0 > 0
```

Justification du critère : une véritable rigidité de ligne critique est un fait EXACT
(`off_critical_line_gives_zero_constellation_gap` produit un écart exactement nul dès
que `β ≠ 1/2`, sans seuil). Une détection qui s'annule sur tout un intervalle autour de
`1/2` est donc une mesure de magnitude, pas une rigidité.

---

## 3. DONNEES ET DOMAINES EXACTS

```text
STAGE_0 = réanalyse des expériences existantes (10K, 10L, extension 100 zéros)
```

```text
ZERO_SET_5   = 5 zéros (baseline historique Tour 10K)
ZERO_SET_100 = validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json, K=100, CERTIFIED
```

`K = 100` est le plus grand manifeste certifié du dépôt. Aucun « vrai zéro »
supplémentaire ne sera fabriqué.

### 3.1 DOMAINE EXACT EVALUABLE — déclaration obligatoire

```text
EXACT_EVALUABLE_DOMAIN (5 zéros)   = x ≤ 53    (indice premier 16)
EXACT_EVALUABLE_DOMAIN (100 zéros) = x ≤ 211   (indice premier 47)
```

```text
WHY = la reconstruction depuis un nombre FINI de zéros cesse d'identifier exactement
      les événements premiers au-delà de ce point ; la troncature de la somme sur les
      zéros, et non la précision numérique, est la limite.
```

Conséquence pré-enregistrée et acceptée avant calcul :

```text
STAGE_1 (10_000 premiers)   = NOT_EXECUTABLE pour les observables de reconstruction
STAGE_2 (100_000 premiers)  = NOT_EXECUTABLE pour les observables de reconstruction
STAGE_3 (1_000_000 holdout) = NOT_EXECUTABLE pour les observables de reconstruction
```

Il est explicitement interdit à ce tour de prétendre un domaine exact de 10k/100k/1M
pour une observable définie par une reconstruction à 5 ou 100 zéros. Aucun holdout ne
sera lu, donc aucun holdout ne pourra être utilisé pour réviser une hypothèse.

---

## 4. PERTURBATIONS ET CONTROLES APPARIES

Déjà présents dans le corpus expérimental et réutilisés tels quels :

```text
OFF (Tour 10L)  = quartet (β, γ), (1−β, γ), (β, −γ), (1−β, −γ),  β ≠ 1/2
ON  (Tour 10L)  = quartet (0.5, γ) ×2, (0.5, −γ) ×2
```

Appariement vérifié dans le code source de l'expérience (`comparable()`) :

```text
SAME_MEMBER_COUNT           = 4 = 4
SAME_HEIGHTS                = oui
SAME_MULTIPLICITY_MASS      = oui
SAME_CONJUGATION_STRUCTURE  = oui
ONLY_REAL_PART_DIFFERS      = oui
```

Grille de distance : `|β − 1/2| ∈ {0.01, 0.02, 0.03, 0.04, 0.05, 0.075, 0.10, 0.125,
0.15, 0.20, 0.25, 0.30, 0.35, 0.40, 0.45, 0.49}`.

---

## 5. METRIQUES GELEES

Seuls des objets réellement définis dans le corpus sont mesurés :

```text
FIRST_BREAK_INDEX                      (premiere_difference_*)
GAP_BREAK                              (ecart_*)
TRANSITION_BREAK                       (transition_*)
FAMILY_BREAK                           (famille_*)
ORDER_BREAK                            (ordre_*)
SOURCE_TO_PRIME_RECONSTRUCTION_BREAK   (premiere_difference_grammaire_complete)
LINE_SPECIFIC_DISCRIMINATION           (§2.2)
AMPLITUDE_LAW_AGREEMENT                (§2.1)
```

Observables explicitement NON mesurées : `densite_globale` (non retrouvable depuis les
objets existants, déjà documenté), et tout descripteur terminal (`zeroMemberState`),
dont l'usage comme détecteur est interdit par l'autorité sémantique §9.3.

---

## 6. CONTRAINTES

```text
DETERMINISTIC = true
RANDOMNESS = false
STATISTICAL_INFERENCE = false
REAL_PRIME_DATA = true
REPRODUCIBLE = true
QUANTIFIED = true
EXPERIMENT_IS_PROOF_PREMISE = false
SYNTHETIC_INTRUDER_IS_REAL_ZERO = false
RESOURCE_LIMIT = réanalyse pure, aucun recalcul lourd, < 60 s CPU
```

---

## 7. CE QUE L'EXPERIENCE NE PEUT PAS FAIRE

Elle ne prouve pas RH, ne réfute pas RH, et ne devient jamais une prémisse Lean. Elle
classe la qualité des rigidités candidates et sélectionne la cible de formalisation.
