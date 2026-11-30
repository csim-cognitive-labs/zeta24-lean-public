# Tour 10K - Correspondance exacte sous intrusion symetrique

Ce pre-enregistrement est fixe avant le calcul experimental.

## Proposition unique

Tester uniquement s'il existe au moins un ensemble symetrique fabrique pre-enregistre qui, ajoute aux cinq vrais zeros et a leurs conjugues, provoque une premiere difference dans la structure retrouvee avant la premiere difference deja produite par les cinq zeros seuls.

Cette proposition porte sur la detectabilite technique d'un intrus fabrique. Elle ne porte pas sur un veritable zero non trivial hors de la droite critique.

## Zeros utilises

Les cinq hauteurs positives fournies sont :

```text
14.134725
21.022040
25.010858
30.424876
32.935062
```

Leurs conjugues sont inclus.

## Precision

```text
MPMATH_DPS_INITIAL = 80
MPMATH_DPS_CONTROL = 160
```

## Domaine de recherche

```text
SEARCH_X_MAX = 1024
```

Le census existant d'un million de premiers et son champ `successive_gaps` sont reutilises, sans regeneration et sans parcours complet.

## Grille complete des intrus

```text
beta in {0.50, 0.55, 0.60, 0.75, 0.90}
gamma in {14.134725, 21.022040, 32.935062, 100, 1000}
```

Pour `beta = 0.50`, l'ensemble ajoute est :

```text
1/2 + i gamma
1/2 - i gamma
```

Pour `beta != 0.50`, l'ensemble ajoute est :

```text
beta + i gamma
beta - i gamma
1-beta + i gamma
1-beta - i gamma
```

Le controle nul ajoute `CONTROL_ZERO_AMPLITUDE`.

## Structures

Longueurs de patterns :

```text
2, 3, 4, 5, 6, 8
```

Les transitions, patterns, familles et ordres sont derives par les constructeurs existants deja utilises pour les transitions modulo 6 et les successions ordonnees d'ecarts. Aucune nouvelle famille, aucun nouveau pattern, aucune nouvelle grammaire et aucune densite interne de famille ne sont crees.

Une longueur depassant le domaine exact est classee :

```text
NOT_EVALUABLE_IN_EXACT_DOMAIN
```

## Critere exact de detection

1. Determiner la premiere difference sans intrus entre les evenements retrouves et les premiers reels.
2. Pour chaque intrus pre-enregistre, recalculer seulement jusqu'a cet indice, ou jusqu'a une difference plus precoce.
3. Une detection technique n'est eligible que si l'intrus non nul provoque une premiere difference strictement avant la rupture sans intrus.
4. Une detection n'est certifiee que si l'indice et la valeur proposee de la premiere difference sont identiques a 80 et 160 chiffres, et si les structures affectees sont enumerees exactement.

## Decisions exclusives

```text
ALL_PREREGISTERED_INTRUDERS_DETECTED
SOME_PREREGISTERED_INTRUDERS_DETECTED
DETECTION_NOT_OBSERVED_IN_EXACT_DOMAIN
NUMERICALLY_UNDECIDABLE
```

## Temps et workers

```text
TOTAL_WALL_CLOCK_LIMIT_SECONDS = 1800
EXPERIMENT_HARD_STOP_SECONDS = 1200
TARGET_EXPERIMENT_SECONDS = 900
RESERVE_SECONDS = 600
MAX_WORKERS = min(8, os.cpu_count() or 1)
CHUNKSIZE = 1
```

Aucun calcul a 10 000, 100 000 ou 1 000 000 premiers n'est lance.
