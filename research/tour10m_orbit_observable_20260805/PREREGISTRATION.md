# Tour 10M — pré-enregistrement : observable canonique d'orbite

AUTORITÉ SÉMANTIQUE LUE = true
PREFLIGHT P1–P12 = PASS

## 1. Objets mathématiques exacts étudiés

- l'histoire canonique des nombres premiers sur son domaine exact retrouvé ;
- les orbites de réflexion des zéros non triviaux : une orbite fixe a un membre, situé sur la
  ligne critique ; une orbite à deux membres réunit un membre hors de la ligne critique et son
  réfléchi, à la même hauteur ;
- la contribution d'une orbite sur une transition première : la somme exacte des contributions
  successives de tous ses membres.

## 2. Acquis consommés

- les cent vrais zéros certifiés ;
- le domaine exact retrouvé, 47 positions ;
- une orbite est fixe si et seulement si son membre est sur la ligne critique ;
- une orbite hors ligne possède une transition où ses deux contributions internes diffèrent.

## 3. Unique proposition locale examinée

Existe-t-il une différence exacte, stable et canonique entre les contributions d'orbite des
orbites fixes des vrais zéros et celles des paires réfléchies hors ligne fabriquées comme
contrôles négatifs ?

## 4. Domaine exact retrouvé sans perturbation

Les 47 transitions du domaine exact. Aucune position au-delà ne peut décider.

## 5. Modification expérimentale pré-enregistrée

Les paires hors ligne sont fabriquées exclusivement comme contrôles négatifs, placées à la
hauteur exacte de l'orbite fixe qu'elles remplacent, aux éloignements 0.25, 0.40 et 0.49.

## 6. Première différence exacte recherchée

Un prédicat sépare s'il prend une valeur unique sur toutes les orbites fixes, une valeur unique
sur toutes les paires fabriquées, et que ces deux valeurs diffèrent. Aucune exception tolérée.

Seuls des prédicats sans aucun paramètre libre sont testés, afin de n'inventer aucune
fonctionnelle arbitraire :

```text
est_nul, est_reel, est_imaginaire_pur,
partie_reelle_positive, partie_imaginaire_positive
```

Aucun score, aucune corrélation, aucun pourcentage, aucun seuil ajustable.

## 7. Conclusions autorisées et interdites

Autorisées :

```text
A. un observable canonique exact et stable existe ;
B. plusieurs observables restent possibles ;
C. aucun observable canonique exact avec les prédicats testés.
```

Interdites : inventer une fonctionnelle non symétrique arbitraire ; conclure une impossibilité
générale ; conclure sur tous les zéros ; décider depuis une position au-delà du domaine exact.

## 8. Plafond de temps et ressources

```text
WALL_CLOCK_LIMIT_SECONDS = 1800
EXPERIMENT_HARD_STOP_SECONDS = 1200
MAX_WORKERS = 1
```

## 9. Validations

Manifeste certifié vérifié ; deux précisions indépendantes (80 et 160) ; stabilité exigée aux
deux précisions ; contrôles négatifs à trois éloignements.

## 10. Rapport

Uniquement sur la proposition locale du paragraphe 3.
