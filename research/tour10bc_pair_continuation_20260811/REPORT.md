# Tour 10BC — continuation au-delà du premier désaccord

## Statut

Expérience numérique de fidélité uniquement. **Aucune preuve de RH.**

Cette expérience corrige deux défauts de lecture du dossier historique `five_zero_local_to_global_order_experiment_20260801` :

1. `exact_initial_prime_event_prefix` s'arrête au premier désaccord et masque les retours exacts ultérieurs ;
2. une configuration dite `isolated_conjugate_pair` conserve toujours le fond sans zéros `J0(x)`, donc elle ne mesure pas « ce que la paire produit seule ».

## Objet numérique exact du script historique

Pour les ordinées positives fournies, le script calcule

```text
J_trunc(x)
 = J0(x)
 - Σ_j 2 Re(Ei((1/2 + i gamma_j) log x)),
```

avec

```text
J0(x)
 = Ei(log x) - log 2
 + integral_x^∞ dt / (t (t^2-1) log t).
```

Une ordonnée positive représente donc une **paire conjuguée** et non un zéro complexe seul.

Puis :

```text
pi_trunc(x)
 = Σ_{k≤floor(log_2 x)} mu(k)/k * J_trunc(x^(1/k)).
```

Enfin le détecteur historique évalue `pi_trunc(n+0.5)`, l'arrondit, et enregistre un événement lorsque le comptage arrondi augmente.

Donc une paire n'est pas associée à un premier unique : sa contribution est une fonction de `x` et agit sur toute la trajectoire du comptage.

## Défaut exact du résumé historique

`event_rows` calcule réellement toutes les prédictions jusqu'à `event_max` (200 par défaut). Mais `configuration_metric` ne conserve pour les configurations isolées/cumulatives que :

```text
longueur du préfixe exact initial
premier événement inexact
RMSE sur quelques bornes
```

Les événements après le premier désaccord sont calculés puis jetés. Seule la trajectoire de la constellation complète est écrite dans `predicted_events.csv`.

## Rung 200 — reproduction avec ordinées haute précision

Les cinq ordinées haute précision du programme ont été injectées dans le même détecteur. Jusqu'à `x=200`, aucune position d'événement ne change par rapport aux ordinées historiques tronquées à six décimales. La limitation à six décimales n'explique donc pas les premiers désaccords sur ce rung ; elle doit néanmoins être supprimée pour les extensions de domaine.

### Contrôle J0 sans aucun zéro

Le fond `J0` seul retrouve déjà :

```text
préfixe exact initial = 4
matches exacts de rang = 11 sur 46 vrais premiers ≤ 200
comptage arrondi exact = 138 sur 199 entiers x=2..200
|erreur du comptage arrondi| ≤ 1 = 197 sur 199
```

Il est donc interdit d'attribuer tout le préfixe d'une configuration isolée à la paire sélectionnée.

### Paires isolées — trajectoire complète

```text
configuration   préfixe exact   matches exacts totaux   exacts APRÈS 1er échec
pair 1                 8                 15                       7
pair 2                 4                 13                       9
pair 3                 7                 15                       8
pair 4                 7                 11                       4
pair 5                 4                 11                       7
```

Exemple pair 1 :

```text
2,3,5,7,11,13,17,19 exacts
24 au lieu de 23
28 au lieu de 29
31 exact
37 exact
41 exact
44 au lieu de 43
47 exact
...
```

Le premier échec ne marque donc pas une perte définitive d'alignement.

### Erreur du COMPTAGE arrondi sur tous les entiers 2..200

```text
pair 1 : 145 exacts ; erreurs restantes = 27×(-1), 27×(+1) ; max |err|=1
pair 2 : 140 exacts ; erreurs restantes = 30×(-1), 29×(+1) ; max |err|=1
pair 3 : 143 exacts ; + one -2 ; max |err|=2
pair 4 : 139 exacts ; + one -2 ; max |err|=2
pair 5 : 139 exacts ; erreurs restantes = 29×(-1), 31×(+1) ; max |err|=1
```

Pour la constellation cumulative de cinq paires :

```text
171 / 199 entiers : comptage arrondi exactement correct
13 erreurs = -1
15 erreurs = +1
max |erreur| = 1
```

L'intuition « l'erreur restante est essentiellement ±1 » est donc **confirmée pour le comptage arrondi** sur ce rung. Elle est moins vraie si l'on compare naïvement les positions d'événements par rang, car un événement en avance/retard peut décaler temporairement les rangs.

### Progression cumulative 1..5 paires

Nombre de points `x∈[2,200]` où le comptage arrondi est exactement `pi(x)` :

```text
1 paire : 145 / 199
2 paires: 156 / 199
3 paires: 161 / 199
4 paires: 163 / 199
5 paires: 171 / 199
```

Sur cette métrique, l'amélioration est monotone sur 1..5, contrairement au seul RMSE historique.

## Conclusion expérimentale

```text
FIRST_MISMATCH_SHOULD_TERMINATE_ANALYSIS = false
INITIAL_PREFIX_IS_SUFFICIENT_METRIC       = false
POST_MISMATCH_RESYNCHRONIZATION           = observed
COUNT_ERROR_MAINLY_PLUS_MINUS_ONE         = supported on x≤200
ZERO_FREE_J0_CONTROL_REQUIRED             = true
ONE_PAIR_TO_ONE_PRIME                     = false
RH_PROVED                                 = false
```

La suite correcte est de continuer par rungs croissants en publiant **toute** la trajectoire et en contrôlant séparément :

- `J0` sans zéro ;
- chaque paire isolée ;
- cumuls 1..K ;
- précision des ordinées ;
- erreur du comptage à chaque entier ;
- positions d'événements sans arrêt au premier mismatch ;
- retour éventuel à l'alignement après un mismatch ;
- grammaire des événements proposés sans l'utiliser pour corriger a posteriori les résultats.

Le harness `run_experiment.py` de ce dossier produit ces sorties complètes et accepte `--event-max` pour les rungs suivants.
