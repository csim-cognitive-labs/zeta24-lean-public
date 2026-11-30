# Tour 10BE — intervalle premier → cinq zéros → quatre écarts

## 1. Statut final

**Expérience numérique exécutée. Aucune preuve de RH.**

Objet :

```text
premiers p <= Xmax
→ cinq premières hauteurs gamma_1,...,gamma_5
→ quatre écarts successifs delta_i = gamma_(i+1)-gamma_i.
```

La récupération est prime-only ; les références zéro ne sont utilisées qu'après récupération pour mesurer l'erreur.

Le protocole préenregistré est `PREREGISTRATION.md`. Les détails complets d'exécution et la synthèse avec Tour 10BD sont dans `EXECUTION_REPORT.md`.

---

## 2. Méthode

Moteur Tour 10T : formule explicite de Weil avec test gaussien, poids de von Mangoldt construits depuis les premiers et puissances premières, extraction ESPRIT/matrix-pencil, puis raffinement variable-projection.

Paramètres fixes :

```text
sigma = 0.075
du = 0.0142
order = 40
band = [0,40]
target = 5
```

Rungs exécutés :

```text
Xmax = 1 000
        10 000
       100 000
     1 000 000
     5 000 000
    15 485 863
```

L'environnement d'exécution ne montait pas le census privé du VPS ; les `1 000 000` premiers jusqu'à `15 485 863` ont donc été régénérés indépendamment par crible exact. Le rung final reproduit les cinq sorties prime-only historiques de Tour 10T avec un écart maximal inférieur à `4.5e-11`.

---

## 3. Résultats agrégés

| Xmax | max erreur hauteur | MAE hauteur | max erreur écart | MAE écart |
|---:|---:|---:|---:|---:|
| 1 000 | 1.6467e-2 | 6.2462e-3 | 2.9632e-2 | 1.1282e-2 |
| 10 000 | 1.8924e-3 | 9.3735e-4 | 2.7211e-3 | 1.4069e-3 |
| 100 000 | 3.8166e-3 | 1.4519e-3 | 3.1100e-3 | 1.2352e-3 |
| 1 000 000 | 3.7023e-3 | 1.4332e-3 | 6.3468e-3 | 2.4047e-3 |
| 5 000 000 | **6.5404e-4** | **2.4228e-4** | **5.2027e-4** | **2.5334e-4** |
| 15 485 863 | 1.1530e-3 | 3.5345e-4 | 1.6126e-3 | 7.6113e-4 |

Tous les rungs produisent au moins cinq candidats véritables, et les cinq plus basses fréquences récupérées restent dans le bon ordre.

Artefacts :

```text
results/RUNG_SUMMARY_VALIDATED.csv
results/HEIGHTS_VALIDATED.csv
results/GAPS_VALIDATED.csv
```

---

## 4. Meilleur rung testé : Xmax = 5 000 000

Hauteurs récupérées :

```text
14.1347056953736
21.0220572683852
25.0110275168366
30.4245257971993
32.9344075517839
```

Erreurs absolues :

```text
1.9446e-5
1.7630e-5
1.6994e-4
3.5033e-4
6.5404e-4
```

Écarts récupérés :

```text
6.88735157301162
3.98897024845140
5.41349828036264
2.50988175458464
```

Erreurs absolues :

```text
3.7076e-5
1.5231e-4
5.2027e-4
3.0371e-4
```

---

## 5. Constats

### C1 — cinq hauteurs récupérables depuis les premiers

```text
FIVE_ZERO_HEIGHTS_FROM_PRIMES = CONFIRMÉ NUMÉRIQUEMENT
```

Le phénomène est présent dès le rung `Xmax=1000`, avec une précision faible pour les derniers rangs, puis devient beaucoup plus précis sur certains rungs plus larges.

### C2 — quatre écarts récupérables depuis les premiers

```text
FOUR_SUCCESSIVE_GAPS_FROM_PRIMES = CONFIRMÉ NUMÉRIQUEMENT
```

Les écarts sont calculés directement dans l'ordre récupéré ; aucune permutation a posteriori n'est utilisée.

### C3 — les écarts ne sont pas uniformément plus précis

Certains bénéficient d'une cancellation d'erreur, d'autres non.

```text
GAPS_UNIFORMLY_MORE_PRECISE_THAN_HEIGHTS = FAUX SUR CETTE EXPÉRIENCE
```

### C4 — plus de premiers n'améliore pas automatiquement à paramètres fixes

Le meilleur rung est `5M`, pas `15.485863M`.

```text
ERROR_MONOTONE_WITH_XMAX_FIXED_PARAMETERS = FAUX
```

Cela mesure les limites de l'estimateur à paramètres fixes, pas une perte d'information mathématique lorsque `Xmax` augmente.

### C5 — aucune égalité exacte réelle n'est prouvée

```text
EXACT_REAL_RECOVERY = NON
```

Une inversion exacte nécessiterait un théorème, pas une tolérance numérique.

---

## 6. Conclusion avec Tour 10BD

Les deux sens sont maintenant exercés :

```text
Tour 10BD : zéros tronqués → reconstruction première améliorée
Tour 10BE : histoire première finie → hauteurs zéro + écarts successifs
```

Le résultat expérimental soutient une **dépendance spectrale globale bidirectionnelle**, pas une bijection locale `zéro i ↔ premier i`.

La structure pertinente pour la suite reste :

```text
membre zéro → ligne complète sur l'histoire première
préfixes ordonnés → conservation de l'identité marginale
passage entre membres voisins → différence de lignes / préfixes successifs
```

Le verrou restant est formel : construire le pont des préfixes/lignes individuelles, puis trouver la loi d'admissibilité qui exclut une paire distincte à même hauteur.

---

## 7. Verdict final

```text
NEW_XMAX_LADDER_EXECUTED             = true
FIVE_HEIGHTS_RECOVERED               = true
FOUR_GAPS_RECOVERED                  = true
BIDIRECTIONAL_NUMERICAL_RECOVERY     = true
LOCAL_ZERO_TO_PRIME_BIJECTION        = false / non soutenue
EXACT_FINITE_INVERSION_PROVED        = false
TERMINAL_RH_ADMISSIBILITY_LAW        = open
RH_PROVED                            = false
```
