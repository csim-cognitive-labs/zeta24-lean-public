# Tour 10BE — exécution et conclusion bidirectionnelle 10BD ↔ 10BE

## Statut

Expérience numérique uniquement. **Aucune preuve de RH.**

Tour 10BD avait déjà exercé le sens :

```text
zéros cumulés → reconstruction première
```

Tour 10BE exécute ici le sens inverse :

```text
préfixe premier → cinq hauteurs zéro → quatre écarts successifs
```

---

# 1. Source première de l'exécution 10BE

L'environnement d'exécution ne montait pas le census JSON privé du VPS. La liste exacte des premiers a donc été régénérée indépendamment par crible jusqu'à `15 485 863`.

Contrôle :

```text
nombre de premiers = 1 000 000
dernier premier    = 15 485 863
```

Le rung final reproduit les cinq valeurs prime-only déjà publiées par Tour 10T avec un écart maximal de `4.47e-11`, ce qui confirme que l'exécution indépendante utilise la même histoire première pour la précision pertinente ici.

Aucune hauteur zéro n'a été utilisée pendant la récupération. Les cinq références n'ont été introduites qu'après production des résultats pour mesurer les erreurs.

---

# 2. Paramètres 10BE

Fixés avant validation :

```text
sigma  = 0.075
du     = 0.0142
order  = 40
band   = [0,40]
target = 5
```

Rungs :

```text
1 000
10 000
100 000
1 000 000
5 000 000
15 485 863
```

Chaque rung construit les poids de von Mangoldt des premiers et puissances premières `<= Xmax`, forme le signal de la formule explicite de Weil, extrait les fréquences par ESPRIT/matrix-pencil puis les raffine par variable projection.

---

# 3. Résultats agrégés 10BE

| Xmax | max erreur hauteur | MAE hauteur | max erreur écart | MAE écart |
|---:|---:|---:|---:|---:|
| 1 000 | 1.6467e-2 | 6.2462e-3 | 2.9632e-2 | 1.1282e-2 |
| 10 000 | 1.8924e-3 | 9.3735e-4 | 2.7211e-3 | 1.4069e-3 |
| 100 000 | 3.8166e-3 | 1.4519e-3 | 3.1100e-3 | 1.2352e-3 |
| 1 000 000 | 3.7023e-3 | 1.4332e-3 | 6.3468e-3 | 2.4047e-3 |
| 5 000 000 | **6.5404e-4** | **2.4228e-4** | **5.2027e-4** | **2.5334e-4** |
| 15 485 863 | 1.1530e-3 | 3.5345e-4 | 1.6126e-3 | 7.6113e-4 |

Tous les rungs ont fourni au moins cinq candidats véritables ; les cinq plus basses fréquences récupérées restent dans le bon ordre.

Le meilleur rung de cette grille fixe est `Xmax=5 000 000`, pas le rung maximal.

---

# 4. Rung 5 000 000 — meilleur résultat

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

Erreurs absolues des écarts :

```text
3.7076e-5
1.5231e-4
5.2027e-4
3.0371e-4
```

Les écarts sont donc réellement reconstructibles depuis les premiers, mais ils ne sont pas uniformément plus précis que les hauteurs individuelles.

---

# 5. Constat 10BE : la précision n'est pas monotone en Xmax

L'hypothèse naïve :

```text
plus de premiers => meilleure récupération à paramètres fixes
```

est réfutée par cette grille.

Le rung `5M` est meilleur que `15.485863M` sur les erreurs de hauteurs comme sur les écarts.

Cela ne signifie pas que l'information supplémentaire des premiers est nuisible. Cela signifie que le filtre gaussien, la longueur de fenêtre, l'ordre ESPRIT et le raffinement doivent être adaptés conjointement à `Xmax`. Tour 10T avait déjà montré le même principe lorsqu'un mauvais `sigma` faisait échouer le rung 100 avant correction.

---

# 6. Constat 10BE : récupération des écarts

Verdicts :

```text
FIVE_ZERO_HEIGHTS_FROM_PRIMES        = OBSERVÉ SUR TOUS LES RUNGS
FOUR_SUCCESSIVE_GAPS_FROM_PRIMES     = OBSERVÉ SUR TOUS LES RUNGS
EXACT_REAL_RECOVERY                  = NON
ERROR_MONOTONE_WITH_XMAX_FIXED_PARAM = NON
GAPS_ALWAYS_MORE_PRECISE             = NON
```

Les écarts ne doivent donc pas remplacer les hauteurs comme objet primaire sur la seule base de cette expérience. Ils restent cependant un objet dérivé prime-only réel et mesurable.

---

# 7. Rappel Tour 10BD — sens zéros → premiers

Tour 10BD avait montré sur les rungs `200, 1k, 5k, 10k, 20k, 50k` que le cumul des cinq premières paires améliore systématiquement le fond `J0` :

```text
rung 200    : J0 138 exacts → cinq paires 171
rung 1 000  : 517 → 685
rung 5 000  : 1595 → 2173
rung 10 000 : 2769 → 3530
rung 20 000 : 3969 → 5389
rung 50 000 : 7265 → 10067
```

Mais :

```text
chaque paire n'améliore pas chaque métrique à chaque rung ;
l'erreur ±1 observée à 200 ne persiste pas globalement ;
l'ordre canonique n'est pas uniformément optimal parmi les permutations ;
les réparations ne vivent pas dans une seule famille 0/2/4.
```

---

# 8. Conclusion bidirectionnelle

Les deux expériences donnent maintenant un résultat symétrique expérimental :

```text
ZÉROS TRONQUÉS
  ↓
modifient de manière mesurable et globalement corrective
L'HISTOIRE PREMIÈRE TRONQUÉE
```

et :

```text
HISTOIRE PREMIÈRE FINIE
  ↓
permet d'extraire les premières fréquences zéro
  ↓
et leurs écarts successifs
```

Ce qui est confirmé n'est PAS une bijection locale :

```text
zéro i ↔ premier i
```

mais une dépendance spectrale globale dans les deux sens.

La meilleure architecture reste donc :

```text
membre zéro individuel  ↔ ligne complète sur l'histoire première
préfixes ordonnés       ↔ conservation de l'identité marginale
passage zéro            ↔ différence de deux lignes / deux préfixes successifs
```

---

# 9. Conséquence pour le verrou terminal

Les expériences 10BD et 10BE ne fournissent pas encore la loi d'admissibilité qui exclut une paire distincte à même hauteur.

Elles réduisent cependant le problème :

1. le pont global n'est pas seulement théorique : il est numériquement exploitable dans les deux sens ;
2. l'information individuelle peut être conservée par filtration/cumuls plutôt que par total collectif ;
3. les passages successifs sont reconstructibles numériquement comme différences de hauteurs récupérées ;
4. aucune correspondance artificielle `passage ↔ colonne` n'est nécessaire ;
5. le prochain objet formel doit être le pont des **préfixes ordonnés / lignes individuelles**, puis la loi qui contraint leur différence.

Verdict :

```text
BIDIRECTIONAL_NUMERICAL_RECOVERY      = CONFIRMED
LOCAL_ZERO_TO_PRIME_BIJECTION         = NOT SUPPORTED
ZERO_GAPS_RECOVERABLE_FROM_PRIMES     = CONFIRMED NUMERICALLY
EXACT_FINITE_INVERSION                = NOT PROVED
TERMINAL_RH_ADMISSIBILITY_LAW         = STILL OPEN
```
