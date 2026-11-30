# Tour 10BE — expérience inverse : intervalle premier → cinq zéros → quatre écarts

## 1. Statut

Expérience numérique de récupération et de falsification. **Aucune preuve de RH.**

Ce protocole est écrit avant l'exécution des nouveaux rungs. Il réutilise le moteur prime-only certifié du Tour 10T, mais change la question expérimentale : la variable indépendante n'est plus le nombre de zéros injectés dans une reconstruction première ; c'est la quantité d'histoire première fournie au solveur.

---

## 2. Objet de l'expérience

Entrée autorisée pendant la récupération :

```text
la liste canonique des premiers p <= Xmax
+
leurs puissances p^k <= Xmax
+
les fonctions universelles de la formule explicite
```

Entrées interdites pendant la récupération :

```text
manifeste des zéros
valeurs de zeta
fonctions calculant directement les zéros
hauteurs gamma de référence
écarts de référence
initialisation depuis des gamma certifiés
```

Sortie non validée :

```text
gamma_hat_1,...,gamma_hat_5

delta_hat_1 = gamma_hat_2-gamma_hat_1
...
delta_hat_4 = gamma_hat_5-gamma_hat_4
```

La validation contre les vrais zéros intervient uniquement APRES scellement cryptographique des sorties.

---

## 3. But

### H1 — récupération des cinq hauteurs

Un préfixe suffisamment long de l'histoire première permet de récupérer les cinq premières fréquences non triviales dans leur ordre réel, sans donnée zéro injectée.

### H2 — convergence avec l'intervalle premier

Lorsque Xmax augmente, l'erreur des hauteurs récupérées doit globalement diminuer ou se stabiliser à un niveau contrôlé.

### H3 — récupération des écarts

Même si une erreur de phase commune subsiste sur les hauteurs absolues, les quatre différences successives peuvent être plus stables :

```text
delta_i = gamma_(i+1)-gamma_i.
```

Cette hypothèse est testée, jamais supposée.

### H4 — exactitude

Le mot `exact` a deux sens séparés :

1. **exact mathématique** : égalité réelle démontrée — hors de portée d'une expérience numérique finie ;
2. **exact numérique à d décimales** : erreur absolue < 0.5×10^-d — mesurable.

Tour 10BE publie les deux métriques sans les confondre.

---

## 4. Méthode prime-only

Le moteur est celui de Tour 10T : formule explicite de Weil avec fonction test gaussienne.

Pour chaque Xmax :

1. construire les poids de von Mangoldt sur tous les `p^k <= Xmax` ;
2. former le signal zéro côté premiers

```text
O(u) = POLE(u) + ARCH(u) - D(u),
```

où `D(u)` est construit uniquement depuis les premiers et puissances premières ;
3. extraire les fréquences candidates par ESPRIT / matrix-pencil ;
4. filtrer les candidats par amplitude ;
5. raffiner les cinq fréquences par least-squares à projection variable ;
6. trier les cinq fréquences ;
7. calculer les quatre écarts successifs ;
8. écrire les sorties non validées et leur SHA256 ;
9. seulement ensuite, exécuter le validateur séparé.

Paramètres de récupération R=5 hérités du rung correctif 10T préenregistré :

```text
sigma = 0.075
du = 0.0142
ESPRIT order = 40
band = [0,40]
target = 5
```

Ils ne sont pas ajustés à partir des vrais zéros.

---

## 5. Rungs d'intervalle premier

Préfixes emboîtés :

```text
Xmax = 1 000
Xmax = 10 000
Xmax = 100 000
Xmax = 1 000 000
Xmax = 5 000 000
Xmax = 15 485 863
```

Le dernier rung correspond au millionième premier du census canonique déjà utilisé par Tour 10T.

Un rung est conservé même s'il échoue à trouver cinq candidats : aucune fréquence artificielle, aucun padding et aucune substitution ne sont autorisés.

---

## 6. Mesures

Pour chaque rung :

### Hauteurs

```text
nombre de candidats réels trouvés
nombre des cinq rangs récupérés
erreur absolue par rang
max / médiane / RMS des erreurs
nombre de décimales exactes par rang
```

### Ecarts

```text
delta_hat_i
abs(delta_hat_i-delta_i)
max / médiane / RMS des erreurs de gap
nombre de décimales exactes par gap
```

### Convergence

Pour chaque rang et chaque gap :

```text
|erreur(Xmax suivant)| <= |erreur(Xmax précédent)| ?
```

La monotonie stricte n'est pas exigée ; elle est mesurée et peut être réfutée.

---

## 7. Contrôles

### C0 — anti-fuite

Le script de récupération ne contient aucun littéral des cinq hauteurs, n'ouvre aucun manifeste zéro et n'appelle aucune fonction zeta/zetazero.

### C1 — prime powers

Le calcul principal utilise les puissances premières. Un contrôle optionnel `--drop-prime-powers` mesure la dégradation si elles sont supprimées, comme Tour 10T.

### C2 — scellement

Le validateur refuse toute sortie dont le SHA256 diffère du seal produit avant accès au manifeste.

### C3 — ordre

Validation par rang uniquement. Pas de permutation a posteriori pour améliorer les erreurs.

### C4 — valeurs vs écarts

Une bonne récupération des écarts ne peut jamais être présentée comme une récupération exacte des hauteurs absolues.

---

## 8. Baseline déjà connue avant le nouveau run

Le rung correctif R5 de Tour 10T sur `Xmax=15 485 863` a produit, sans manifeste :

```text
14.1347555697
21.0220208344
25.0109630223
30.4237230829
32.9355211102
```

Ce baseline est importé comme contrôle de reproduction, pas comme initialisation des nouveaux rungs.

Les écarts dérivés de ce baseline sont :

```text
6.8872652647
3.9889421879
5.4127600606
2.5117980273
```

Ils seront validés uniquement dans le script de validation.

---

## 9. Critères de conclusion

### `FIVE_HEIGHTS_RECOVERED`

Les cinq rangs sont présents et restent dans l'ordre sans padding.

### `HEIGHTS_NUMERICALLY_EXACT_d`

Les cinq erreurs de hauteur sont toutes < `0.5×10^-d`.

### `FOUR_GAPS_RECOVERED`

Les cinq hauteurs sont présentes, donc quatre écarts ordonnés sont calculables.

### `GAPS_NUMERICALLY_EXACT_d`

Les quatre erreurs de gap sont toutes < `0.5×10^-d`.

### `EXACT_REAL_RECOVERY_PROVED`

Toujours `false` pour cette expérience finie. Une égalité réelle exacte demanderait un théorème, pas une tolérance numérique.

---

## 10. Question terminale de Tour 10BE

```text
A mesure que l'intervalle premier augmente,
les cinq hauteurs et/ou les quatre écarts convergent-ils
vers les valeurs certifiées avec une précision systématiquement croissante ?
```

Si les écarts convergent nettement plus vite que les hauteurs, ils deviennent un candidat prioritaire pour le pont ordonné. Sinon, la stratégie conserve les lignes/fréquences individuelles plutôt que de privilégier les gaps par hypothèse.
