# Tour 10BD — contribution marginale ordonnée des paires zéro

## 1. Statut

**Expérience numérique de sélection/falsification. Aucune preuve de RH.**

Cette expérience prolonge Tour 10BC. Elle ne s'arrête jamais au premier désaccord et ne traite jamais une paire zéro comme si elle déterminait un premier unique.

---

# 2. Objet de l'expérience

L'objet numérique est exactement la reconstruction tronquée utilisée historiquement :

```text
J_K(x)
 = J0(x)
 - Σ_{j=1..K} 2 Re(Ei((1/2+iγ_j) log x)),
```

avec les cinq premières ordinées positives du programme, prises dans l'ordre canonique de hauteur, et avec :

```text
J0(x)
 = Ei(log x) - log 2
 + integral_x^∞ dt / (t(t²-1)log t).
```

Le comptage est obtenu par inversion de Möbius :

```text
pi_K(x)
 = Σ_{m≤floor(log_2 x)} mu(m)/m · J_K(x^(1/m)).
```

Le détecteur historique est conservé : on évalue `pi_K(n+0.5)` et on arrondit.

L'objet principal de Tour 10BD n'est plus `pi_K` seul, mais le **passage marginal** :

```text
K-1 paires  →  K paires
```

pour chaque nouvelle paire ajoutée.

On mesure donc simultanément :

```text
e_K(n) = round(pi_K(n+0.5)) - pi(n)

réparation : e_(K-1)(n) ≠ 0 et e_K(n) = 0
dégradation: e_(K-1)(n) = 0 et e_K(n) ≠ 0
```

et la trajectoire complète des événements premiers déduits du comptage arrondi.

---

# 3. But

Quatre hypothèses sont testées séparément.

### H1 — contribution marginale réelle

Chaque nouvelle paire ne doit pas seulement changer la somme : elle doit apporter une correction mesurable à la reconstruction de l'histoire première.

### H2 — amélioration cumulative

La constellation cumulative `1..K` doit, au moins statistiquement, se rapprocher de l'histoire première lorsque `K` augmente.

### H3 — rôle de l'ordre canonique

Si l'ordre des hauteurs porte déjà une rigidité visible dans cette reconstruction tronquée, alors l'ordre canonique `1-2-3-4-5` devrait être sensiblement meilleur que les permutations artificielles des mêmes cinq paires.

### H4 — persistance de l'erreur ±1

Le phénomène Tour 10BC :

```text
x≤200, cinq paires : e_5(x) ∈ {-1,0,+1}
```

doit être prolongé pour déterminer s'il s'agit d'une structure ou seulement d'un effet local de la troncature.

Un contrôle grammatical supplémentaire classe les **nouveaux rangs d'événements redevenus exacts** par famille première `0/2/4`.

---

# 4. Méthode

## 4.1 Données zéro

Les cinq ordinées haute précision sont :

```text
14.134725141734693790457251983562470270784257115699
21.022039638771554992628479593896902777334340524903
25.010857580145688763213790992562821818659549672558
30.424876125859513210311897530584091320181560023715
32.935061587739189690662368964074903488812715603517
```

Chaque ordonnée représente la **paire conjuguée** par `2 Re(...)` ; aucun zéro complexe isolé n'est testé.

## 4.2 Contrôle J0

`K=0` est toujours calculé. Toute amélioration de `K≥1` est donc comparée au fond sans zéro `J0`, jamais attribuée abusivement à une paire.

## 4.3 Rungs

```text
200
1 000
5 000
10 000
20 000
50 000
```

Pour chaque rung, tous les entiers `n=2..rung` sont évalués.

## 4.4 Mesures marginales

Pour chaque ajout `K-1→K` :

```text
nombre de comptages exactement corrects avant/après ;
réparations vers exact ;
dégradations depuis exact ;
gain net exact ;
erreur absolue moyenne avant/après ;
nombre de points où |erreur| diminue/augmente ;
rangs d'événements exacts gagnés/perdus ;
famille 0/2/4 des rangs gagnés.
```

## 4.5 Contrôle d'ordre

Les cinq contributions sont additives. Le résultat final `K=5` est donc identique pour toute permutation ; seule la **trajectoire cumulative** change.

Les `5! = 120` permutations sont testées. Pour chaque ordre on calcule :

```text
score = exact(K=1)+exact(K=2)+...+exact(K=5).
```

On mesure le rang de l'ordre canonique `1-2-3-4-5` parmi les 120.

Ce contrôle ne modifie pas les zéros ; il modifie uniquement l'ordre artificiel dans lequel leurs contributions sont révélées.

## 4.6 Moteur numérique et contrôle de précision

Pour rendre le rung 50 000 praticable, l'intégrale de correction de `J0` est évaluée par l'identité, valable pour `x>1` :

```text
1 / (t(t²-1)) = Σ_{m≥1} t^(-2m-1)
```

qui donne :

```text
integral_x^∞ dt/(t(t²-1)log t)
 = Σ_{m≥1} E1(2m log x).
```

Le moteur accéléré utilise `scipy.special.expi/exp1` en double précision.

Contrôles :

```text
reproduction exacte des décisions d'arrondi de Tour 10BC sur le rung 200 ;
6 points les plus proches d'une frontière d'arrondi revérifiés à 60 décimales ;
écart double/60dps maximal observé = 1.31e-12 ;
changement de décision d'arrondi = 0/6.
```

Les points détaillés sont dans `NUMERIC_STABILITY_CHECKS.csv`.

---

# 5. Constats

## 5.1 Les cinq paires améliorent J0 à tous les rungs testés

| rung | J0 exact | 5 paires exact | J0 erreur abs. moyenne | 5 paires erreur abs. moyenne |
|---:|---:|---:|---:|---:|
| 200 | 138/199 | **171/199** | 0.3166 | **0.1407** |
| 1 000 | 517/999 | **685/999** | 0.5215 | **0.3183** |
| 5 000 | 1595/4999 | **2173/4999** | 1.0322 | **0.7071** |
| 10 000 | 2769/9999 | **3530/9999** | 1.2911 | **0.9447** |
| 20 000 | 3969/19999 | **5389/19999** | 1.8846 | **1.3376** |
| 50 000 | 7265/49999 | **10067/49999** | 2.5747 | **1.8333** |

Donc :

```text
H2_GLOBAL = CONFIRMÉE SUR LES SIX RUNGS
```

Cela ne signifie pas que chaque ajout individuel améliore chaque métrique à chaque rung.

---

## 5.2 La contribution marginale est réellement mesurable

Exemple au rung `50 000` :

```text
ajout paire 1 : 5789 réparations / 5211 dégradations → net +578 exacts
ajout paire 2 : 5204 réparations / 4891 dégradations → net +313
ajout paire 3 : 4779 réparations / 4478 dégradations → net +301
ajout paire 4 : 5154 réparations / 4020 dégradations → net +1134
ajout paire 5 : 4976 réparations / 4500 dégradations → net +476
```

L'erreur absolue moyenne diminue à chacun de ces cinq ajouts au rung 50 000 :

```text
2.57465
→ 2.32253
→ 2.19080
→ 2.06834
→ 1.90300
→ 1.83332.
```

Donc la paire ajoutée ne produit pas « son premier » : elle modifie des milliers de positions de la trajectoire et son effet marginal peut être mesuré exactement par différence entre deux cumuls.

```text
H1 = CONFIRMÉE COMME OBJET NUMÉRIQUE
```

---

## 5.3 Mais l'amélioration n'est pas monotone à chaque sous-rung

Contre-exemples importants :

```text
rung 1 000 :
  K=3 → 670 points exacts
  K=4 → 647
  net = -23

rung 5 000 :
  K=3 → 2055
  K=4 → 2050
  net = -5
```

Au rung `10 000`, l'ajout de la paire 4 augmente le nombre de comptages exacts (`3342→3422`) mais dégrade très légèrement l'erreur absolue moyenne (`0.97010→0.97430`).

Donc :

```text
CHAQUE_PAIR_AMÉLIORE_TOUT_PARTOUT = FAUX
```

La bonne notion est marginale et multi-métrique, pas une monotonie naïve.

---

## 5.4 L'erreur ±1 de Tour 10BC est locale

Maximum de `|e_5(x)|` avec cinq paires :

```text
rung 200    : 1
rung 1 000  : 2
rung 5 000  : 3
rung 10 000 : 6
rung 20 000 : 9
rung 50 000 : 9
```

Donc :

```text
H4 = RÉFUTÉE COMME LOI GLOBALE DE LA TRONCATURE À CINQ PAIRES
```

La propriété `±1` observée jusqu'à 200 était réelle sur ce rung, mais ne doit pas être promue en invariant.

La dérive est cohérente avec le fait que cinq paires seulement sont conservées alors que la formule complète utilise toute la source zéro.

---

## 5.5 L'ordre canonique n'est pas uniformément optimal

Rang de l'ordre `1-2-3-4-5` parmi les 120 permutations, score cumulatif :

```text
rung 200    :  7 / 120
rung 1 000  :  5 / 120
rung 5 000  :  8 / 120
rung 10 000 :  1 / 120
rung 20 000 : 29 / 120
rung 50 000 : 54 / 120
```

Au rung `10 000`, l'ordre canonique est effectivement le meilleur des 120.

Mais cette supériorité ne persiste pas : au rung `50 000`, il n'est que 54e.

De plus, beaucoup de permutations améliorent strictement le nombre de points exacts à chaque ajout :

```text
200    : 62 / 120
1 000  : 51 / 120
5 000  : 79 / 120
10 000 : 48 / 120
20 000 : 84 / 120
50 000 : 84 / 120.
```

Donc :

```text
H3 = NON CONFIRMÉE PAR CETTE MÉTRIQUE
```

**Conclusion de portée :** l'ordre canonique des membres reste mathématiquement réel et nécessaire à la filtration, mais la seule qualité de reconstruction tronquée du comptage ne suffit pas à démontrer une rigidité privilégiée de cet ordre.

---

## 5.6 Les réparations ne sont pas confinées à une seule famille grammaticale

Les rangs d'événements redevenus exacts après chaque ajout se répartissent entre familles `0`, `2` et `4`.

Exemple au rung `50 000` :

```text
paire 1 : family0=48, family2=36, family4=28
paire 2 : family0=48, family2=32, family4=33
paire 3 : family0=33, family2=29, family4=28
paire 4 : family0=47, family2=41, family4=35
paire 5 : family0=60, family2=40, family4=30
```

Aucune famille ne porte seule le mécanisme de correction.

```text
SINGLE_FAMILY_CORRECTION_LOCK = NON OBSERVÉ
```

Cela est cohérent avec E031 : une famille locale isolée n'était déjà pas le bon porteur de la relation terminale.

---

# 6. Conclusions

## Conclusion C1 — la bonne unité expérimentale est le cumul différentiel

L'objet qui manquait à l'expérience historique est désormais explicite :

```text
C_{K-1}(x)
→ ajout de la paire K
→ C_K(x)
→ différence marginale observable sur toute l'histoire première.
```

Cette différence conserve l'identité de la paire ajoutée sans lui attribuer artificiellement un premier unique.

## Conclusion C2 — les sommes peuvent être utilisées sans perdre l'individu si tous les préfixes sont conservés

Tour 10BD donne le miroir numérique de l'architecture E032 :

```text
TOTAL FINAL SEUL                    = identité marginale perdue
CUMULS ORDONNÉS C0,C1,...,C5       = contribution marginale récupérable
C_K - C_(K-1)                       = effet de la paire K
```

C'est exactement la raison pour laquelle une filtration par préfixes est plus fidèle qu'une projection collective unique.

## Conclusion C3 — la troncature à cinq paires n'est pas le théorème recherché

La qualité de reconstruction diminue avec le domaine lorsque seules cinq paires sont conservées. Les erreurs `±1` ne restent pas bornées ainsi.

Donc aucune conclusion RH ne peut être tirée de cette reconstruction finie.

## Conclusion C4 — l'ordre ne doit pas être supposé depuis la performance numérique

L'ordre canonique est une donnée réelle de la constellation, mais sa supériorité n'est pas stable dans le score tronqué. Il faut démontrer son rôle depuis la structure mathématique, pas le postuler à partir de cette expérience.

## Conclusion C5 — sous-verrou mathématique rendu plus précis

Le prochain verrou n'est plus :

```text
quel premier correspond à quel zéro ?
```

ni :

```text
quelle famille locale reconnaît l'intrus ?
```

Il devient :

> **peut-on construire dans Lean, depuis la table étiquetée et l'ordre canonique, les sommes préfixes de lignes et prouver que leurs différences récupèrent exactement la contribution du membre ajouté, puis déterminer quelle partie de l'histoire première est réellement déterminée par ces préfixes ?**

La première moitié est algébrique et devrait être facile. La seconde est le vrai verrou de localisation du pont collectif.

---

# 7. Verdict expérimental

```text
MARGINAL_PAIR_EFFECT_EXISTS                    = YES
FIVE_PAIR_CUMULATIVE_BEATS_J0_ALL_RUNGS        = YES
FIRST_MISMATCH_IS_TERMINAL                     = NO
PLUS_MINUS_ONE_IS_GLOBAL_AT_K5                 = NO
CANONICAL_ORDER_UNIFORMLY_OPTIMAL              = NO
SINGLE_GRAMMAR_FAMILY_CARRIES_REPAIRS          = NO
ORDERED_PREFIX_DIFFERENCE_IS_USEFUL_CARRIER    = YES, EXPERIMENTALLY
RH_PROVED                                      = NO
```

---

# 8. Artefacts

```text
research/tour10bd_marginal_pair_contribution_20260811/run_experiment.py
research/tour10bd_marginal_pair_contribution_20260811/RESULTS.json
research/tour10bd_marginal_pair_contribution_20260811/RUNG_SUMMARY.csv
research/tour10bd_marginal_pair_contribution_20260811/MARGINAL_STEPS.csv
research/tour10bd_marginal_pair_contribution_20260811/ORDER_SUMMARY.csv
research/tour10bd_marginal_pair_contribution_20260811/NUMERIC_STABILITY_CHECKS.csv
```
