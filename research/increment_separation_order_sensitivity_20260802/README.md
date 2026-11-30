# Expérience exploratoire — séparation des incréments et sensibilité à l'ordre

**Date :** 2026-08-02
**Statut :** expérience exploratoire NON PROBANTE, NON NORMATIVE, SANS PRÉMISSE DE PREUVE. Utilisée uniquement pour classer les priorités de la prochaine étape formelle.
**Dossier source des zéros :** `research/five_zero_local_to_global_order_experiment_20260801/results/input_zeros.csv` (relu, jamais modifié ; copié localement dans `results/input_zeros.csv` pour que ce dossier soit autonome).

Cette expérience **ne prouve rien**. Elle ne « certifie », n'« établit » et ne « confirme » aucun énoncé Lean. Elle calcule des nombres à partir d'une spécification fixée à l'avance par Opus, et rapporte ces nombres sans les transformer en conclusion de preuve.

---

## 0. Changement de priorité en cours de route

La spécification initiale (objectifs O1–O8) plaçait en tête la séparation des incréments `Delta_i != Delta_j`. Opus a corrigé cette priorité **avant la finalisation de ce dossier**, pour la raison suivante, enregistrée verbatim :

```text
Prouver Delta_i != Delta_j n'établit qu'une propriété QUALITATIVE
(la fonctionnelle n'est pas aveugle à l'ordre). Cela ne produit aucune
borne. L'écart réel est qu'il n'existe encore aucune nouvelle borne pour B4.
```

En conséquence : **O1–O4 (séparation des incréments) sont rétrogradés en secondaire/diagnostique**, et un nouvel objectif **O9 (annulation dans la somme alternée de coefficients)** est ajouté et devient la mesure la plus importante de cette expérience. Rien de ce qui a été calculé n'est jeté — tous les fichiers O1–O8 originaux sont conservés tels quels.

**Ordre de priorité appliqué dans ce document :** O6 (vérification de la forme linéaire) > O9 (annulation alternée) > O7 (structure de la séquence de poids) > O5 (dégénérescence) > O1–O4 (séparation, secondaire) > O8 (contrôle hors-ligne).

---

## 1. La question exacte (le verrou ouvert)

La priorité active du dépôt (`CLAUDE.md`) est d'obtenir une identité arithmétique couplant la grammaire compilée à la voix individuelle du zéro, testée contre une permutation de colonnes à marginales conservées. L'objet élémentaire est :

```text
Δρ(n,k) = nontrivialZeroResidueTerm (p(n+k+1)) ρ - nontrivialZeroResidueTerm (p(n+k)) ρ
```

La table étiquetée `zéro × transition première` (checkpoint 36) fournit déjà l'identité de swap à deux colonnes, compilée en Lean :

```text
Row - Row∘swap(i,j) = (w_i - w_j) * (Delta_i - Delta_j)
```

Le verrou ouvert « séparation » est : **`Delta_i != Delta_j` est-il vrai, et à quelle échelle ?** — mais, comme noté au §0, ceci n'est qu'une propriété qualitative. La question qui décide si une **borne** est atteignable (checkpoint 34, `real_block_change_skeleton_alternates`) est plutôt : **la somme alternée des coefficients `c_i = w_{i+1} - w_i` contre les valeurs `T(p_{n+i+1})` produit-elle une annulation utilisable, et comment cette annulation se met-elle à l'échelle quand la fenêtre grandit ?** C'est l'objet de O9.

---

## 2. Formules implémentées

Fonctionnelle compilée, sur une ligne complexe individuelle pour un zéro non trivial `ρ` :

```text
T(x)           = -m(ρ) * x^ρ / (ρ*(ρ+1))
Delta_k        = T(p_{n+k+1}) - T(p_{n+k})
grammarWeight  w_k = stateWeight(p_{n+k+1} mod 6) - stateWeight(p_{n+k} mod 6)
                 stateWeight(s) = 1 si s = 5, sinon 0    donc w_k dans {-1, 0, +1}
Row(ρ,n,K)     = somme_{k<K} w_k * Delta_k
```

Identité de swap compilée (deux colonnes `i < j`) :

```text
Row - Row∘swap(i,j) = (w_i - w_j) * (Delta_i - Delta_j)
```

Puisque `T(x) = C * x^ρ` avec `C = -m(ρ)/(ρ*(ρ+1))` une constante non nulle indépendante de la colonne, tester `Delta_i != Delta_j` équivaut à tester la quantité normalisée à quatre premiers :

```text
D(i,j) = (p_{n+i+1}^ρ - p_{n+i}^ρ) - (p_{n+j+1}^ρ - p_{n+j}^ρ)
```

Ce script utilise la **multiplicité unité** `m(ρ) = 1` et travaille directement avec `D`. **La multiplicité unité est une normalisation de publication, pas une affirmation que les zéros sont simples.**

Identité de sommation par parties (utilisée pour O5) :

```text
Row = w_{K-1} * B_K - somme_{i<K-1} (w_{i+1} - w_i) * B_{i+1},   B_m = T(p_{n+m}) - T(p_n)
```

Forme linéaire dérivée à la main par Opus, **NON COMPILÉE**, testée numériquement en O6 :

```text
Row = w_{K-1} * T(p_{n+K}) - somme_{i<K-1} (w_{i+1} - w_i) * T(p_{n+i+1}) - w_0 * T(p_n)
```

Somme alternée de coefficients (O9), `c_i = w_{i+1} - w_i` (le poids de grammaire change de façon ALTERNÉE d'après le checkpoint 34 Lean `real_block_change_skeleton_alternates`, non redémontré ici, seulement utilisé) :

```text
S_signed            = | somme_{i<K-1} c_i * T(p_{n+i+1}) |            (la somme signée réelle)
S_abs               = somme_{i<K-1} |c_i| * |T(p_{n+i+1})|            (borne par inégalité triangulaire)
V_total             = somme_{i<K-1} |c_i|                             (variation totale du poids)
sup_T                = max_{m<=K} |T(p_{n+m})|
cancellation_ratio   = S_signed / S_abs
S_signed_over_supT  = S_signed / sup_T
```

---

## 3. Données

- **Nombres premiers :** crible d'Ératosthène (`numpy`), demandés `--prime-count 1000000` (1 000 000 premiers), borne de crible initiale `16 000 000`, doublée automatiquement si insuffisante. Le run publié a utilisé **exactement 1 000 000 premiers**, borne de crible finale **16 000 000** — aucune réduction n'a été nécessaire.
- **Zéros :** les 5 ordonnées positives déjà utilisées dans le dépôt, relues depuis `research/five_zero_local_to_global_order_experiment_20260801/results/input_zeros.csv` et copiées telles quelles dans `results/input_zeros.csv` de ce dossier.
- **Précision :** `mpmath`, constante nommée `WORKING_PRECISION_DIGITS = 40`.
- **Fenêtres O1–O8 :** départs `--window-starts 10 100 1000 10000 100000 500000` (échelle géométrique déterministe), longueur `--window-length 200`.
- **Échelle K pour O9 :** `K ∈ {25, 50, 100, 200, 400, 800, 1600}`, à trois départs de fenêtre fixes `n ∈ {10, 1000, 100000}` (sous-ensemble de la liste ci-dessus, retenu pour borner le coût), pour les 5 zéros. Aucune réduction de `K_max=1600` n'a été nécessaire ; le run publié couvre l'échelle complète.
- **Déterminisme :** aucun tirage aléatoire n'est utilisé ; deux exécutions consécutives produisent des fichiers `results/` strictement identiques (vérifié octet par octet, y compris `summary.json`, qui ne contient pas de temps d'exécution).

---

## 4. Règles de décision pré-enregistrées (verbatim, fixées avant tout résultat)

```text
R1  Si min |D| sur les paires à poids distincts reste borné loin de 0 sur
    toutes les fenêtres testées ET n'est pas plus petit que le minimum à
    poids égaux, alors le poids de grammaire est compatible avec la
    séparation et la priorité reste la démonstration de la séparation des
    incréments.

R2  Si un |D| arbitrairement petit apparaît sur des paires à poids distincts
    quand la fenêtre grandit, la voie du swap à deux colonnes est fragile ;
    la priorité se déplace vers un critère de ligne entière plutôt qu'un
    swap à deux colonnes.

R3  Si interior_fraction est négligeable (< 0.01) sur toutes les fenêtres,
    la fonctionnelle est dominée par le bord en pratique et le poids de
    grammaire doit être reconsidéré avant l'étape 9.

R4  Si O6 montre un écart au-dessus du bruit d'arrondi, la forme linéaire
    dérivée à la main est réfutée et ne doit PAS être compilée.

R5  Si le contrôle hors-ligne montre un effondrement de la séparation pour
    un sigma != 1/2, alors toute preuve de séparation des incréments ne
    peut pas être uniforme en Re et ceci doit être enregistré comme
    contrainte de portée sur l'étape 9.

R6  Si S_signed / sup_T reste BORNÉ quand K grandit, la structure alternée
    fournit une annulation véritable et l'identité de variation discrète
    est la voie productive vers une borne B4. Priorité : compiler la forme
    linéaire, puis la borne de variation, puis le pont.

R7  Si S_signed / sup_T croît comme sqrt(K), l'annulation n'est que
    d'ordre racine carrée et une borne nécessiterait un ingrédient
    supplémentaire au-delà de l'alternance. Enregistrer précisément quel
    ingrédient supplémentaire manque.

R8  Si S_signed / sup_T croît linéairement en K, l'alternance ne fournit
    AUCUNE annulation utilisable et l'identité de variation discrète, seule,
    ne peut produire de borne. Ceci doit être rapporté comme résultat
    négatif, non atténué.

R9  Si cancellation_ratio se comporte différemment selon les 5 zéros d'une
    façon qui suit gamma, l'enregistrer comme observation de dépendance en
    gamma ; ne pas l'interpréter.
```

**Interprétation de « fenêtre qui grandit » (R2) :** les 6 départs de fenêtre `--window-starts` forment l'échelle testée (longueur fixe `K=200`) ; la tendance est mesurée en comparant le minimum à poids distincts au plus petit départ (`n=10`) contre le plus grand départ testé (`n=500000`).

**Méthode utilisée pour classer R6/R7/R8 — CORRIGÉE après audit.** La première version de ce document classait R6/R7/R8 à partir d'un exposant de croissance à deux points calculé **par cellule `(zéro, n)`**, `alpha = log(S_signed_over_supT(K=1600)/S_signed_over_supT(K=25)) / log(1600/25)`. Un audit indépendant a montré que cet estimateur est **invalide sur ces données** : à `n=100000`, la valeur à `K=25` est un **minimum de quasi-annulation aberrant** (par exemple 0.0038 pour le zéro 1), pas une base de référence représentative — la séquence complète des 7 valeurs de K à cette cellule **oscille** entre ~0 et ~1 et ne croît pas. Diviser l'extrémité `K=1600` par ce minimum aberrant fabrique un exposant `alpha ≈ 0.98` qui se lit comme une « croissance quasi-linéaire », mais qui est un **artefact de l'estimateur**, pas une tendance mesurée. **Cet exposant à deux points par cellule est donc réfuté comme classificateur pour ces données** ; ses valeurs restent publiées telles quelles dans `results/alternating_cancellation_growth_exponent.csv` (colonnes `classifier_status = REFUTED_AS_CLASSIFIER_FOR_THIS_DATA` et `classifier_status_reason`), mais elles ne servent plus à décider R6/R7/R8.

**Classificateur corrigé, utilisé pour décider R6/R7/R8 :** l'enveloppe de `S_signed_over_supT`, prise comme le **maximum sur les 15 cellules `(zéro, n)` à chaque `K`** (immunisée contre un seul point aberrant, puisqu'un maximum sur 15 cellules n'est pas dominé par le minimum d'une seule cellule). Publiée intégralement, aux 7 valeurs de `K`, dans `results/alternating_cancellation_envelope.csv` (lignes `row_type=per_K`). La règle mécanique appliquée :

```text
alpha_envelope = log( envMax(K=1600) / envMax(K=25) ) / log( 1600 / 25 )
```

avec les mêmes seuils pré-enregistrés que l'exposant original : `alpha_envelope < 0.15` → borné (R6), `0.15 <= alpha_envelope <= 0.75` → racine carrée (R7), `alpha_envelope > 0.75` → linéaire (R8). En complément, le nombre de pas non croissants parmi les 6 pas consécutifs de la séquence à 7 points `envMax(K)` est publié (`monotonic_nonincreasing_steps` / 6), comme évidence supplémentaire de la tendance sur l'ensemble des 7 valeurs de K, pas seulement les deux extrémités.

Sont aussi publiées dans `results/alternating_cancellation_envelope.csv` : l'enveloppe max/médiane/min par `K` (`row_type=per_K`), l'enveloppe max/médiane/min par `n` (`row_type=per_n`), par cellule `(zéro,n)` le maximum sur les 7 `K` ainsi que le maximum sur les deux plus petits `K` (25,50) contre le maximum sur les deux plus grands `K` (800,1600) et leur rapport (`row_type=per_zero_n`, ce max-sur-deux protège aussi contre un seul `K` aberrant à l'intérieur d'une cellule), et le maximum/minimum global sur les 105 cellules `(row_type=global)`.

**R9 corrigée** : la règle R9 porte, dans son texte verbatim, sur `cancellation_ratio` — pas sur l'exposant de croissance. La première version de ce document utilisait par erreur l'étendue de l'exposant (aujourd'hui réfuté) pour décider R9 ; ceci est corrigé. R9 est maintenant décidée sur l'étendue du `cancellation_ratio` médian par zéro : seuil disclosed, `max/min > 2` (facteur 2) sur les médianes par `zero_index`.

---

## 5. Résultats, dans l'ordre de priorité révisé

### O6 — VERDICT PREMIER : forme linéaire dérivée à la main CONFIRMÉE au niveau du bruit d'arrondi

Écart maximal observé sur toutes les `(zero, n, K=200)` : **1.905e-39**, très inférieur au seuil de bruit d'arrondi utilisé (**1e-35**, dérivé de `10^-(dps-5)` avec `dps=40`). La forme linéaire dérivée à la main par Opus reproduit numériquement `Row` à la précision machine près, sur toutes les configurations testées. Fichier : `results/linear_form_check.csv`.

### O9 — annulation dans la somme alternée de coefficients (mesure la plus importante)

**Correction post-publication.** La première version de ce document affirmait, sur la base de l'exposant à deux points par cellule, une « croissance quasi-linéaire à `n=100000` ». Un audit indépendant a montré que cette affirmation est un **artefact de l'estimateur** (division par un minimum aberrant à `K=25`, voir §4) et non une mesure. **Cette affirmation est retirée.** La mesure correcte est l'enveloppe ci-dessous.

**Enveloppe de `S_signed_over_supT`, maximum sur les 15 cellules `(zéro, n)` à chaque `K` (`results/alternating_cancellation_envelope.csv`, `row_type=per_K`) :**

```text
K=25   : 5.8693
K=50   : 4.0341
K=100  : 5.1304
K=200  : 4.5331
K=400  : 3.5773
K=800  : 2.5711
K=1600 : 1.7056
```

**Cette enveloppe est BORNÉE et DÉCROÎT avec `K`** — d'un facteur ≈3.4 entre `K=25` et `K=1600` (`alpha_envelope = -0.297`, sous le seuil `0.15`, classification **R6**). Sur les 6 pas consécutifs de la séquence, **5 sont non croissants** (`monotonic_nonincreasing_steps=5/6` ; la seule exception est le pas `K=50 → K=100`, où l'enveloppe remonte de 4.0341 à 5.1304 avant de redécroître). **Aucune trace de croissance linéaire ou en racine carrée n'est présente dans l'enveloppe complète.**

L'enveloppe **décroît aussi avec le départ de fenêtre `n`** (maximum sur `(zéro, K)` à chaque `n`, `row_type=per_n`) :

```text
n=10      : max 5.8693
n=1000    : max 1.1602
n=100000  : max 0.9997
```

Maximum global sur les 105 cellules `(zéro, n, K)` mesurées : **5.8693** (à `n=10`) ; minimum global : **0.003808** (le point de quasi-annulation aberrant à `n=100000, K=25` mentionné en §4, qui causait l'artefact de l'ancien classificateur).

`cancellation_ratio` (rapport de la somme signée à la borne triangulaire `S_abs`) reste petit dans toutes les cellules mesurées, médiane par zéro entre **0.00127** et **0.00194** (rapport max/min entre zéros = **1.53**, sous le seuil disclosed de 2 pour R9 — voir §6) — voir `results/alternating_cancellation.csv` et `results/alternating_cancellation_scaling.csv` pour les valeurs complètes.

Fraction d'alternance de signe des `c_i` non nuls, sur toute la plage de 1 000 000 premiers (indices ≥ 2) : **0.68966** — c'est-à-dire que parmi les paires consécutives de coefficients non nuls, environ 69% changent de signe (contre 100% pour une alternance parfaite). Fichier : `results/weight_sequence_structure.csv` (catégorie `nonzero_cdiff_sign_alternation_fraction`), et par fenêtre K-échelle dans `results/alternating_cancellation_scaling.csv` (colonne `nonzero_c_sign_alternation_fraction`, stable autour de 0.63–0.77 selon `K` et `n`).

**Observation ouverte sur la source de l'annulation (ni mécanisme, ni preuve).** Les sommes partielles des coefficients `c_i` sont bornées par 2 (`sum_{i<m} c_i = w_m - w_0`, et `w` prend ses valeurs dans `{-1,0,+1}`). Par sommation d'Abel, cette borne seule donne un majorant « trivial » de la forme `O(variation totale de T le long de la fenêtre)` — publié ici comme `abel_bound_proxy = 2*(|T(p_{n+K-1})| + somme des |T(p_{i+1})-T(p_i)|)` dans `results/alternating_cancellation.csv` et `results/alternating_cancellation_scaling.csv`, avec le rapport `abel_ratio = S_signed / abel_bound_proxy`. Ce rapport reste **nettement inférieur à 1** sur toute la plage mesurée : minimum **0.0019**, médiane **0.0330**, maximum **0.4964** (`results/summary.json` → `O9_abel_ratio_min_median_max`). **L'annulation mesurée est donc nettement meilleure que ce que la seule bornitude des sommes partielles de `c_i` explique.** Ceci est enregistré comme une observation ouverte : une partie de l'annulation provient d'un comportement de phase que cette expérience n'isole pas et n'identifie pas. Aucun mécanisme n'est proposé.

**Aucune borne n'est établie ni affirmée par cette mesure.** Les nombres ci-dessus sont publiés tels quels ; leur interprétation stratégique est donnée au §6 via les règles R6–R9.

### O7 — structure de la séquence de poids sur toute la plage de premiers

Distribution de `w_k` sur 999 997 indices utilisés : `w=-1` → 283 956, `w=0` → 432 086, `w=+1` → 283 955 (quasi-symétrique). Distribution des différences premières `w_{k+1}-w_k` (= `c_k` sur toute la plage) : `-2`→156 219, `-1`→255 472, `0`→176 527, `+1`→255 645, `+2`→156 133. Déséquilibre maximal `#(w=+1)-#(w=-1)` sur des blocs glissants de taille 200 : **1**. Longueurs de suites de `w=0` : la plus fréquente est 1 (149 102 occurrences), décroissance rapide (table complète dans `results/weight_runlengths.csv`). Fraction d'alternance de signe des `c_i` non nuls sur toute la plage : **0.68966** (répété ici car directement liée à O9, calculée par le même bloc de code).

### O5 — diagnostic de dégénérescence (sommation par parties)

Écart maximal entre la forme sommée par parties et le calcul direct de `Row` : **1.081e-40** (bruit d'arrondi à 40 chiffres — l'identité de sommation par parties est vérifiée numériquement, pas supposée). `interior_fraction` minimal observé : **0.4775** (à `n=100000`). Aux petits départs de fenêtre testés (`n=10,100,1000`), `boundary_term = 0` exactement (le dernier poids `w_{K-1}` de ces fenêtres particulières est nul), donc `interior_fraction = 1.0` — un artefact de la fenêtre choisie, pas une propriété générale ; sur les 3 plus grandes fenêtres, `interior_fraction` se stabilise entre 0.478 et 0.515. Fichier : `results/degeneracy_diagnostic.csv`.

### O1–O4 — séparation des incréments (désormais secondaire/diagnostique)

**O1/O2.** Minimum global de `|D|` sur paires à poids distincts : **0.010412** (au départ de fenêtre `n=500000`) ; minimum global à poids égaux : **1.199e-07** (également à `n=500000`, paire `i=172,j=174`, `gap_i=gap_j=2`). Par départ de fenêtre, le minimum à poids distincts :

```text
n=10       : 0.027984
n=100      : 0.016236
n=1000     : 0.288209
n=10000    : 0.086436
n=100000   : 0.024774
n=500000   : 0.010412
```

Le minimum au plus grand départ testé (0.010412) est plus petit que celui au plus petit départ (0.027984) : ceci déclenche R2 (voir §6). Il reste néanmoins toujours très supérieur au minimum à poids égaux sur la plage testée.

**O3.** 50 paires extrêmes par zéro, toutes trouvées au plus grand départ de fenêtre (`n=500000`). Sur ces 250 paires extrêmes, **250** ont `gap_i == gap_j` (100% dans cet échantillon). Distance minimale observée à un multiple `2·π·k/γ` : **8.139e-07** (le `k` le plus proche est `0` — c'est-à-dire que `log(p_j/p_i)` lui-même est proche de zéro). Fichier : `results/near_collision_structure.csv`.

**O4.** Signal de swap `|(w_i-w_j)*D(i,j)|`, restreint aux paires à poids distincts : minimum global **0.010413**, médiane des médianes **1.213**, maximum global **90.383**. Fichier : `results/swap_signal_distribution.csv`.

### O8 — contrôle hors-ligne (sonde, PAS un énoncé sur les zéros de zêta)

Minimum de `|D|` sur paires à poids distincts, par `sigma` hors-ligne (5 zéros, départs `{10,1000}`) :

```text
sigma=0.3 : 0.016634
sigma=0.4 : 0.037979
sigma=0.5 : 0.027984   (référence, cohérent avec O1/O2 à n=10)
sigma=0.6 : 0.157909
sigma=0.7 : 0.192722
```

Aucun de ces minimums n'est nul ou proche de zéro dans la plage testée ; la séparation ne s'effondre pour aucun `sigma` du jeu testé. **Ces points hors-ligne ne sont PAS des zéros de zêta ; ceci est une sonde de la structure de la somme exponentielle à quatre premiers en fonction de `Re`, utilisée uniquement pour voir si le comportement de séparation dépend de `sigma`.** Fichier : `results/offline_sigma_control.csv`.

---

## 6. Quelles règles pré-enregistrées les données correspondent

`results/summary.json` → `"decision_rules_matched": ["R2", "R6"]` (corrigé — la version précédente incluait à tort R9, voir ci-dessous).

- **R2 déclenchée** (O1/O2) : le minimum à poids distincts décroît du premier départ testé (`n=10`) au dernier (`n=500000`). Ceci ne signifie pas que `|D|` s'annule dans la plage testée.
- **R6 déclenchée, sans ambiguïté, par le classificateur d'enveloppe corrigé** (O9) : la séquence complète des 7 valeurs de l'enveloppe max (`K=25` à `K=1600`) est **bornée et décroît** (facteur ≈3.4 entre les extrémités, `alpha_envelope = -0.297`, 5 pas sur 6 non croissants). L'enveloppe décroît également avec `n` (5.87 à `n=10`, 1.16 à `n=1000`, 0.9997 à `n=100000`). **Les données ne soutiennent PAS R8** : l'ancienne affirmation de croissance quasi-linéaire à `n=100000` était un artefact de l'estimateur à deux points par cellule, divisant par un minimum aberrant (voir §4/§5) — cette classification R8 est **retirée**, pas seulement nuancée.
- **R7 non déclenchée** : `alpha_envelope = -0.297` est en-dehors de la bande `[0.15, 0.75]`.
- **R9 non déclenchée** (corrigée) : la règle R9 porte sur `cancellation_ratio`, pas sur l'exposant de croissance (l'ancien texte utilisait par erreur l'étendue de l'exposant aujourd'hui réfuté — corrigé ici). Le rapport max/min des médianes de `cancellation_ratio` par zéro est **1.53**, sous le seuil disclosed de 2 ; R9 n'est donc pas déclenchée sur ce run.
- **R3 non déclenchée** : `interior_fraction` minimal (0.4775) est très supérieur au seuil 0.01.
- **R4 non déclenchée** : O6 CONFIRME la forme dérivée à la main.
- **R1 non déclenchée** : exclusive avec R2 dans l'implémentation (voir ci-dessus, R2 est celle qui se déclenche).
- **R5 non déclenchée** : aucun minimum de `|D|` ne s'effondre à 0 pour `sigma != 0.5` dans le jeu hors-ligne testé.

---

## 7. Fichiers de sortie — contenu colonne par colonne

### `results/alternating_cancellation.csv` (O9, grille principale identique à O1–O6 : 5 zéros × 6 départs × K=200)
`zero_index, gamma, n, K, p_n, p_nK, S_signed, S_abs, V_total, n_nonzero, cancellation_ratio, sup_T, S_signed_over_supT, abel_bound_proxy, abel_ratio`. Les deux dernières colonnes sont le majorant trivial de sommation d'Abel et son rapport à `S_signed` (voir §5/O9, observation ouverte).

### `results/alternating_cancellation_scaling.csv` (O9, échelle K = {25,50,100,200,400,800,1600} × n ∈ {10,1000,100000} × 5 zéros)
Mêmes colonnes que ci-dessus (y compris `abel_bound_proxy, abel_ratio`), plus `nonzero_c_sign_alternation_count, nonzero_c_sign_pairs_total, nonzero_c_sign_alternation_fraction` (alternance de signe des `c_i` non nuls dans la fenêtre spécifique, pas sur toute la plage de premiers).

### `results/alternating_cancellation_growth_exponent.csv` (O9, RÉFUTÉ COMME CLASSIFICATEUR, conservé pour mémoire)
`zero_index, gamma, n, K_lo, K_hi, S_signed_over_supT_lo, S_signed_over_supT_hi, two_point_growth_exponent, classifier_status, classifier_status_reason` — l'exposant `alpha` par cellule `(zéro,n)`, calculé uniquement à partir des deux extrémités `K_lo=25` et `K_hi=1600` mesurées. **Ce fichier n'est plus utilisé pour classer R6/R7/R8** (voir §4) : `classifier_status = REFUTED_AS_CLASSIFIER_FOR_THIS_DATA` sur chaque ligne, avec la raison en toutes lettres dans `classifier_status_reason`. Les nombres restent publiés, inchangés.

### `results/alternating_cancellation_envelope.csv` (O9, CLASSIFICATEUR CORRIGÉ, utilisé pour R6/R7/R8)
Table à lignes hétérogènes distinguées par la colonne `row_type` :
- `row_type=per_K` : `K, S_over_supT_max, S_over_supT_median, S_over_supT_min` — enveloppe sur les 15 cellules `(zéro,n)` à chaque `K` (7 lignes). C'est cette colonne `S_over_supT_max` qui sert au classificateur R6/R7/R8 (voir §4).
- `row_type=per_n` : `n, S_over_supT_max, S_over_supT_median, S_over_supT_min` — enveloppe sur les 35 cellules `(zéro,K)` à chaque `n` (3 lignes).
- `row_type=per_zero_n` : `zero_index, gamma, n, S_over_supT_max_over_K, max_two_smallest_K, max_two_largest_K, ratio_largest_over_smallest_K` — par cellule, le maximum sur les 7 `K`, et le maximum sur les deux plus petits/deux plus grands `K` de l'échelle avec leur rapport (15 lignes).
- `row_type=global` : `global_max_S_over_supT, global_min_S_over_supT` — sur les 105 cellules (1 ligne).

### `results/linear_form_check.csv` (O6)
`zero_index, gamma, n, K, row_direct_abs, hand_form_abs, discrepancy` — `Row` calculé directement contre la forme linéaire dérivée à la main.

### `results/weight_sequence_structure.csv` (O7, + support O9)
Lignes `category, value, count` : `w_value` (distribution de `w_k`), `w_diff` (distribution de `c_k = w_{k+1}-w_k` sur toute la plage), `sliding_block_size`, `sliding_block_max_abs_imbalance`, `total_weight_indices_used`, `nonzero_cdiff_total`, `nonzero_cdiff_sign_pairs_total`, `nonzero_cdiff_sign_alternation_count`, `nonzero_cdiff_sign_alternation_fraction` (les 4 dernières lignes sont le support O9 sur toute la plage de premiers, pas seulement la K-échelle).

### `results/weight_runlengths.csv` (O7)
`run_length, count` — distribution des longueurs de suites maximales de `w=0`.

### `results/degeneracy_diagnostic.csv` (O5)
`zero_index, gamma, n, K, boundary_term, interior_term, interior_fraction, row_value_re, row_value_im, row_abs, sbp_vs_direct_discrepancy`.

### `results/increment_separation_pairs_summary.csv` (O1)
Par `(zero_index, n, K, weight_differs)` sur toutes les paires `i<j<K` : `count, min_abs_D, p1_abs_D (1er centile), median_abs_D, max_abs_D, argmin_i, argmin_j, argmin_p_i, argmin_p_j, argmin_gap_i, argmin_gap_j`.

### `results/increment_separation_extremes.csv` (O1)
Les 50 paires de plus petit `|D|` par zéro (accumulées sur toutes les fenêtres) : `zero_index, gamma, n, K, i, j, p_i, p_i1, p_j, p_j1, gap_i, gap_j, w_i, w_j, weight_differs, abs_D, log_ratio_pj_over_pi`.

### `results/separation_scaling.csv` (O2)
`zero_index, gamma, n, K, p_n, min_abs_D_weight_differs, min_abs_D_weight_equal, min_abs_D_weight_differs_times_sqrt_pn, min_abs_D_weight_equal_times_sqrt_pn`.

### `results/near_collision_structure.csv` (O3)
`zero_index, gamma, n, i, j, abs_D, gap_i_eq_gap_j, log_ratio, nearest_2pi_k_over_gamma_k, distance_to_nearest_2pi_k_over_gamma`.

### `results/swap_signal_distribution.csv` (O4)
`zero_index, gamma, n, K, count, min_swap_signal, median_swap_signal, max_swap_signal`.

### `results/offline_sigma_control.csv` (O8)
`zero_index, gamma, sigma, n, K, min_abs_D_weight_differs, min_abs_D_weight_equal, min_abs_D_weight_differs_times_sqrt_pn`.

### `results/summary.json`
Nombre de premiers effectivement utilisé, borne de crible, précision de travail, départs de fenêtre, longueur de fenêtre, échelle K et départs fixes O9, chiffres-clés par objectif (dans l'ordre O6, O9, O7, O5, O1–O4, O8), `decision_rules_matched`, `experiment_is_non_probative: true`, `proof_premise: false`.

---

## 8. Ce que cette expérience ne démontre pas

- Elle **ne prouve pas** que `Delta_i != Delta_j` pour un `ρ` non trivial arbitraire, ni pour un couple de colonnes arbitraire ; elle ne prouve pas non plus que `S_signed / sup_T` reste borné pour un `ρ`, un `n` ou un `K` arbitraires au-delà de la plage mesurée (`K` jusqu'à 1600, `n` jusqu'à 100000). Elle mesure des nombres sur un ensemble fini de 5 ordonnées, un nombre fini de départs de fenêtre et une échelle finie de longueurs de fenêtre.
- **Correction retenue de la version précédente de ce document** : une première version affirmait une « croissance quasi-linéaire à `n=100000` » (classification R8) à partir d'un exposant à deux points par cellule. Cet exposant divisait par un minimum de quasi-annulation aberrant à `K=25` sur une séquence qui, en réalité, **oscille** et ne croît pas ; l'affirmation était un artefact de l'estimateur, pas une mesure. Elle est **retirée**. L'enveloppe corrigée (maximum sur toutes les cellules à chaque `K`, §5/O9) est bornée et décroît sur la plage testée ; **R8 n'est pas soutenue par les données**.
- Le déclenchement de R2 **ne prouve pas** que la voie du swap à deux colonnes est fausse ou impossible à compiler — il indique seulement, selon la règle pré-enregistrée, un déplacement de priorité, une décision de stratégie, pas un résultat mathématique.
- La confirmation numérique de O6 **n'est pas** une preuve Lean de la forme linéaire ; elle indique seulement qu'aucun contre-exemple numérique n'a été trouvé dans la plage testée, à 40 chiffres de précision.
- L'observation ouverte sur le rapport d'Abel (§5/O9) **n'identifie aucun mécanisme** : le fait que `abel_ratio` reste petit indique seulement que la bornitude des sommes partielles de `c_i` n'explique pas, à elle seule, toute l'annulation mesurée. Aucune source n'est proposée ni affirmée pour le reste de l'annulation.
- Le contrôle hors-ligne (O8) **n'est pas** un énoncé sur les zéros non triviaux de zêta : les points `sigma != 1/2` ne sont pas des zéros de zêta, seulement des points de sonde sur la même famille de formules.
- Cette expérience **n'est pas une prémisse de preuve** : aucun résultat ci-dessus ne peut être cité comme étape d'une démonstration de RH, du critère B4, ou de tout théorème Lean. Elle sert uniquement à classer les priorités de travail formel, conformément à `CLAUDE.md`.
- La multiplicité unité (`m(ρ)=1`) est une normalisation de publication ; cette expérience ne suppose ni n'affirme que les zéros non triviaux de zêta sont simples.
- L'exposant de croissance à deux points par cellule (O9, `results/alternating_cancellation_growth_exponent.csv`) est **réfuté comme classificateur pour ces données** (voir §4) ; il reste publié pour mémoire mais ne doit pas être utilisé pour classer R6/R7/R8, ni ailleurs, sans reproduire l'erreur d'estimateur documentée ici.

---

## 9. Reproductibilité

```bash
/opt/NeuroSymbolicModel/venv/bin/python3 run_increment_separation_experiment.py
```

Options principales : `--prime-count`, `--sieve-bound`, `--window-starts`, `--window-length`, `--dps`, `--input-zeros-source`, `--plot` (matplotlib, optionnel, désactivé par défaut). L'échelle K et les départs fixes O9 sont fixés par les constantes nommées `DEFAULT_K_LADDER` et `O9_FIXED_WINDOW_STARTS` dans le script (pas d'option CLI, pour garder l'échelle K identique entre les runs comparés).

Deux exécutions consécutives produisent des fichiers `results/*.csv` et `results/summary.json` strictement identiques (vérifié par `sha256sum` et `diff -rq`), aucun état aléatoire n'étant utilisé. Toutes les fins de ligne sont LF.
