# E65 — 15 vrais zéros : extrémités d'événement, contacts de Tour et Chebyshev/Von Mangoldt

Date : 2026-09-13

## Règle méthodologique

Cette expérience est **TRUE-ZETA-ZERO-ONLY**. Elle n'utilise aucun beta OFF synthétique et n'en tire aucune conclusion.

Sources :
- les 15 hauteurs vraies et pivots gelés du projet ;
- `research/e45_corrected_tower_three_prime_gap_audit_20260901/RESULTS.json` pour `C_-` ;
- loi tangentielle exacte de premier étage `log(C_+/C_-)=pi/T` pour reconstruire `C_+` ;
- histoire première canonique pour le prédécesseur/pivot/successeur ;
- `ScientificRebuild20260828/SameEventPivotVonMangoldtContactComposition.lean` et `VonMangoldtRigidGrammar.lean` comme contrôle formel de provenance du même pivot.

Important : le choix historique de l'occurrence de contact dans E45 était aligné sur l'événement/pivot. Cette expérience mesure donc la géométrie de l'événement vrai déjà localisé ; elle ne prétend pas fournir un sélecteur prime-free indépendant.

## Résultat principal

Pour chacun des 15 vrais zéros :

```text
p^- < C_- < p < C_+ < p^+
```

où `p` est le premier central/pivot canonique, `p^-` son prédécesseur et `p^+` son successeur.

Donc la cellule vraie de premier étage est strictement contenue dans l'environnement premier de l'événement et coupe exactement le pivot : un contact à gauche du pivot et un contact à droite du pivot.

| Z | T | p^- | C_- | pivot p | C_+ | p^+ |
|---:|---:|---:|---:|---:|---:|---:|
|1|14.134725141735|2|2.711958785357|3|3.386956682246|5|
|2|21.022039638772|3|4.797132274455|5|5.570367919385|7|
|3|25.010857580146|5|6.175152195952|7|7.001627926974|11|
|4|30.424876125860|7|10.203703046819|11|11.313628568043|13|
|5|32.935061587739|11|12.519750118410|13|13.772789780755|17|
|6|37.586178158826|13|16.439726768933|17|17.872880198571|19|
|7|40.918719012147|17|17.793212164201|19|19.213121613095|23|
|8|43.327073280915|19|21.787932306575|23|23.426433450072|29|
|9|48.005150881167|23|27.238888230768|29|29.081100356062|31|
|10|49.773832477672|29|29.270397379051|31|31.177417414408|37|
|11|52.970321477714|31|36.161272714733|37|38.370820037841|41|
|12|56.446247697063|37|40.487406789283|41|42.804675692521|43|
|13|59.347044002602|41|41.755998180272|43|44.025942761548|47|
|14|60.831778524610|43|46.868149741355|47|49.352196508089|53|
|15|65.112544048082|47|51.016414041190|53|53.538235430117|59|

Statut :

```text
PRED_LT_CMINUS_LT_PIVOT_LT_CPLUS_LT_SUCC = 15/15
```

## Lecture Chebyshev

Pour la fonction de Chebyshev prime-only

```text
theta(x) = sum_{p <= x} log p,
```

la cellule vérifie sur les 15 cas :

```text
theta(C_+) - theta(C_-) = log(pivot).
```

Autrement dit, le seul **premier** franchi entre les deux contacts est exactement le pivot canonique.

```text
THETA_CONTACT_INCREMENT_IS_EXACTLY_PIVOT = 15/15
PI_CONTACT_INCREMENT = 1 = 15/15
```

Pour la fonction de von Mangoldt/Chebyshev

```text
psi(x) = sum_{p^k <= x} log p,
```

le même résultat est vrai sur 14/15 cellules. L'unique exception est Z14 :

```text
C_- = 46.868149741355
pivot = 47
C_+ = 49.352196508089
```

La cellule contient `47` mais aussi la puissance première `49 = 7^2`. Ainsi :

```text
psi(C_+) - psi(C_-) = log 47 + log 7,
```

alors que

```text
theta(C_+) - theta(C_-) = log 47.
```

Cette exception est importante : la liaison événementielle au **premier central** doit utiliser le canal premiers-seuls (`pi`/`theta`) ou la décomposition explicite de `psi` qui retire les puissances de premiers. Il serait faux d'identifier universellement l'incrément brut de `psi` au seul pivot.

## Lien formel déjà présent

`SameEventPivotVonMangoldtContactComposition.lean` prouve indépendamment des données numériques :

1. le pivot de la fenêtre à deux transitions est le premier canonique central ;
2. Von Mangoldt reconstruit exactement ce même pivot ;
3. un vrai contact du même membre est relié à cette échelle première par le cocycle exact de Tour ;
4. le même énoncé vaut simultanément pour le membre et son vrai miroir, avec même hauteur et beta complémentaires.

Donc le résultat numérique 15/15 est cohérent avec une structure formelle déjà disponible :

```text
vrai membre
 -> vrais contacts
 -> cellule interne autour du pivot
 -> pivot canonique
 -> même position reconstruite par Von Mangoldt
```

sans identifier numériquement les contacts aux premiers.

## Conséquence pour la piste analytique parallèle

Le contact cellulaire et l'événement premier ont une relation plus précise qu'une simple proximité : le pivot est le seul premier franchi par la cellule de premier étage sur les 15 vrais cas.

Cela ne ferme pas la route OFF. La piste parallèle reste :

```text
événement premier canonique + provenance vraie zêta
 -> observable analytique spécifique du vrai couple/orbite avant tsum
```

Le candidat orienté déjà présent est `sourceRowDifference`, et `reflected_offline_rows_have_contribution_defect` prouve qu'un vrai OFF produit nécessairement une différence de ligne sur au moins une arête première. La question restante est de raccorder cette observable source-sensible au retour/l'événement premier sans passer par une somme globale ni par une prémisse équivalente à RH.

## Verdict

```text
TRUE_ZERO_ONLY = true
SYNTHETIC_OFF_USED = false
EVENT_NEIGHBORHOOD_BRACKETS_CONTACT_CELL = 15/15
EXACTLY_ONE_PRIME_IN_STAGE1_CONTACT_CELL = 15/15
THETA_INCREMENT_EQUALS_LOG_PIVOT = 15/15
PSI_INCREMENT_EQUALS_LOG_PIVOT_ONLY = 14/15
PSI_EXCEPTION = Z14 because 49=7^2 is inside the contact cell
CONTACTS_EQUAL_EVENT_ENDPOINTS = false
CONTACTS_STRICTLY_INSIDE_EVENT_NEIGHBORHOOD = true
RH_IMPLICATION = none by this finite experiment alone
```
