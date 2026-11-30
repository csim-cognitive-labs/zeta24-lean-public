# E038 / Tour 10BK — coefficient stripping, fibres de hauteur et rang radial

## Statut

```text
EXPERIMENT_ONLY = true
LEAN_PREMISE = false
RH_CLAIM = false
```

Objectif : remplacer la sémantique « zéro intrus » par un objet canonique portant toute une hauteur, conserver simultanément hauteur, multiplicité et parties réelles, puis chercher la première rigidité qui ne puisse être détruite par la symétrie ou par une sommation collective.

## 1. Objet canonique : fibre de hauteur

Pour une hauteur `gamma`, considérer tous les vrais membres

```text
rho_j = beta_j + i gamma
```

avec multiplicité `m_j`, et poser

```text
delta_j = beta_j - 1/2.
```

La symétrie fonctionnelle impose la symétrie du multiensemble des `delta_j` sous `delta -> -delta`.

Pour une échelle `p>1`, définir

```text
A_gamma(p) = sum_j m_j p^delta_j.
```

Ce n'est pas une nouvelle classification : c'est la composante radiale de l'action exacte de changement d'échelle après retrait de la rotation commune de hauteur.

## 2. Première loi sans compensation : inflation radiale

Par symétrie réfléchie, chaque paire `delta,-delta` contribue

```text
p^delta + p^-delta = 2 cosh(delta log p) >= 2.
```

Donc exactement

```text
A_gamma(p) >= M_gamma := sum_j m_j,
```

avec égalité si et seulement si tous les `delta_j` sont nuls, c'est-à-dire si toute la fibre est sur `Re rho = 1/2`.

La multiplicité d'un même membre ne change pas cette conclusion : elle multiplie seulement son poids.

## 3. Déterminant de variance à une seule échelle

Poser

```text
M0 = sum_j m_j
M1 = sum_j m_j p^delta_j
M2 = sum_j m_j p^(2 delta_j).
```

Alors l'identité algébrique exacte est

```text
M0*M2 - M1^2
 = sum_{i<j} m_i m_j (p^delta_i - p^delta_j)^2
 >= 0.
```

Aucun terme croisé négatif n'existe. Le déterminant vaut zéro si et seulement si toutes les parties réelles de la fibre sont égales ; la symétrie `beta -> 1-beta` force alors cette valeur commune à être `1/2`.

Stress numérique sur les échelles `2,3,5,7,11` et plusieurs fibres synthétiques : erreur maximale de l'identité `1.78e-14`. Les fibres critiques simple et multiplicité 4 donnent exactement zéro dans l'arithmétique flottante utilisée. La plus faible dispersion OFF testée (`beta=.49,.51`, `p=2`) donne déjà `H2=1.9218428338785e-4 > 0`.

## 4. Grammaire complète des moments sous changement d'échelle

Pour une base `lambda>1`, définir

```text
A_n = sum_j m_j lambda^(n delta_j).
```

La suite est une somme exponentielle positive. La matrice de Hankel

```text
H_rs = A_{r+s}
```

possède la factorisation de Vandermonde

```text
H = V diag(m_j) V^T.
```

Conséquences exactes :

1. tous les mineurs de Hankel sont non négatifs ;
2. le rang, dès que la matrice est assez grande, est exactement le nombre de parties réelles distinctes dans la fibre ;
3. la multiplicité d'un même `beta` ne change pas le rang ;
4. les racines de la récurrence minimale sont `lambda^delta_j` ;
5. la symétrie zêta impose des racines réciproques ;
6. la fibre critique est exactement la suite constante `A_n=M_gamma`, de rang 1, avec seule racine `1`.

Contrôles : rang 1 pour les fibres critiques simple et multiplicité 4 ; rang 2 pour les trois paires réfléchies ; rang 4 pour deux paires réfléchies de quatre parties réelles distinctes.

## 5. Pourquoi l'intersection et l'angle de premier ordre ne suffisent pas

Écrire la fonction radiale continue

```text
R_gamma(u) = sum_j m_j exp(delta_j u).
```

La symétrie réfléchie donne exactement

```text
R_gamma(0)  = M_gamma
R_gamma'(0) = 0.
```

Donc une fibre critique et une fibre symétrique hors ligne ont la même intersection sur l'axe et la même tangente de premier ordre après démultiplexage. C'est la compensation anticipée dans l'audit sémantique.

La première information irréductible est la courbure :

```text
C_gamma := R_gamma''(0)
         = sum_j m_j (beta_j-1/2)^2
         >= 0.
```

Et

```text
C_gamma = 0 <=> toute la fibre est critique.
```

Plus généralement, tous les moments radiaux impairs s'annulent et tous les moments pairs sont non négatifs :

```text
R_gamma^(2k+1)(0) = 0
R_gamma^(2k)(0)   = sum_j m_j delta_j^(2k) >= 0.
```

Ainsi la symétrie détruit exactement le premier ordre mais pas le second.

## 6. Lien exact avec l'ancien Cayley

`HardyCayley.lean` prouve déjà

```text
A/B + B/A - 2 = (A-B)^2/(AB)
```

et que le numérateur du défaut symétrique porté par `rho` et `1-rho` est `(2 beta - 1)^2`.

Notre variance de fibre est la version multi-échelle / multi-membre de cette même dispersion horizontale. Le Round 13 avait correctement conclu que le détecteur Cayley seul ne donne aucune estimation arithmétique indépendante. E038 ne prétend pas le contraire ; il supprime cependant la perte par sommation entre membres de la même hauteur.

## 7. Coefficient stripping : raccord exact au canal premier

Le canal lissé compilé utilise

```text
smoothedVonMangoldtSum(x)
 = sum_{n<x} Lambda(n) (1-n/x)
```

et le terme de zéro

```text
-m_rho x^rho / (rho(rho+1)).
```

Avec `u=log x` et `D=d/du`, l'opérateur universel

```text
D(D+1)
```

vérifie mode par mode

```text
D(D+1)[-m exp(rho u)/(rho(rho+1))]
 = -m exp(rho u).
```

Côté premier, entre deux positions `u=log n`, chaque terme de la somme lissée est de la forme `A-B exp(-u)`, donc `D(D+1)` l'annule. À `u=log n`, la dérivée saute exactement de `Lambda(n)`. Au sens distributionnel :

```text
D(D+1) smoothedVonMangoldtSum(exp u)
 = sum_{n>=2} Lambda(n) delta(u-log n).
```

Le harness vérifie les 2000 premiers sauts prime-power jusqu'à `N=200000`, avec résidu flottant maximal `8.88e-13`.

Il existe déjà une voie encore plus directe compilée : `exact_modal_projection_from_explicit_formula` donne exactement

```text
-m_rho/rho * exp((rho-1/2)u).
```

L'opérateur `(D+1/2)` enlève alors exactement le dernier facteur `rho` :

```text
(D+1/2)[-m/rho * exp((rho-1/2)u)]
 = -m exp((rho-1/2)u).
```

La masse radiale et ses moments ne sont donc pas des objets artificiels ; ils proviennent du canal explicite exact après un opérateur universel.

## 8. La grammaire se transforme aussi côté prime-power

Le peigne coefficient-strippé est supporté sur les puissances de premiers via `Lambda`.

Pour tout premier `p>3` :

```text
p mod 6 = 1 : p^k mod 6 = 1 pour tout k
                -> transition 1->1 uniquement

p mod 6 = 5 : p^k mod 6 = 5,1,5,1,...
                -> transitions 5->1 et 1->5 uniquement.
```

C'est une grammaire multiplicative transformée, distincte de la grammaire des écarts premiers successifs. Elle confirme qu'il ne fallait pas exiger la reproduction directe des gaps/familles/patterns après le passage au canal spectral.

## 9. Raccord avec les expériences historiques

- E035 : le pont spectral primes↔hauteurs existe, mais un couplage simple de classes est faux.
- E036 : le squelette binaire / quatre transformations apparaît dans la phase, mais est générique.
- E037 : deux échelles premières donnent une signature sans perte du déplacement complexe ; une fibre réfléchie est de rang 1 sur la ligne et rang 2 hors ligne.
- E038 : la paire est remplacée par la fibre entière ; la dispersion horizontale devient une variance/Hankel positive, sans sélection d'intrus et sans compensation interne.

Les anciens résultats `T_CHANNEL_SPECTRALLY_INVARIANT_WITHIN_RESOLUTION` localisent les raies dans le canal total, mais `T-only` n'implique pas rang 1 : une somme scalaire peut contenir plusieurs exponentielles radiales à la même fréquence.

`ScaleRigidity.lean` et le finite-scale operator ne ferment pas non plus ce point : le canal T reste un canal scalaire avec un reste/incrément non borné dont le contrôle est l'ancien verrou RH-strength.

## 10. Raccourcis explicitement rejetés

```text
T_ONLY => FIBER_RANK_ONE                      false
FINITE_GRAMMAR_DIMENSION => FIBER_RANK_ONE   false
LOCAL_TRANSITION_CLASS => SIGNAL_SIGN         false (E037)
WEIL_POSITIVITY_FOR_ALL_TESTS = new progress  false (known RH equivalence)
LI_GLOBAL_POSITIVITY = fiber-local law         false
```

## 11. Objet le plus fort après E038

Le meilleur invariant localisé est désormais

```text
C_gamma = sum_{Im rho = gamma} m_rho (Re rho - 1/2)^2.
```

Il est :

- défini sur la fibre canonique entière ;
- positif sans hypothèse ;
- insensible aux duplications de multiplicité au sens du rang ;
- sans compensation possible ;
- nul exactement quand toute cette hauteur est critique ;
- équivalent localement à la courbure radiale ;
- équivalent à la nullité des mineurs de Hankel / au rang 1 ;
- relié au canal premier par projection modale exacte + coefficient stripping.

## 12. Verrou exact après E038

Ce qui manque n'est plus un détecteur de partie réelle. Il est désormais parfaitement disponible.

Le verrou est :

> **dériver de l'histoire première, indépendamment de la localisation des zéros, une loi imposant que la suite de moments radiaux de chaque fibre de hauteur soit de rang 1 — équivalemment `C_gamma=0`, ou `M0*M2=M1^2`, ou `A_gamma(p)=M_gamma`.**

Toute assertion directe de cette égalité pour toutes les fibres serait de force terminale et ne doit pas être admise comme prémisse.

Deux routes seulement restent scientifiquement légitimes après les contrôles E037/E038 :

1. construire une récurrence d'échelle d'ordre 1 véritablement forcée par une structure première exacte et conservée par le projecteur de hauteur ;
2. exprimer le défaut radial conditionné par hauteur directement comme une identité sur le peigne de von Mangoldt coefficient-strippé, puis chercher si ordre/densité/grammaire fournissent une annulation indépendante.

Aucun de ces deux raccords n'est actuellement prouvé.
