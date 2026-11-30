# E55 — Trois zéros réels, six écarts premiers et lecture von Mangoldt

Date : 2026-09-01

## Objet

L'expérience n'utilise AUCUN zéro OFF. Elle part des 15 vrais zéros positifs utilisés dans E45 avec `beta=1/2`.

Pour chaque triple consécutif

`Z_i, Z_(i+1), Z_(i+2)`

on forme d'abord les deux écarts de hauteur réels

`DeltaT_i = T_(i+1)-T_i`, `DeltaT_(i+1)=T_(i+2)-T_(i+1)`.

Chaque zéro voyage ensuite individuellement dans la Tour E45 jusqu'au premier intervalle contenant exactement trois premiers. Pour ces 15 données, le triplet est toujours

`pivot, successor, second successor`.

Chaque zéro fournit donc deux gaps premiers. Un triple de zéros fournit six lectures de gaps.

## Découverte structurelle 1 — recouvrement exact

Pour deux transports consécutifs :

`Z_i -> (g_i,g_(i+1))`

`Z_(i+1) -> (g_(i+1),g_(i+2))`.

Le second gap de `Z_i` est donc exactement le premier gap de `Z_(i+1)` dans 14/14 paires.

Pour trois zéros :

`Z_i     -> (g_i,g_(i+1))`

`Z_(i+1) -> (g_(i+1),g_(i+2))`

`Z_(i+2) -> (g_(i+2),g_(i+3))`.

Les six lectures se replient sur quatre gaps premiers consécutifs. Les deux gaps partagés sont précisément les deux gaps lus par le zéro central.

Ainsi, dans CE manifeste de 15 zéros, les deux écarts zéro du triple possèdent une association naturelle par recouvrement :

`DeltaT_i <-> g_(i+1)`

`DeltaT_(i+1) <-> g_(i+2)`.

La correspondance centrale complète est donc :

`(Z_i,Z_(i+1),Z_(i+2)) -> T_(i+1) -> pivot_(i+1) -> (g_(i+1),g_(i+2))`.

Ce symbole `<->` désigne ici le recouvrement expérimental des transports, PAS une égalité numérique.

## Découverte structurelle 2 — inversion de courbure sur les gaps métriques

On définit autour du zéro central :

`kappa_Z = DeltaT_(i+1)-DeltaT_i`

et

`kappa_P = g_(i+2)-g_(i+1)`.

Sur les 12 triples où `kappa_P != 0` :

`sign(kappa_Z) = - sign(kappa_P)`

12/12.

Le seul triple restant, centré sur Z14, possède `(g_(i+1),g_(i+2))=(6,6)`, donc `kappa_P=0`.

Aucun cas strict n'a la même direction.

## Les 13 triples

La hauteur `T central` et le `premier central` sont ceux du zéro du milieu du triple. Ils matérialisent explicitement la correspondance zéro central -> pivot -> deux gaps partagés.

| triple | T central | premier central | DeltaT gauche | DeltaT droit | six gaps récoltés | deux gaps partagés | direction métrique |
|---|---:|---:|---:|---:|---|---|---|
| Z1-Z2-Z3 | 21.022039639 | 5 | 6.887314 | 3.988818 | 2,2,2,4,4,2 | 2,4 | opposée |
| Z2-Z3-Z4 | 25.010857580 | 7 | 3.988818 | 5.414019 | 2,4,4,2,2,4 | 4,2 | opposée |
| Z3-Z4-Z5 | 30.424876126 | 11 | 5.414019 | 2.510185 | 4,2,2,4,4,2 | 2,4 | opposée |
| Z4-Z5-Z6 | 32.935061588 | 13 | 2.510185 | 4.651117 | 2,4,4,2,2,4 | 4,2 | opposée |
| Z5-Z6-Z7 | 37.586178159 | 17 | 4.651117 | 3.332541 | 4,2,2,4,4,6 | 2,4 | opposée |
| Z6-Z7-Z8 | 40.918719012 | 19 | 3.332541 | 2.408354 | 2,4,4,6,6,2 | 4,6 | opposée |
| Z7-Z8-Z9 | 43.327073281 | 23 | 2.408354 | 4.678078 | 4,6,6,2,2,6 | 6,2 | opposée |
| Z8-Z9-Z10 | 48.005150881 | 29 | 4.678078 | 1.768682 | 6,2,2,6,6,4 | 2,6 | opposée |
| Z9-Z10-Z11 | 49.773832478 | 31 | 1.768682 | 3.196489 | 2,6,6,4,4,2 | 6,4 | opposée |
| Z10-Z11-Z12 | 52.970321478 | 37 | 3.196489 | 3.475926 | 6,4,4,2,2,4 | 4,2 | opposée |
| Z11-Z12-Z13 | 56.446247697 | 41 | 3.475926 | 2.900796 | 4,2,2,4,4,6 | 2,4 | opposée |
| Z12-Z13-Z14 | 59.347044003 | 43 | 2.900796 | 1.484735 | 2,4,4,6,6,6 | 4,6 | opposée |
| Z13-Z14-Z15 | 60.831778525 | 47 | 1.484735 | 4.280766 | 4,6,6,6,6,2 | 6,6 | tie |

Cette colonne rend visible une seconde chaîne expérimentale, indépendante de la seule comparaison des tailles :

`T=21.022... -> p=5 -> gaps partagés (2,4)`

`T=25.010... -> p=7 -> gaps partagés (4,2)`

`T=30.424... -> p=11 -> gaps partagés (2,4)`

etc. La hauteur du membre central, son pivot et les deux gaps qui entourent le passage sont donc à conserver ensemble comme un même enregistrement expérimental.

## Regroupement des 14 écarts zéro par gap premier partagé

Gap partagé `2` : 5 cas, moyenne `DeltaT=5.0212906867`, médiane `4.6780776003`.

Gap partagé `4` : 5 cas, moyenne `DeltaT=3.1857659124`, médiane `3.1964890000`.

Gap partagé `6` : 4 cas, moyenne `DeltaT=2.4856339777`, médiane `2.0885179326`.

La corrélation descriptive sur ces 14 points vaut environ `-0.7271`. Elle est un signal fini, pas un théorème.

## Application de von Mangoldt — deux lectures distinctes

### A. Gap métrique reconstruit

Le canal complet von Mangoldt du projet reconstruit exactement la position et le gap premiers canoniques :

`zerosPrimeGap(n)=gnat(n)`.

Ainsi les deux gaps partagés ci-dessus sont également exactement les deux gaps métriques reconstruits par von Mangoldt. La règle directionnelle 12/12 + un tie est donc inchangée sous cette lecture.

### B. Incrément pondéré de Chebyshev

Pour chaque arête première partagée `(p,q)` on calcule directement

`deltaPsi(p,q)=psi(q)-psi(p)=sum_{p<n<=q} Lambda(n)`.

Ce calcul inclut les puissances premières situées entre les deux premiers.

Sur les 13 triples :

- direction opposée entre courbure zéro et courbure `deltaPsi` : 12/13 ;
- même direction : 1/13, triple centré sur Z11 ;
- aucun tie `deltaPsi`.

Le tie métrique du triple centré sur Z14, gaps `(6,6)`, devient au contraire discriminant :

`deltaPsi(47,53)=5.916202...`

`deltaPsi(53,59)=4.077537...`

car le premier intervalle contient `49=7^2`, qui ajoute `log 7`.

L'exception Z11 est instructive :

`37->41` a gap 4 mais `deltaPsi=log 41 = 3.713572...` ;

`41->43` a gap 2 mais `deltaPsi=log 43 = 3.761200...`.

La pondération von Mangoldt n'est donc pas une simple fonction monotone de la longueur du gap premier.

La corrélation descriptive entre les 14 `DeltaT` et leurs `deltaPsi` partagés vaut environ `-0.7860`.

## Conclusion scientifique

Trois zéros sont le bon objet minimal pour cette expérience : leurs deux écarts de hauteur sont encadrés par six lectures premières qui se recollent exactement, dans les 15 données E45, en quatre gaps consécutifs. Les deux gaps intérieurs partagés sont exactement les deux gaps du zéro central.

Le quadruplet de données à conserver pour le membre central est désormais explicitement :

`(T central, premier central, gap partagé gauche, gap partagé droit)`.

Le signal le plus net sur les 15 zéros est donc :

`sign(DeltaT_right-DeltaT_left) = -sign(g_right-g_left)`

pour les 12 cas stricts sur 12.

Von Mangoldt confirme exactement ces gaps métriques via la reconstruction canonique. La lecture plus riche `deltaPsi` conserve l'anti-direction dans 12/13 cas et révèle l'effet supplémentaire des puissances premières.

## Frontière

Cette expérience est strictement limitée aux quinze vrais zéros E44/E45. Elle n'utilise aucune autre collection de zéros. Le résultat structurel conservé est le recouvrement exact des transports sur ces quinze membres et la reconstruction von Mangoldt exacte des arêtes canoniques une fois celles-ci localisées.