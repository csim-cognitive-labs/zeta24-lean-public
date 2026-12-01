# Canal commun : calcul multiplicatif préparé et obligation isolée

24 octobre 2026. Les identités suivantes sont démontrées sur papier. Elles ne sont pas annoncées nouvelles dans la littérature ni compilées dans Lean. Elles fournissent un objet explicite à Luna, au-delà d'une demande générale de « stabilité ».

## Y1 — Partition unique, avec poids quelconque

Pour X≥5, tout composé n<X copremier à 6 s'écrit de manière unique n=dm, où d≥5 est son plus petit facteur premier, m≥d, et aucun premier ℓ<d ne divise m. Réciproquement chaque paire ainsi décrite donne un composé copremier à 6 dont le plus petit facteur est d. La condition m≥d évite de compter les premiers eux-mêmes.

Pour toute fonction h sur les entiers concernés,

`Σ_{5≤n<X, gcd(n,6)=1}h(n)`

`=Σ_{3<p<X}h(p)+Σ_{d≥5 premier, d²<X} Σ_{d≤m<X/d, ∀ℓ<d premier, ℓ∤m}h(dm)`.

Preuve : la bijection précédente partitionne exactement l'ensemble fini. Aucun recouvrement, aucune indépendance probabiliste et aucun signe de Möbius négligé. L'identité vaut aussi en restreignant n à chaque intervalle d'un séjour ou d'une excursion.

En prenant `h(n)=log n (X−n)`, le premier terme à droite est exactement la masse commune C(X) des quatre transitions, dont le type est défini par le vrai successeur. Poser U_X pour la somme sur les candidats et B_X pour la double somme composite. Alors

`C(X)=U_X−B_X`,

`E_full(X)=U_X−B_X+boundaryPart(X)+powerPart(X)−X²/2`.

Aux réels, les deux corrections désignent les sommes explicites correspondantes ; aux entiers, les identifier aux définitions Lean existantes. Cela est une décomposition arithmétique indépendante des zéros, pas une borne de B_X ou de son défaut centré.

**Effet causal :** l'unicité de la factorisation interdit de redistribuer arbitrairement les certificats de composité et fixe tous leurs poids. Elle ne prouve pas que leur somme est proche du fond nécessaire. La seule partition des composites ne contient pas le type du successeur ; pour contraindre P, il faut conserver la donnée d'adjacence en plus de cette partition.

## Y2 — Version analytique explicite du même mécanisme

Pour Re z>1, écrire

`F₆(z)=(1−2^(−z))(1−3^(−z))ζ(z)`,

`U(z)=−F₆'(z)=Σ_{n≥2, gcd(n,6)=1} log n · n^(−z)`.

Pour chaque premier d≥5, poser

`R_d(z)=ζ(z)∏_{ℓ<d, ℓ premier}(1−ℓ^(−z))−1`.

Le produit est fini. Dans le domaine initial, R_d est la série des entiers m>1 sans facteur premier <d ; ces entiers sont automatiquement ≥d. Ainsi

`B(z)=Σ_{d≥5 premier} −(d^(−z)R_d(z))'`

`=Σ_{d≥5 premier}Σ_{m≥d, m sans facteur premier <d} log(dm)(dm)^(−z)`.

La bijection Y1 et la domination par `Σ_{n≥2}log n·n^(−σ)` justifient les échanges et les dérivations localement dans Re z>1. On a exactement

`C_D(z)=U(z)−B(z)`.

Les contraintes multiplicatives sont maintenant explicites dans R_d : ce n'est pas un B défini comme U−C_D. Mais l'égalité seule ne garantit aucun gain de domaine. Chaque terme à d fixé admet une expression méromorphe ; cela ne permet pas de prolonger la somme infinie sur d. Tout passage au-delà de Re z=1 exige un nouveau contrôle uniforme de cette somme après centrage.

Le coefficient de (z−1)^(−2) de U est 1/3, puisque F₆ a résidu 1/3. Le prolongement méromorphe de C_D, obtenu via T2, a seulement le pôle simple +1 en 1 et les pôles éventuels aux zéros. Il s'ensuit que le prolongement méromorphe de B=U−C_D doit porter la partie principale

`1/[3(z−1)²]−1/(z−1)`.

Cette partie principale est une conséquence exacte du raccord, pas une nouvelle preuve d'estimation arithmétique. Les valeurs absolues séparées de U et B détruisent précisément cette annulation.

## Y3 — Tentative d'estimation réellement exécutée sur papier

Fixer Y≥5, indépendamment de z. Dans la queue d>Y, tout entier composé dm vérifie dm>Y². Pour σ>1,

`|B_{>Y}(z)|≤Σ_{n>Y²}log n · n^(−σ)`.

La bijection assure l'absence de multiplicité cachée. Pour Y assez grand à σ fixé, la comparaison intégrale donne l'ordre

`O_σ(Y^(2−2σ)(1+log Y))`.

Ce majorant ne fournit pas de convergence pour σ≤1 : la série de comparaison y diverge. Cela réfute l'étape de preuve « prolonger terme à terme puis sommer avec ce majorant », et ne réfute pas un prolongement par compensation.

**Obligation utile suivante :** regrouper la contribution des candidats et celle des facteurs minimaux AVANT la prise de normes, en conservant le pôle principal exact. Démontrer un contrôle de queues du regroupement sur les compacts d'un demi-plan plus grand. Ne pas postuler ce contrôle : s'il atteint Re z>1/2 pour le défaut commun, il a la force recherchée pour RH.

## Y4 — Trois essais distincts pour Luna

1. Appliquer Y1 aux deux poids log n et n log n sur les mêmes excursions. Tester si les différences des exclusions de petits facteurs donnent une estimation signée de `Xδ−μ`. Conserver le dernier bloc.
2. Dans Y2, couper les facteurs à Y symbolique, écrire le complément exact et comparer les produits finis pour d successifs. Une annulation entre produits doit avoir un budget uniforme ; ne pas utiliser la finitude de chaque produit comme budget de leur somme.
3. Relier Y1 à l'inversion factorielle `A(X)=Σ_{k≤X}μ(k)k B_factorial(X/k)` déjà préparée. Garder le facteur k et comparer les résidus SIGNÉS, sans confondre B_factorial avec B(z) ci-dessus. Exiger une contrainte nouvelle plutôt qu'une troisième définition du même reste.

Ces essais conservent R1–R4 et A–Z. Ils ne font intervenir ni β ni T. Le gain actuel est la localisation précise de la compensation multiplicative à démontrer ; aucun exposant nouveau n'est acquis.
