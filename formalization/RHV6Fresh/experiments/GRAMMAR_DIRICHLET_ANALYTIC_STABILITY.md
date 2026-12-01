# Stabilité analytique — preuves et causalités T1–T2

24 octobre 2026. Base : `11d72ca8`. Démonstrations mathématiques, à formaliser par Luna. Aucune holomorphie nouvelle n'est déclarée compilée. Ce texte corrige explicitement la mention de « convergence normale » de la série originale dans l'audit précédent, sans supprimer cet audit.

## T1 : preuve complète avec contrôle de queue

Énumérer tous les premiers >3 par p₀<p₁<… et coder leurs résidus par sₙ∈{−1,1}. Poser aₙ=(sₙ−sₙ₊₁)/2. Pour tous m≤j,

`A_m(j)=Σ_{n=m}^j a_n=(s_m−s_(j+1))/2`, donc `|A_m(j)|≤1`.

La cause de cette borne est la continuité des états entre deux arêtes, non leur fréquence observée. L'infinitude des premiers garantit pₙ→∞ ; l'infinitude des changements n'est pas nécessaire à T1.

Fixer un compact K du demi-plan Re z>0. Choisir δ>0 et R tels que Re z≥δ et |z|≤R sur K. Pour t≥5, avec la puissance définie par exp(−z log t),

`f_z(t)=log(t)t^(−z)`,

`f'_z(t)=t^(−z−1)(1−z log t)`,

`|f'_z(t)|≤t^(−δ−1)(1+R log t)`.

La fonction f_z tend vers zéro à l'infini. La somme finie d'Abel est

`Σ_{n=m}^M a_n f_z(p_n)`

`= A_m(M)f_z(p_M)+Σ_{n=m}^{M−1} A_m(n)(f_z(p_n)−f_z(p_(n+1)))`.

Or `|f_z(p_M)|≤∫_{p_M}^∞|f'_z(t)|dt`. Les intervalles entre premiers sont disjoints. Par conséquent, pour tous M≥m et z∈K,

`|Σ_{n=m}^M a_n f_z(p_n)|`

`≤∫_{p_m}^∞ t^(−δ−1)(1+R log t)dt`

`=p_m^(−δ)[1/δ+R log(p_m)/δ+R/δ²] → 0`.

Ce critère de Cauchy est uniforme sur K. Les sommes partielles sont entières ; leur limite H est holomorphe sur Re z>0 par le théorème de convergence localement uniforme des fonctions holomorphes. Pour Re z>1, la convergence absolue permet l'identification avec D₁₅−D₅₁.

**Correction de terminologie :** la série originale converge localement uniformément ; sa convergence normale, qui demanderait une somme de normes, n'est pas établie par cet argument. La série transformée d'Abel est normalement convergente localement grâce à l'intégrale de variation. Ne pas demander à Lean de prouver la mauvaise assertion.

**Causalité complète au niveau du canal :** continuité des états → primitives orientées bornées → contrôle uniforme des queues pondérées → absence de singularités de H dans Re z>0. Ce mécanisme élimine des singularités du canal orienté, pas des zéros de ζ. Il fonctionne même sur toute suite strictement croissante non bornée de positions ≥5 munie d'états binaires : la consécutivité n'est pas utilisée pour le gain analytique.

Conséquence supplémentaire précise : si les deux secteurs croisés possèdent des prolongements méromorphes sur un même domaine connexe de Re z>0 raccordé à Re z>1, leurs parties principales y sont identiques. C'est parce que leur différence est holomorphe. L'existence séparée de ces prolongements n'est pas démontrée ; l'égalité de leurs singularités éventuelles n'annule pas leur somme.

## T2 : séparation par le support multiplicatif

Pour un compact K⊂{Re z>1/2}, choisir δ>1/2 inférieur aux parties réelles de K. Alors

`Σ_p Σ_{k≥2} sup_K |log p · p^(−kz)|`

`≤ (1−2^(−δ))^(−1) Σ_{n≥2} log n · n^(−2δ) < ∞`.

La dernière convergence résulte du test intégral, puisque 2δ>1. Chaque terme est entier ; le critère de Weierstrass donne la convergence normale locale et l'holomorphie de Q. La double sommation est justifiée par cette domination.

**Cause :** l'exposant multiplicatif k≥2 donne le facteur p^(−2δ), puis la série géométrique contrôle toutes les puissances restantes. Il ne s'agit pas d'une compensation grammaticale. Cela interdit que Q crée ou annule un pôle dans Re z>1/2.

Sur Re z>1, l'identité d'Euler–Mangoldt donne exactement

`−ζ'/ζ=C_D(z)+log 2·2^(−z)+log 3·3^(−z)+Q(z)`,

où C_D est la somme des quatre secteurs, chaque premier source >3 étant compté une fois, même si son successeur dépasse un seuil utilisé ailleurs. Les termes de première puissance 2 et 3 sont entiers ; toutes leurs puissances supérieures sont dans Q.

Par cette identité, C_D possède un prolongement méromorphe sur Re z>1/2. **Méromorphe n'est pas holomorphe.** À un zéro ρ dans ce domaine, son résidu est −m(ρ), car les autres termes sont holomorphes. Au point 1 son résidu est +1. Le verrou est donc la régularité de `C_D−1/(z−1)`, non l'existence de son prolongement méromorphe.

## Ce qui reste ouvert

T1 contrôle une différence ; T2 retire une correction régulière. Ni leur addition ni l'unicité spectrale n'interdisent un pôle du canal commun. La nouvelle obligation doit être une estimation indépendante du commun, ou une représentation holomorphe indépendante de son défaut centré. Les statuts Lean et les travaux concrets sont dans le prompt causal d'exécution associé.
