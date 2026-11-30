# Consécutivité, cellules modulo 6 et variation des poids : raffinement

Complément du 24 octobre 2026, base `2d678dc3`. Aucune piste antérieure supprimée. Analyse théorique universelle, sans campagne numérique. Les démonstrations ci-dessous sont sur papier ; leur formalisation et leurs axiomes restent à vérifier. Aucun nouveau gain d'exposant du reste collectif n'est revendiqué.

## 1. Deux quotients différents, deux identités compatibles

Pour un premier p>3, écrire p=6q+s avec s∈{−1,+1}. Ici q=(p−s)/6, donc q=floor((p+1)/6). Pour deux premiers p<p' et a=(s−s')/2, définir

- k_cell=q'−q, progression entre cellules ;
- k_rem=floor((p'−p)/6), quotient euclidien de l'écart.

Alors, exactement,

g=p'−p=6 k_cell−2a=6 k_rem+3a²+a,

k_cell=k_rem+(a²+a)/2=k_rem+1_{a=1}.

La nouvelle formule ne contredit donc pas celle des plans précédents ; elle change la définition de k. Les maintiens exigent k_cell=k_rem≥1 ; 1→5 exige k_cell≥1 mais k_rem≥0 ; 5→1 permet k_cell=k_rem=0. Éviter les soustractions naturelles tronquées dans Lean : justifier q≤q' ou commencer dans ℤ.

Pour toute succession, Σg=6(q_N−q_m)−(s_m−s_N). Cette identité décrit la progression et la correction orientée ; elle ne borne pas les traversées de cellules. La question quantitative reste la relation entre ces traversées et les masses logarithmiques authentiques.

## 2. Consécutivité : certificat exact de couverture des composites

Avec p<q premiers et p>3, la consécutivité équivaut à

∀m∈ℕ, p<m<q ⇒ ∃d∈ℕ, d premier ∧ d|m ∧ d²≤m.

Sens direct : un entier composé m>1 possède un plus petit facteur premier d et d²≤m. Sens inverse : un tel facteur est strictement inférieur à m, donc m n'est pas premier. Les hypothèses d'ordre et m>1 sont nécessaires au raisonnement.

Il suffit de vérifier les candidats m≡1 ou 5 (mod 6) : tous les autres m>3 ont 2 ou 3 pour diviseur propre. Pour les candidats copremiers à 6, le certificat d est nécessairement ≥5. Cette réduction est universelle et ne fixe pas la longueur d'une excursion.

**Donnée à conserver :** un certificat quelconque n'est pas unique. Pour sommer sans double comptage, choisir le plus petit facteur premier. Les classes

C_d(p,q)={m : p<m<q, d|m, d²≤m, aucun premier e<d ne divise m}

forment une partition disjointe des composites intermédiaires lorsque d parcourt les premiers. La consécutivité dit qu'elles couvrent tout l'intervalle intérieur. Cela élimine les sauts qui franchissent un premier oublié ; cela ne fournit pas encore une borne de déficit logarithmique.

Une somme de nombres de multiples de d sans les exclusions des plus petits facteurs surcompte les composites. Ne pas transformer un recouvrement en partition, ni des poids positifs de certificats en annulation signée sans identité supplémentaire.

## 3. Renforcement de G1–G3 : borne par un seul maximum

Pour N≥1, s_0,…,s_N∈{−1,+1}, a_n=(s_n−s_(n+1))/2 et des poids réels w_0,…,w_(N−1), l'identité exacte est

H=Σ_{n<N}a_n w_n
 = (s_0w_0−s_Nw_(N−1)+Σ_{1≤n<N}s_n(w_n−w_(n−1)))/2.

Donc

|H|≤(|w_0|+|w_(N−1)|+Σ_{1≤n<N}|w_n−w_(n−1)|)/2.

Réutiliser `GrammarChannelAudit.weighted_coboundary`, ou le bilan pondéré du cadrage prioritaire. N=0 se traite à part par somme vide ; ne pas utiliser un indice terminal négatif.

Si les poids sont non négatifs et unimodaux (croissants jusqu'à un maximum M, puis décroissants), alors

Σ_{1≤n<N}|w_n−w_(n−1)|=2M−w_0−w_(N−1).

En substituant, on obtient la nouvelle borne affinée :

**G4 : |Σ a_n w_n|≤M.**

Elle n'exige ni retour à l'état initial ni égalité du nombre d'orientations croisées. Elle est optimale pour les chemins abstraits : un unique changement d'orientation positive à un indice de poids maximal, avec des maintiens ailleurs, atteint M. Ce constat n'affirme pas la réalisation de ce chemin avec ces poids par les vrais premiers.

### Instanciation authentique

Fixer X>3. Sur 3<t≤X, w_X(t)=log(t)(X−t) est non négatif et

w'_X(t)=X/t−1−log t,
w''_X(t)=−X/t²−1/t<0.

Sa dérivée décroît, donc la restriction à toute suite croissante de premiers de cet intervalle est unimodale (éventuellement entièrement décroissante). Ainsi

|M_15(X)−M_51(X)|≤max_{p pondéré} log(p)(X−p)≤X log X.

Si aucun premier n'est pondéré, le membre gauche est nul. Si l'on conserve les événements après X avec le poids à partie positive, ils ajoutent des zéros ; vérifier la même convention dans le module actif.

Cette preuve améliore les constantes des bornes G2–G3 annoncées (2 ou 3 maxima) et retire la condition de retour de la version appariée. Elle ne change pas l'ordre O(X log X), ne borne pas M_15+M_51 ni la somme des quatre secteurs, et ne donne aucun nouvel exposant du reste. « Uniforme » signifie ici indépendant du nombre de transitions à X fixé ; la borne croît avec X.

## 4. Ne pas changer silencieusement le reste étudié

Le texte reçu pose A(X)=Σ_{p<X}log p (X−p). Le plan utilise déjà A pour la masse de Mangoldt complète. Dans ce complément, nommer la première A_prime et son défaut D_prime=A_prime−X²/2. Conserver A_full=Σ_{n<X}Λ(n)(X−n), E_full=A_full−X²/2.

Alors E_full=D_prime+P_power, où P_power est la contribution des puissances premières d'exposant ≥2. Le module `PrimeTransitionDecomposition.lean` définit `primePart`, `powerPart`, prouve `primeMass_split` et, pour N≥1, `powerPart_le : powerPart N≤2N sqrt(N) log(N)`.

La cible |D_prime|=O_ε(X^(3/2+ε)) exige une preuve indépendante ; cette correction de puissances est absorbable à tout epsilon positif après ajustement des constantes. Pour une borne sur les entiers seulement, utiliser le raccord réel existant au lieu d'omettre l'interpolation. La consécutivité ne doit pas conduire à éliminer les puissances de la formule explicite.

## 5. Route concrète : couverture des composites → identité de masse

Pour X≥9, poser Y=√X et P_Y=∏_{d≤Y, d premier}d. Pour un entier Y<n≤X, on a exactement

1_{n premier}=1_{gcd(n,P_Y)=1}=Σ_{d|gcd(n,P_Y)}μ(d).

Justification : tout composé n≤X a un facteur premier ≤√n≤Y ; un premier n>Y n'a aucun tel facteur. L'identité de Möbius produit l'indicatrice de coprimalité, sans hypothèse sur ses sommes partielles.

Avec w_X(n)=log(n)(X−n), l'interversion de sommes finies donne

A_prime(X)=Σ_{p≤Y, p premier}w_X(p)
          +Σ_{d|P_Y}μ(d) Σ_{Y<n≤X, d|n}w_X(n).

Les conventions <X et ≤X sont équivalentes ici car w_X(X)=0. Cette formule conserve exactement les exclusions et leurs intersections. C'est une identité globale paramétrée par tout X, pas un protocole de calcul sur des échantillons.

**Tentative à mener :** raccorder cette somme aux quatre secteurs et aux excursions, et examiner si l'ordre de succession fournit un contrôle de ses contributions signées après centrage. La sélection du successeur dans une masse sectorielle ajoute la condition « aucun premier intermédiaire » ; ne pas prétendre que la seule indicatrice ci-dessus encode déjà cette relation de paire.

Le pas encore manquant est une inégalité sur la somme signée des poids de multiples, après soustraction du fond et ajout des petits premiers. Prendre séparément les valeurs absolues détruit les exclusions. Il faut isoler un résidu effectivement estimable, puis comparer à la route factorielle intégrée R2. Ne pas renommer toute la somme résiduelle « potentiel contrôlé ».

## 6. Corrections des témoins et portée de l'analyse

Le premier tableau de triplets du texte reçu comporte des omissions de premiers intermédiaires ; son tableau rectifié ne peut pas servir à valider rétroactivement le premier. La distinction huit chemins/sept classes est déjà démontrée sans témoins dans `E359_SEVEN_VS_EIGHT_COMPOSITION_AUDIT_20261024.md`.

Des certificats exacts de primalité et de consécutivité pour un triplet constituent une preuve d'existence finie, pas une extrapolation. Ils ne sont toutefois pas nécessaires à la nouvelle borne G4 et aucune énumération n'est lancée ici. Si Luna formalise ces témoins, leur conclusion se limite à la réalisation des huit chemins de longueur deux, jamais à une répétabilité arbitraire ni à une stabilité des masses.

Le télescopage n'est pas invalidé comme simple représentation : il reste un mécanisme exact de stabilité orientée. Ce qui reste ouvert est sa transmission au défaut complet. Aucun des ajouts ne retire les pistes de familles, méta-patterns, phase, énergie ou potentiel enrichi.

## 7. Travail Luna et critères de sortie

1. Vérifier dans les modules actifs les conventions de k, puis formaliser leur conversion sans dupliquer une identité existante.
2. Priorité courte : obtenir G4 en composant la sommation par parties existante et la variation d'une suite unimodale ; l'instancier aux poids authentiques. Afficher séparément le gain de constante et l'absence de gain d'exposant.
3. Formaliser le critère de consécutivité et sa partition par plus petit facteur ; retrouver les lemmes de primalité de la toolchain avant d'en écrire des copies.
4. Raccorder la couverture aux masses par l'identité de §5 et la route R2. Produire une tentative d'estimation avec résidu exact ; rechercher ce que les compositions grammaticales ajoutent réellement à cette estimation.
5. Ne transporter vers les zéros que les bornes indépendantes obtenues. Conserver le registre des tentatives et les contrôles d'axiomes/build du prompt prioritaire.

Statut de cette publication : nouvelle amélioration de constante démontrée sur papier ; conventions conciliées ; cause de sélection par consécutivité explicitée ; aucune nouvelle preuve Lean ni fermeture RH annoncée. Aucun build relancé pour ces seuls documents.
