# Astra → Luna : travaux mathématiques exécutables

Base relue : `f106522c8b9cc65b9a8b23212bbc39d163927179`, main.
Ce document cadre l'exécution du prompt « REPRISE IMMÉDIATE DE LA RECHERCHE CAUSALE » ; il complète les plans, il ne les remplace pas. Lire le directeur, le protocole, la matrice, la validation et les sections 1–18 du plan global intégralement. Exécuter les démonstrations ci-dessous, pas une nouvelle synthèse des plans.

## 0. Correction de méthode et comptabilité

Le précédent chiffre « une cause complète et environ quatre mécanismes » n'est pas un inventaire exhaustif. Une chaîne complète actuellement vérifiée produit le support fréquentiel non borné. Les faits arithmétiques internes, l'ordre, les cellules et le schéma miroir ne doivent pas être comptés comme autant de causes PREMIERS → ZÉROS.

Corriger chaque ligne de ROOT_CAUSE_MASTER_MATRIX.md : source exacte, signature entière, axiomes, A/B/C/D, portée du résultat, liberté supprimée, indépendance, compilation. Ajouter « NON AUDITÉ » lorsque la signature n'a pas été vérifiée. Le classement CAUSE DÉMONTRÉE exige une contrainte spectrale issue d'une donnée première indépendante. Un lemme abstrait valide peut être un mécanisme partiel dans cette grille.

Corrections précises : `arithmetic_frequencies_unbounded` est dans le TDD, pas GeneratedFrequency. `consecutive_successor_unique` est une conséquence d'ordre. `prime_gap_joint_synchronization` est une égalité collective ; elle ne démontre pas à elle seule l'impossibilité de toute affectation locale. Les lignes de type « excursions / aires » sans nom Lean ne sont pas des preuves compilées. Les comptages par expressions régulières ne certifient aucun nombre sémantique de théorèmes. Ne pas compter plusieurs lemmes d'une même chaîne comme des causes indépendantes.

## 1. Priorité immédiate : poids et pôles, avec les signes exacts

Sources locales vérifiées : `RHV3Lean/Objects/ZetaLogDerivVonMangoldt.lean`, `Terminal/SpectralUniqueness.lean`, `ArithmeticReading.lean`, `RemainderRepresentation.lean`, `ClosureRoutes.lean`.

Réutiliser `negLogDeriv_riemannZeta_eq_LSeries_vonMangoldt` (Re s>1), `tendsto_mul_neg_logDeriv_riemannZeta_zero`, `tendsto_mul_neg_logDeriv_riemannZeta_pole`. Examiner leurs signatures avant instanciation.

Poser D(s)=Σ Λ(n)n^(−s) sur Re s>1. Alors D=−ζ'/ζ. Si ζ(s)=(s−ρ)^m h(s), h(ρ)≠0, on obtient exactement

    D(s)=−m/(s−ρ)−h'(s)/h(s).

Au pôle s=1 de ζ, le résidu de D est +1. Au zéro ρ, il est −m, avec m entier strictement positif. C'est une contrainte sur les poids, pas sur Re ρ. Le caractère réel et positif de Λ donne D(conj s)=conj D(s) sur le domaine initial puis sur le prolongement ; ne pas en déduire seul la réflexion ρ↦1−conj ρ, qui utilise l'équation fonctionnelle.

**Travail Lean concret** : composer la représentation arithmétique et la récupération des poids ; réutiliser `SpectralRepresentation.fibre_balance`, `contains_member`, `no_intruder`, `recovers_member`. Déterminer si les coefficients non nuls de toute PrimeSignalRepresentation sont exactement −m aux vrais points. Si déjà compilé, publier la chaîne A→D et ses axiomes, sans dupliquer le théorème. Cette route pourrait ajouter une cause distincte au registre : absence de liberté sur les poids à support fixé. Elle ne fournit aucune nouvelle localisation radiale.

## 2. Opérateur global : préciser le quotient avant de parler d'injectivité

Définir S(Z)(x)=Σ_i w_i Perron.f(x,z_i), x>1, avec les conditions de sommabilité, de localité finie et Re z_i≤1 du dépôt. Ne pas substituer le noyau non lissé x^z/z au noyau compilé.

Les structures indexées ne sont pas littéralement uniques : reparamétrer les indices, ou ajouter des indices de poids nul, conserve S. Formuler l'injectivité sur le support actif pondéré, à réindexation près, ou comme égalité des poids agrégés en chaque point. L'injectivité de `point` dans la structure ne supprime pas les poids nuls.

**Déduction attendue** : égalité des fonctions complètes → différence de représentations → unicité des séries → égalité des poids en chaque point. Réutiliser `cpow_series_fibre_sum_zero` et `cpow_series_unique` pour la différence ; vérifier localité finie de l'union et convergence. Ne pas déclarer l'injectivité du quotient avant sa preuve.

**Test de suffisance** : même l'application injective identité (a,b)↦(a,b), suivie de l'observation partielle (a,b)↦a, laisse b libre. L'analogue spectral est l'information perdue quand on ne lit qu'une portée ou une fréquence. Un tel contre-modèle est logique, pas un spectre authentique.

## 3. Transformée du canal commun : calcul préparatoire exact

Conventions continues pour x≥1 :

    ψ(x)=Σ_{n≤x}Λ(n), Rψ(x)=ψ(x)−x,
    A(x)=Σ_{n<x}Λ(n)(x−n)=∫₁ˣ ψ(t)dt,
    E(x)=A(x)−x²/2.

Les termes d'extrémité n=x ont poids nul ; ψ est pris à droite. E(1)=−1/2. Pour Re s>1, en justifiant Fubini et les intégrations :

    D(s)=s∫₁∞ ψ(x)x^(−s−1)dx,
    D(s)−s/(s−1)=s∫₁∞ Rψ(x)x^(−s−1)dx,
    ∫₁∞ E(x)x^(−s−2)dx=D(s)/(s(s+1))−1/(2(s−1)).

Vérification directe du noyau : ∫ₙ∞ (x−n)x^(−s−2)dx=n^(−s)/(s(s+1)). Le fond −x²/2 donne −1/(2(s−1)). Ne pas oublier ces facteurs : ils commandent l'exposant de fermeture.

**Première implication manquante** : une propriété arithmétique doit assurer une représentation holomorphe de D(s)−s/(s−1) pour Re s>1/2. Une convergence normale locale de l'intégrale suffirait. La prolongation holomorphe sur ce demi-plan est déjà une condition de type RH ; elle ne doit pas être postulée comme cause indépendante. Une intégrale absolument convergente est un critère suffisant, pas une condition nécessaire de toute continuation analytique.

Pour |E(x)|≤C x^(1+α), l'intégrale converge absolument pour Re s>α ; prouver aussi la domination uniforme sur compacts pour l'holomorphie. Les puissances de log venant des dérivées sont absorbées par une marge strictement positive. Une preuve pour tous ε>0 avec α=1/2+ε exclurait les pôles de partie réelle >1/2. La symétrie compléterait ensuite l'alignement.

**Livrable** : déterminer si ces interfaces sont déjà présentes ; sinon formaliser uniquement l'interface manquante. Écrire séparément la proposition arithmétique non prouvée. `remainder_growth_of_blocks` fournit déjà la conversion d'une borne sur |primeMass N−N²/2| vers le reste lissé, avec les constantes et le passage à tout réel x>1.

## 4. Route indépendante à essayer : diviseurs et masses exactes

Identité de départ pour chaque entier n≥1 : Σ_{d|n}Λ(d)=log n. Par sommation universelle, pour N≥1 :

    log(N!)=Σ_{d≤N}Λ(d) floor(N/d),
    N Σ_{d≤N}Λ(d)/d−log(N!)=Σ_{d≤N}Λ(d){N/d}.

Les poids sont positifs et 0≤{N/d}<1. Donc le dernier terme est compris entre 0 et ψ(N). Cela donne une contrainte authentique sur une masse pondérée ; cela ne donne pas automatiquement un gain critique sur E.

**Première tentative** : rechercher ces identités dans Mathlib et la base, démontrer les raccords absents. Décomposer les termes par quotient floor(N/d) et conserver le terme fractionnaire exact. Chercher une annulation après centrage et sommation intégrée, sans attribuer un signe favorable aux termes croisés sans preuve.

**Deuxième tentative** : inversion de Möbius Λ(n)=Σ_{d|n}μ(d)log(n/d), d'où

    A(N)=Σ_{dk<N} μ(d) log(k)(N−dk).

Les sommes sont finies universelles, k,d≥1. Séparer une partie explicitement sommable et le reste signé. La majoration par |μ| détruit la compensation : mesurer l'exposant réellement obtenu. Toute nouvelle estimation de somme de μ doit être démontrée ; une borne critique de sa somme peut réintroduire RH.

**Résultat attendu** : une nouvelle inégalité ou un échec explicite avec le terme exact restant. Ne pas inventer une annulation issue du seul modulo 6.

## 5. Test quantitatif des corrélations : seuil exact à viser

Une condition potentiellement exploitable est, pour tout X≥1,

    ∫_X^(2X) |E(x)|² dx ≤ Cε X^(4+2ε).

Cauchy–Schwarz donne ∫_X^(2X)|E|≤sqrt(Cε) X^(5/2+ε). Le bloc de la transformée est alors majoré par une constante fois X^(1/2+ε−Re s). La série sur X=2^j converge si Re s>1/2+ε. Les blocs sont symboliques universels, jamais un échantillon.

Cette condition est une **cible suffisante non acquise**, potentiellement déjà de force RH. Le travail nouveau est de développer le carré à partir des Λ et de contrôler les corrélations, pas de prouver encore son implication vers RH. Conserver exactement les diagonales, les termes croisés et le fond. Une borne uniforme moins forte est publiable avec son exposant réel.

**Contre-modèle de suffisance** : pour b(n)=c>0, la masse A_b(N)=cN(N−1)/2 vérifie Δ²E_b=c−1 et E_b(N)=(c−1)N²/2−cN/2. Une suite d'états binaires alternés possède en parallèle un bilan orienté borné. Cela réfute la suffisance « positivité + seconde différence + alternance » pour contrôler le canal commun. Ce modèle ne satisfait ni primalité authentique ni identité des diviseurs : cette dernière est précisément une donnée supplémentaire à exploiter.

## 6. Géométrie : deux contre-modèles et une vraie donnée possible

À r>0 fixé, pour tout M≥0 choisir T=π(M+1)/r. Alors rT/π=M+1. Aucune borne indépendante sur la portée ne découle de r seul. Formaliser cette obstruction si elle n'existe pas déjà ; ne pas engager une longue formalisation des cellules avant une observable indépendante.

Les contacts entiers vérifient u+jv=(u+kv)+(j−k)v. Il s'agit d'une reparamétrisation, pas d'une nouvelle Tour physique. Dans la branche canonique β,T>0, 0<u<v/2 : les translations non nulles de v sortent de cette branche. La branche élimine donc cette ambiguïté d'écriture, mais elle ne sélectionne pas un β unique parmi les β positifs. Si les étages sont naturels et la Tour possède un contact initial, préserver le bord : une translation ne conserve pas automatiquement la même demi-suite.

La voie réellement indépendante passe par le pôle et son résidu déterminés par la transformée entière. Dans le canal non lissé, un point ρ porte −m x^ρ/ρ ; après normalisation, son coefficient complexe est −m/ρ. Dans le canal lissé, le facteur est −m/[ρ(ρ+1)]. Les phases des deux canaux diffèrent. Ne pas employer arctan(T/β) comme phase du canal lissé sans la conversion exacte.

**Déduction utile à auditer** : à point spectral fixé, l'unicité des résidus supprime la liberté d'une phase ou d'une amplitude arbitraire indépendante du point. Elle ne supprime pas la liberté de sa partie réelle. Classer cette distinction dans la matrice et ne pas compter phase et amplitude comme deux causes indépendantes si elles dérivent du même résidu.

## 7. Succession et conservation ON : obligations précisément quantifiées

Réutiliser le besoin global ∀B∃T>B. L'exclusion d'une nouvelle arrivée dans une fibre déjà occupée demande une propriété additionnelle de cette fibre ; sa cardinalité un universelle est déjà un candidat de force RH. Une suite strictement croissante peut satisfaire T(n+1)−T(n)>b(n) pour n'importe quelle suite b≥0, par récurrence T(n+1)=T(n)+b(n)+1. L'ordre ne fournit aucune modération.

Pour la cible J_E=0⇒J_L=0 : toute loi J_L=A J_E+R exige une preuve indépendante R=0 sur J_E=0. Définir R par soustraction ne progresse pas. Le schéma miroir n'élimine pas ce résidu : `mirrored_successor_iff_on` identifie exactement son obligation d'admissibilité.

Conserver les routes précédentes : les résultats des paquets 1–5 peuvent apporter une propriété du signal complet ; tenter alors son transfert au membre suivant, en explicitant l'isolement et le complément infini. Si aucun transfert nouveau n'est obtenu, annoncer zéro obligation terminale éliminée. Aucune contradiction OFF ne doit être cherchée en effaçant sa contribution ; son non-effacement est déjà acquis.

## 8. Exécution autonome, livrables et arrêt scientifique

Travailler sur main, sans reset, branche, suppression ni force-push. Aucun calcul numérique ou fenêtre empirique. Ordre des tâches : corriger le registre ; auditer poids/résidus et quotient ; travailler diviseurs et masse commune ; raccorder la transformée ; traiter les contre-modèles de phase/incidence ; réexaminer ON avec uniquement les contraintes nouvelles.

Pour chaque paquet produire source/signature, calcul, tentative effective, contre-modèle ou preuve, axiomes, liberté éliminée et prochain but. Ne pas ajouter des TDD qui ne font que renommer une équivalence. Compiler tout nouveau fichier individuellement, puis lake build RHV6Fresh après modification Lean. Journaliser le code retour et les erreurs historiques ; contrôler sorryAx. Préserver les logs précédents et les corrections documentaires par ajouts explicites.

Livrer `ASTRA_LUNA_CAUSAL_EXECUTION_RESULTS.md`, la matrice corrigée, les TDD réellement utiles et les journaux. Publier les résultats vérifiés sur main. Aucune fermeture RH annoncée tant que le majorant indépendant ou la conservation exhaustive ON n'est pas prouvé sans sorryAx. Si les travaux n'obtiennent qu'une réduction exacte, nommer la dernière inégalité non prouvée et son lien éventuel avec RH.

Statut de ce cadrage : calculs symboliques préparatoires et signatures sources repérées ; pas de nouveaux théorèmes Lean annoncés. Les validations et preuves nouvelles sont la mission d'exécution de Luna. Aucun chiffre de probabilité de fermeture n'est justifié ; la priorité reflète la proximité des preuves et l'indépendance des données.
