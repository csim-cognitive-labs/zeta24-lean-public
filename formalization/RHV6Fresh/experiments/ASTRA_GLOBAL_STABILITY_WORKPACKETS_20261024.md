# Stabilité globale : analyse et travaux exécutables Astra → Luna

> **Priorité corrective ajoutée :** lire d'abord [les compositions des quatre transitions vers la stabilité globale](FOUR_TRANSITION_GLOBAL_STABILITY_PRIORITY_20261024.md). L'automate authentique et son bilan pondéré deviennent le centre de l'investigation. R1–R4 ci-dessous restent intégralement conservés comme outils de cette recherche ; les routes multiplicatives et énergétiques doivent être raccordées à ses masses, séjours et excursions. La stabilité globale et la conservation ON sont les objectifs à prouver, non des conséquences déjà acquises de la seule cardinalité de l'alphabet.

Base examinée : `987f0d09`, `main`, 24 octobre 2026. Complément aux plans historiques, sans suppression. Ce document prépare les preuves ; les déductions sur papier ci-dessous ne sont pas annoncées comme de nouveaux théorèmes Lean compilés. Le prompt d'exécution associé est `LUNA_GLOBAL_STABILITY_EXECUTION_20261024.md`.

## 1. Décision scientifique et ordre de priorité

La stabilité orientée est acquise : elle contrôle une différence de potentiel, puis sa version pondérée en fonction de la variation des poids. Le travail porte désormais sur la masse commune centrée. Ni la stabilité orientée ni la rigidité des coefficients spectraux ne sont à redémontrer.

Ordre recommandé, selon la possibilité de produire une réduction vérifiable, et non une probabilité chiffrée de résoudre RH :

1. **R1 / A : transport des masses et partition en séjours**, en conservant tous les bords. Déterminer immédiatement ce que G1 donne réellement avec les nouveaux poids cumulés.
2. **R2 / B : reconstruction multiplicative exacte**, jusqu'au noyau intégré et à son résidu. C'est l'information authentique qui manque aux contre-modèles grammaticaux.
3. **R3 / E–F : énergie complète et transport Mellin direct d'une borne quadratique.** Cette voie évite une conversion ponctuelle potentiellement coûteuse ; elle devient prioritaire dès que R2 fournit un terme corrélé estimable.
4. **R4 / C–D : canaux et potentiel enrichi**, construits à partir des identités de R1–R2, avec contrôle indépendant des extrémités et du résidu. Ne pas commencer par deviner un potentiel sans ces données.
5. **G : registre causal**, mis à jour à chaque preuve, puis raccord terminal seulement après un gain indépendant.

Tous les paquets sont conservés. La priorité est celle des démonstrations utiles, pas celle d'une reformulation plus courte de RH. Toute somme ou tout intervalle ci-dessous est universellement quantifié, sans échantillonnage.

## 2. Acquis à réutiliser et corrections de périmètre

Les chemins Lean de production sont relatifs à `RHV6Fresh/Terminal/` depuis la racine Lake. Les noms suivants ont été relus dans le code ; leur utilisation exige encore le contrôle des axiomes de la composition effectivement retenue.

| Source et résultat | Hypothèses / sortie utile | Usage et limite |
|---|---|---|
| `PrimeTransitionDecomposition.primePart_four_transitions` (nom Lean `RHV6Fresh.primePart_four_transitions`) | tout entier N ; premiers = bord + quatre masses | partition exacte, pas majoration centrée |
| `primeMass_split`, `powerPart_le`, `boundaryPart_le` du même fichier | N≥1 pour la borne des puissances ; `powerPart ≤ 2 N sqrt(N) log(N)` ; bord ≤ `2 N log 3` | conserver les puissances ; coût absorbable avec tout epsilon positif |
| `PrimeCellError.primeMass_goal_split` | tout N ; défaut complet = `goalError + boundaryPart + powerPart` | **goalError n'est pas E complet** : il utilise seulement les premiers >3 |
| `goalError_in_cell`, `goalError_cell`, `goalError_cumulative` | indices et positions authentiques, bornes explicites dans les signatures | aires exactes, bords et séjour terminal ; ne pas transformer les identités en bornes |
| `PrimeGrammarQuantitative.windowResidual_eq` | a≤b ; somme de résidus = différence de positions moins différence de `rankTheta` | réutiliser pour tous indices, malgré le mot historique « window » |
| `experiments/TDD_GrammarChannelObstructions.lean`, `GrammarChannelAudit.weighted_coboundary` | toutes suites réelles s,w et tout n | sommation par parties déjà compilée |
| même fichier, `common_shift`, `positive_common_unbounded` | quatre masses abstraites | les différences seules ne contrôlent pas la somme ; pas un contre-modèle de premiers |
| `experiments/TDD_GrammarPotentialStability.lean` | potentiel ↔ trois conditions sur les arêtes ; télescopage et borne orientée | ne contient pas encore le sens « bornitude de tous mots ⇒ potentiel », ni tout G1–G3 |
| `experiments/TDD_AstraDivisorMass.lean` | identité de diviseurs et résidu fractionnaire positif ≤ somme Λ | ne fournit pas encore l'inversion factorielle intégrée |
| `PrimeBlockDecomposition.remainder_growth_of_blocks` | tous N≥2, `abs(primeMass N−N²/2) ≤ C N^(1+θ)` | croissance réelle du reste à exposant `max θ 0`, constantes explicites |
| `PrimeTransitionDecomposition.prime_blocks_zero_free_strip` | même borne pour `primePart` seulement | toute β ≤ `max θ (1/2)` ; puissances traitées dans la preuve |
| `RemainderExponent.mirror_pair_exponent_le` | borne globale réelle du reste à exposant θ | `max(β,1−β) ≤ θ` |
| `CompensationRigidity.compensation_closure_verdict` | véritable zéro OFF | non-effacement et exposant >1/2 ; pas la borne opposée |

Attention aux namespaces : les noms qualifiés par fichier dans la première colonne servent à localiser ; la plupart des déclarations sont directement dans `RHV6Fresh`.

Deux rectifications documentaires additives :

* L'audit précédent attribuait la formule `g=6k+3a²+a` à `PrimeTransitionDecomposition.lean`. Les déclarations relues dans ce fichier fournissent les masses et leurs partitions ; elles ne suffisent pas à justifier cette attribution. Retrouver ou formaliser séparément la décomposition des écarts avec son quotient entier et ses conventions.
* `SemanticGrammarHierarchy.lean` est situé dans `formalization/rh_gap_criterion/RhGapCriterion/`, pas dans le répertoire Terminal actif. Son contenu historique ne devient pas automatiquement un acquis importé de RHV6Fresh. Établir un raccord de définitions avant toute utilisation.

### Réemploi des expériences, sans nouvelle campagne

`grammar_channel_validation.md` et `GRAMMAR_CHANNEL_CLOSURE_REFINEMENT_20261023.md` conservent le diagnostic « effectifs croisés égaux, masses différentes ». Il motive la séparation des objets, pas une estimation universelle. `e355_results.json` conserve les conventions d'indices ; `e358_results.json` distingue couches canoniques et expérimentales ; `e359_results.json` conserve graphes et compositions observées ; `e363_results.json` distingue explicitement alternance démontrée, supports observés, reste non contrôlé et raccord supplémentaire non démontré. Réutiliser ces classifications et les contre-exemples historiques, sans recalculer les données.

L'audit `E358_CANONICAL_GRAMMAR_AUDIT.md` n'avait pas retrouvé de définition riche active de famille/méta-pattern. Cela ne prouve pas son absence dans toutes les anciennes bases : consulter le maître sémantique et le module historique, puis documenter l'équivalence ou l'écart. Une classe modulo 6 n'est pas renommée « famille » sans justification.

## 3. R1 — Transport exact vers les masses de séjour

Pour m<N, définir `W_j = Σ_{n=j}^{N−1} w_n`, donc W_N=0. De

`s_n = s_m − 2 Σ_{j=m}^{n−1} a_j`

et de la permutation de deux sommes finies, on déduit exactement

`Σ_{n=m}^{N−1} s_n w_n = s_m W_m − 2 Σ_{j=m}^{N−2} a_j W_{j+1}`.

Cela vaut même pour des s réels avec `a_j=(s_j−s_{j+1})/2`. Pour N=m+1, la somme double est vide. Formaliser d'abord sur `Finset.Ico`, ou avec longueur et décalage ; ne pas utiliser une soustraction naturelle susceptible de tronquer silencieusement les indices.

**Test de suffisance obligatoire.** Pour w_n≥0, W_j décroît. G1 appliqué à W_{j+1} donne une borne ≤W_{m+1} sur la somme orientée. Ce n'est pas une petite erreur : W_{m+1} est presque toute la masse. La borne directe `abs(Σ s_n w_n)≤Σ w_n` est même meilleure que la majoration naïve de l'identité précédente. Cette composition seule n'apporte donc aucun gain d'exposant.

Instancier avec `w_n(X)=log(p_n)(X−p_n)` pour les p_n<X. C'est la part première ; elle n'est pas `primeMass` avant ajout des puissances et des bords 2,3. Aux entiers, réutiliser `primeMass_split` et `primeMass_goal_split` plutôt qu'une nouvelle convention.

Partitionner exactement [m,N) en séjours maximaux de signe constant. Avec masses B_l≥0 et signe initial ε, les deux canaux sont

`masse commune = Σ_l B_l`,  `masse signée = ε Σ_l (−1)^l B_l`.

Le premier et le dernier séjour peuvent être tronqués par les extrémités. Ne pas les supprimer ; le découpage ne nécessite aucune borne de longueur des séjours. Apparier les séjours donne des différences `B_2j−B_(2j+1)`, mais les sommes `B_2j+B_(2j+1)` restent à contrôler après soustraction d'un fond exact.

**Premier but non tautologique :** obtenir, depuis la consécutivité et les diviseurs, une estimation des sommes de défauts des paires de séjours, avec leur moment de position. Une estimation de leurs seules différences ne suffit pas.

## 4. R2 — Factorielle, Möbius et noyau intégré

Pour X≥1, toutes les sommes suivantes portent sur les entiers positifs ≤X. Poser L(X)=log(floor(X)!). Alors

`L(X)=Σ_{n≤X}log n = Σ_{d≤X}Λ(d) floor(X/d) = Σ_{k≤X}ψ(X/k)`.

Preuve : appliquer `Σ_{d|n}Λ(d)=log n`, réordonner les paires (d,k) avec dk≤X. L'égalité aux entiers conserve n=X ; dans A son poids est nul.

L'inversion est

`ψ(X)=Σ_{k≤X} μ(k)L(X/k)`.

En substituant la première identité, le coefficient de ψ(X/r) est `Σ_{k|r}μ(k)`, nul sauf r=1. C'est une preuve finie universelle, pas un recours à une estimation de Mertens.

Poser, pour y≥1,

`B(y)=∫₁ʸ L(t)dt = Σ_{n≤y}(y−n)log n`.

L'intégration exacte de l'inversion donne le raccord utile

`A(X)=Σ_{k≤X} μ(k) k B(X/k)`,

`E(X)=Σ_{k≤X} μ(k) k B(X/k) − X²/2`.

Justification : sur 1≤t≤X, le terme d'indice k commence à t=k ; changement de variable t=ky, donnant le facteur **k**, à ne pas perdre. Aucun zéro n'entre dans ces définitions.

### Résidu explicite et échec de l'estimation naïve

Définir le noyau élémentaire

`H(y)=B(y)−(y² log(y)/2−3y²/4)`.

Des comparaisons intégrales pour log(n!) donnent `L(t)=t log t−t+O(log(2t))`, puis `|H(y)|≤C y log(2y)` pour y≥1, avec une constante absolue à expliciter et démontrer. Le terme constant de l'intégration est inclus dans H ; H(1)=3/4.

On obtient exactement

`E(X) = (X²/2) Σ_{k≤X} μ(k)/k · log(X/k)`

`        − (3X²/4) Σ_{k≤X} μ(k)/k − X²/2`

`        + Σ_{k≤X} μ(k) k H(X/k)`.

Ne pas appeler le dernier terme « petit ». Sa valeur absolue terme à terme est au plus

`C X Σ_{k≤X} log(2X/k) = O(X²)`.

La dernière égalité découle des comparaisons intégrales pour log(floor X!). Le facteur k interdit ici un gain automatique O(X log² X). Même la principale et le résidu doivent être conservés ensemble pour éviter de détruire une compensation.

**Tentative prioritaire :** découper symboliquement k≤K et k>K, avec 1≤K≤X, puis réarranger la queue via les diviseurs avant de prendre les valeurs absolues. Le premier segment a la borne explicite `C X K log(2X)` ; aucune borne favorable de la queue n'est acquise. Chercher un lien exact avec les masses et moments des séjours de R1. Si le raccord ne produit que la même expression E sous un autre nom, le déclarer.

Les identités de diviseurs pour tous n déterminent Λ de façon unique par inversion. Un contre-modèle satisfaisant exactement toutes ces identités n'a donc pas une liberté arbitraire de poids. Les contre-modèles doivent préciser quelles contraintes seulement ils satisfont ; l'unicité de Λ ne fournit pas à elle seule une estimation de ses sommes centrées.

## 5. R3 — Énergie exacte et voie analytique directe

La cible du paquet E peut être utilisée **sans** prétendre qu'une moyenne donne une borne ponctuelle.

Pour X≥1, poser `K_X(m,n)=∫_X^(2X)(t−m)_+(t−n)_+ dt`. Pour m,n≤2X, prendre b=max(X,m,n) :

`K_X(m,n)=[t³/3−(m+n)t²/2+mn t]_(b)^(2X)`.

Poser aussi `H_X(n)=∫_X^(2X)t²(t−n)_+dt`, soit

`H_X(n)=[t⁴/4−n t³/3]_(max(X,n))^(2X)` pour n≤2X.

Alors, sans suppression des diagonales ni des termes croisés,

`∫_X^(2X) E(t)²dt = Σ_{m,n≤2X}Λ(m)Λ(n)K_X(m,n)`

`                     − Σ_{n≤2X}Λ(n)H_X(n) + ((2X)^5−X^5)/20`.

Les poids aux puissances premières sont inclus automatiquement. Les facteurs et signes viennent de `(A−t²/2)²=A²−t² A+t⁴/4`. Chaque terme séparé peut être d'ordre X⁵ ; la cible critique est X^(4+2ε). Une borne sur les seuls termes diagonaux n'est donc pas une preuve.

Variante centrée : avec m=floor(t), r=t−m,

`E(t)=Σ_{1≤n≤t}(Λ(n)−1)(t−n)−t/2+r(1−r)/2`.

Cette formule garde le bord de discrétisation ; pour t entier il reste −t/2. Elle permet d'isoler les corrélations centrées sans omettre le fond.

### Réduction analytique sur papier à formaliser

Supposer **pour établir le transport seulement**, sans l'admettre pour Λ, que pour tout X≥1,

`∫_X^(2X)|E(t)|²dt ≤ C X^(3+2θ)`.

Pour σ>θ, Cauchy–Schwarz donne

`∫_X^(2X)|E(t)|t^(−σ−2)dt`

`≤ (C X^(3+2θ))^(1/2) (∫_X^(2X)t^(−2σ−4)dt)^(1/2)`

`≤ C_σ X^(θ−σ)`.

La sommation sur X=2^j converge. Sur chaque compact de Re(s)>θ, choisir σ₀>θ inférieur aux parties réelles du compact ; la même domination, avec les facteurs logarithmiques nécessaires aux dérivées, donne l'holomorphie de la transformée de Mellin de E.

Dans Re(s)>1, l'identité exacte est

`∫₁∞ E(x)x^(−s−2)dx = (−ζ'(s)/ζ(s))/(s(s+1)) − 1/(2(s−1))`.

Par prolongement méromorphe et identité sur le domaine initial, un zéro non trivial ρ avec Re(ρ)>θ donnerait un pôle de résidu `−mult(ρ)/(ρ(ρ+1))`, non nul : contradiction. Il faut formaliser le transport, la convergence locale et le raccord au noyau du dépôt, pas seulement l'inégalité de Cauchy–Schwarz.

Ainsi la cible `X^(4+2ε)` correspond exactement à θ=1/2+ε. Une famille pour tout ε>0 exclurait toutes les parties réelles >1/2. **La borne quadratique est ouverte ; le transport conditionnel n'est pas une nouvelle cause indépendante.** Pour une borne prouvée d'exposant q, le seuil obtenu serait θ=(q−3)/2. La borne triviale E=O(X²) ne donne que q=5 et θ=1.

Cette route est préférable à une déduction non justifiée « moyenne ⇒ pointwise ». Elle ne passe pas directement par `remainder_growth_of_blocks`, qui exige une borne ponctuelle aux entiers. Soit prouver ce transport Mellin L², soit démontrer séparément une conversion ponctuelle avec ses pertes exactes.

**Inégalité manquante explicite :** majorer la combinaison complète des deux sommes K_X,H_X et du fond par `C X^(3+2θ)` pour un θ<1, depuis Λ et les identités multiplicatives. Les contributions corrélées doivent rester signées jusqu'au moment où une estimation indépendante les contrôle.

## 6. R4 — Deux canaux et potentiel enrichi

Définir explicitement χ₆(n)=1 si n≡1 mod6, −1 si n≡5 mod6, 0 sinon. C'est le caractère modulo6 induit du caractère modulo3 ; il annule aussi les multiples de 2. Ne pas le confondre sur tous les entiers avec le caractère primitif modulo3.

Avec Ψ₁, Ψ₅ les sommes de Λ sur les classes correspondantes :

`Ψ₀=Ψ₁+Ψ₅`, `Ψχ=Ψ₁−Ψ₅`,

`Ψ₁=(Ψ₀+Ψχ)/2`, `Ψ₅=(Ψ₀−Ψχ)/2`,

`ψ(X)=Ψ₀(X)+Σ_{2^k≤X,k≥1}log2+Σ_{3^k≤X,k≥1}log3`.

Les puissances de premiers >3 appartiennent déjà aux deux classes : leur signe est χ₆(p)^k. La masse signée des seuls premiers est distincte de Ψχ, et toutes deux sont distinctes de la somme des orientations croisées pondérées.

La positivité donne `|Ψχ|≤Ψ₀`, pas un majorant critique de `Ψ₀−X`. `common_shift` fournit déjà le test abstrait contre l'implication inverse. Une amélioration nécessite un couplage multiplicatif et des positions, pas seulement les deux coordonnées linéaires.

### Trois constructions à essayer, dans cet ordre

1. **Potentiel de bord d'aire de séjour.** Pour une partition authentique en séjours, fixer les bornes x_l, la masse logarithmique M_l et le moment P_l=Σ p log p. La contribution au noyau triangulaire vaut exactement `X M_l−P_l`. Transporter les puissances séparément. Chercher un cobord construit depuis les identités divisorielles de M_l,P_l, avec croissance de ses valeurs démontrée. Ni M_l seul ni un bilan d'orientations ne contrôle cette aire.
2. **Potentiel de quotient multiplicatif.** Employer le résidu entier/fractionnaire de `TDD_AstraDivisorMass` et le noyau B. Fixer une définition depuis les diviseurs avant tout ajustement au défaut E. Démontrer sa différence, son signe éventuel et une borne globale. La positivité du résidu non centré ne prouve pas son annulation après centrage.
3. **Potentiel quadratique.** Utiliser la forme K_X avec les corrélations centrées. Chercher une estimation de la forme complète par une observable divisorielle effectivement majorée, pas une minimisation énergétique supposée des premiers. Aucun argument physique de stabilité ne remplace cette inégalité.

Pour toute proposition `e_n=V(q_n)−V(q_(n+1))+R_n`, livrer séparément : construction de q depuis les premiers, borne de V, identité informative pour R et borne de ΣR. Prendre V égal à une primitive de e_n donne R=0 mais déplace toute la difficulté dans la borne de V ; classer cette proposition comme tautologique.

Un état enrichi comprenant la position p croissante peut ne comporter aucun cycle. Dans ce cas le test des cycles est vide et toute intégration le long du chemin est possible ; seule la borne de croissance du potentiel compte. Si l'on projette sur un graphe fini de patterns, vérifier que la récompense est bien déterminée par l'arête projetée. Les cycles abstraits ne sont pas automatiquement répétables parmi les premiers.

## 7. Livrables et tests de preuve pour Luna

Ne créer les modules ci-dessous que si aucun lemme existant ne répond au besoin ; préférer des extensions ciblées :

* R1 : `TDD_StateMassTransport.lean` — identité de masse signée, partition exacte en séjours, terme terminal. Instanciation aux poids premiers avec les bords réels.
* R2 : `TDD_MultiplicativeIntegratedMass.lean` — factorielle, inversion et noyau intégré ; résidu exact et borne indépendante, même si elle ne gagne pas d'exposant.
* R3 : `TDD_GlobalQuadraticTransport.lean` — expansion complète ; transport dyadique L² sous hypothèse affichée, classé comme outil analytique et jamais comme estimation acquise.
* R4 : `TDD_EnrichedArithmeticPotential.lean` — uniquement un candidat avec information non tautologique, ou contre-modèle précisément limité aux hypothèses testées.

Pour chaque test : signature complète, dépendances, résultat mathématique, axiomes, compilation et première inégalité non démontrée. Ne pas ajouter une hypothèse « résidu petit » puis annoncer sa fermeture.

Registre à deux étages : **stabilité arithmétique démontrée** (dont G1) et **cause spectrale complète** (donnée première → loi → estimation indépendante → transport → liberté éliminée). Cette distinction corrige l'ambiguïté de classement de la matrice sans dévaloriser la stabilité orientée.

Mesures finales : exposant ponctuel prouvé ; exposant quadratique prouvé ; bande spectrale réellement exclue ; hypothèses terminales éliminées. Une amélioration de constante ou une nouvelle identité n'est pas un gain d'exposant.

## 8. État de cette livraison

Cette livraison ajoute une analyse et un prompt, sans modifier les sources Lean. Les formules R1–R4 ont été dérivées ci-dessus ; leur formalisation nouvelle est confiée à Luna. Aucun audit exhaustif des anciens milliers de déclarations n'est revendiqué. Aucun nouveau calcul de fenêtres n'est exécuté.

Le verrou historique reste `authentic_engaged_cascade_forbids_insertion`. Le dernier build enregistré à la base échouait à `DemonstrationChain.lean:854:39`, avec des conclusions terminales dépendant de `sorryAx`. Ce n'est pas une preuve certifiée. Les contrôles de cette livraison sont consignés séparément dans `GLOBAL_STABILITY_PLANNING_VALIDATION_20261024.md`.

La réduction nouvelle du cadrage est précise : conserver les moments des séjours, le facteur k de l'inversion intégrée et les corrélations du noyau quadratique ; transporter directement une éventuelle borne L² vers l'exclusion de pôles. Aucun gain indépendant d'exposant n'est obtenu dans cette livraison.
