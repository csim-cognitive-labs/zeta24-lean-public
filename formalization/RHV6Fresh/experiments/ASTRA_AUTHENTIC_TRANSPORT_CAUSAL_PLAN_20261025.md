# Astra — transport authentique, absence de source radiale et conservation ON

25 octobre 2026. Plan additif, base inspectée `6a8cfef9`, après audit de `d1012a71`. Ce document ne remplace aucun plan, R1–R4 ou A–Z. Il change l'ordre des investigations : transport, admissibilité et couverture d'abord ; masses et analyse globale comme voies complémentaires. Aucun nouveau résultat Lean ni fermeture RH n'est revendiqué ici. Les déductions ci-dessous sont des propositions sur papier à vérifier puis formaliser lorsqu'elles apportent un raccord manquant.

## 1. Question directrice et discipline logique

**Quelle donnée des premiers pourrait porter une variation radiale, et quelle loi indépendante interdit sa création depuis ON ?**

La grammaire s'applique à toute la suite infinie. La distinction utile n'est pas « grammaire locale » contre « stabilité infinie » : c'est la distinction entre les observables effectivement conservées et celles dont la conservation reste à prouver.

Trois problèmes différents doivent rester visibles :

1. Modifier un spectre tout en conservant exactement le signal arithmétique complet. Une unicité de représentation, sous ses hypothèses, peut interdire cette modification.
2. Déterminer les paramètres du spectre authentique depuis ce signal. L'unicité globale ne fournit pas nécessairement une règle locale.
3. Prouver que ce spectre authentique est ON. L'interdiction de modifier un spectre fixé ne sélectionne pas sa partie réelle initiale.

Un zéro OFF éventuel n'est pas une perturbation ajoutée chronologiquement à zêta. La recherche d'un « porteur » signifie : identifier la donnée et la loi mathématique qui permettraient un défaut radial dans la reconstruction authentique. Ne pas présumer cette admissibilité ; ne pas présumer non plus son impossibilité avant d'avoir caractérisé toutes les transformations admissibles.

Objectif minimal : pour un passage authentique, `J_E=0 → J_L=0`. Objectif global : couverture de tous les zéros, ou exclusion analytique globale suivie du miroir. Une prémisse unique peut encoder toute RH : mesurer sa force, pas seulement compter les arguments Lean.

## 2. Acquis à réutiliser et contrôle de provenance

Lire les dossiers historiques référencés par `LUNA_ADVANCED_CAUSAL_EXECUTION_20261024.md` et le complément `ASTRA_D1012_BUILD_CAUSAL_CHALLENGE_20261025.md`.

| Source inspectée | Usage | Limite à respecter |
|---|---|---|
| `Terminal/OnRegimeStabilityPackage.lean` | Passage engagé, arrivée β≤1/2, profil des fibres | Ne conclut pas β=1/2 |
| `experiments/TDD_RootCauseMirrorTransport.lean` | Point fixe + équivariance + unicité ; inversion d'ordre miroir | `mirrored_successor_iff_on` prouve que l'admissibilité réfléchie du successeur ON est déjà équivalente à ON de l'arrivée |
| `Terminal/TwoClocks.lean` | Portée, deux indices, fibres | Une occurrence définie depuis un zéro ne prouve pas la production de ce zéro depuis les premiers |
| `Terminal/WholeWindingObligation.lean` | Diagnostic de circularité | L'enroulement global utilisé y est équivalent à RH |
| `Terminal/OnLineBetaEqPrevious.lean` | Contacts et raccords existants | Ne pas réutiliser `hDom` comme cause indépendante |
| `GrammarWeightedG4`, `GrammarDwellDecomposition` | Borne orientée et décomposition exacte | Pas de majoration du canal commun par ces seuls résultats |
| `FiniteRadialRigidity` | Séparation des modes finis sous borne | Borne du signal fini et projection infinie à justifier |
| `ZeroFreeRegionBand` | Restriction radiale déjà indépendante | Bande dépendante de T, pas β=1/2 |

`PassageArithmetic.lean` a été retrouvé dans RHV5Fresh/Off, pas au chemin Terminal RHV6Fresh supposé. Auditer ses imports avant toute réutilisation.

Dernière validation archivée : cinq modules ciblés compilent ; build global en échec à `DemonstrationChain.lean:856:39`. Aucun nouveau build dans cette livraison documentaire. Les références numériques E373 ne sont pas des certificats ; ses mesures de résidu sont historiques et invalidées jusqu'à correction/recalcul du support des puissances 2 et 3. Aucun recalcul demandé ici.

## 3. Coordonnées et pont géométrique commun à tous les essais

Réserver `ℓ=log x` à l'abscisse. Pour β>0 et T>0, définir

\[
u(β,T)=\frac{\arctan(T/β)}T,\quad v(T)=\frac\pi T,\quad
F(v)=\frac v\pi\arctan(2\pi/v),\quad D=u-F(v),\quad J=T^2D.
\]

Alors `log C_j=u+jv`, `D=0 ↔ J=0 ↔ β=1/2`. La branche principale et l'étage doivent être fixés. Un changement d'index `u↦u+kv, j↦j−k` conserve le réseau de contacts, mais sort généralement de la convention principale : ne pas transformer cette liberté d'index en nouveau β authentique.

Déduction utile :

\[
J(β,T)=-T^2\int_{1/2}^{β}\frac{dt}{T^2+t^2}.
\]

Si `0<β<1`, alors

\[
\frac{T^2}{T^2+1}|β-1/2|\le |J(β,T)|\le |β-1/2|.
\]

Preuve : intégrer les bornes du noyau positif sur l'intervalle entre β et 1/2. Cette comparabilité explique le choix de J : D peut décroître comme T⁻² sans que β approche 1/2. **Une tendance D→0 ne prouve donc pas ON.** Vérifier si ces lemmes existent déjà avant de les formaliser.

Attention miroir : `J(1−β,T)` n'est généralement pas `−J(β,T)`. Pour le schéma de point fixe, utiliser β−1/2 ou le miroir exact des zéros, pas une antisymétrie inventée de J.

Pour chaque événement premier, conserver

\[
a_n=(s_n-s_{n+1})/2,\quad g_n=6k_{cell,n}-2a_n
=6k_{rem,n}+3a_n^2+a_n,
\]
\[
r_n=\log(p_{n+1}/p_n),\qquad S_n=r_n/v_n.
\]

La portée seule ne contient pas u. Le raccord au même q donne

\[
u_L-u_E=v_E(j_E+\eta_E)-v_L(j_L+\eta_L),\quad
\eta=(\log q-u)/v-j\in(0,1].
\]

Il faut une loi première indépendante sur les coordonnées de raccord ; définir η depuis le zéro ne fournit pas cette loi.

## 4. Matrice des questions et hypothèses concurrentes

Chaque hypothèse ci-dessous est une **candidate ouverte**, pas un acquis. Pour chaque ligne, examiner les trois variantes et consigner preuve, réduction ou obstruction.

| Thème / question | Hypothèse A | Hypothèse B | Hypothèse C | Test causal décisif |
|---|---|---|---|---|
| Source du transport | Événement premier complet + état entrant déterminent la sortie | Toute l'histoire première est nécessaire | Seul le signal global détermine la sortie, aucune règle locale autonome | Identifier une application définie sans zéro d'arrivée ; ne pas imposer artificiellement la localité |
| Exhaustivité des quatre générateurs | Chaque type muni de ses données authentiques préserve ON | Seules certaines compositions le préservent | La préservation exige une donnée multiplicative globale | Vérifier tous les maintiens, passages intermédiaires, durées et magnitudes ; quatre types ne signifient pas quatre applications fixes |
| Origine du défaut radial | Source additive arithmétique identiquement nulle | Propagation homogène du défaut entrant | Budget positif nul à l'entrée et non créable | Dériver la loi et son budget, pas définir le résidu pour en supposer l'annulation |
| Miroir | Transport arithmétique équivariant et sortie unique | Fibre entière équivariante mais membres non uniques | Déterminant/certificat arithmétique sélectionne le point fixe | Vérifier l'ordre : le miroir inverse l'ordre radial d'une fibre |
| Phase absolue | Normalisation analytique impose u | Incidences indépendantes imposent u modulo v puis une branche | Les contacts ne déterminent u qu'une fois β choisi | Retracer la provenance de chaque phase et de chaque indice |
| Fréquence | Contraintes arithmétiques donnent un budget d'incidences | Signal global donne le spectre, sans sélection locale | Les deux horloges donnent seulement un ordre | Séparer fréquence non bornée, nouvelle fréquence, saut, multiplicité |
| Retour grammatical | Chaque étape conserve un invariant enrichi | Le cycle conserve mais les étapes peuvent s'écarter | Seul un budget sur les séjours donne un contrôle | Construire le contre-modèle abstrait aller/retour, puis demander la propriété authentique qui l'exclut |
| Reconstruction | Injectivité interdit un ajout non nul à signal fixé | Reconstruction par préfixes n'est pas injective | Résidus analytiques fixent coefficients et multiplicité, pas localisation | Ne pas confondre ces trois quantifications |
| Consécutivité | Partition par moindre facteur fournit un certificat de transport | Elle contrôle les masses/moments seulement | Elle fournit une identité sans estimation | Chercher une inégalité signée après partition disjointe |
| Projection infinie | Projecteurs arithmétiques isolent un mode avec budget | Mellin isole les pôles sans somme modale | Aucune extraction contrôlée disponible | Vérifier convergence et dépendance des constantes avant toute exclusion |
| Couverture | Succession depuis l'ancre couvre tout | Succession couvre des fibres, puis il faut tous leurs membres | Exclusion globale évite l'induction | Traiter multiplicité et absence d'élément minimal non atteint |
| Amplitude collective | Budget subexponentiel en log x | Contrôle énergétique intégré | Régularité analytique du canal commun | Une amplitude constante de chaque mode ON ne borne pas automatiquement leur somme infinie |

## 5. Tentatives prioritaires avec TDD très réduits

Les noms proposés sont des noms de travail : rechercher et réutiliser tout résultat équivalent. Ne pas ajouter douze théorèmes abstraits qui seraient seulement des reformulations de la cible. Chaque TDD doit avoir une instanciation authentique séparée.

### P0 — Audit de la flèche productrice (priorité préalable)

Extraire le graphe des définitions de `TrueZero`, passage, occurrence, rang, producteur et reconstruction. Marquer chaque introduction d'un paramètre spectral. Pour Q arithmétique, examiner une relation `R(Q,e,l)` : existence, détermination, fidélité aux vrais passages, couverture. Si Q contient déjà le rang d'un zéro, relever la dépendance plutôt que la masquer.

**Sortie** : tableau des arguments de R et première dépendance non arithmétique. Aucun besoin de nouveau Lean pour recopier des définitions. Cette étape décide si les essais locaux sont applicables.

### P1 — Miroir, point fixe et détermination

Réutiliser `fixed_output_of_equivariant_unique`. Nouvelle obligation : construire une caractérisation indépendante de R dont l'équation est équivariante. Ne pas postuler l'admissibilité réfléchie du successeur canonique : `mirrored_successor_iff_on` en révèle déjà la force.

Trois essais : certificat de divisibilité invariant ; normalisation du signal complet ; relation sur fibres avant ordonnancement. Contre-test : une fibre `{1/2−δ,1/2+δ}` est invariant miroir sans que ses membres soient fixes. La symétrie d'un ensemble ne remplace donc pas la détermination d'un membre.

**TDD minimal utile** : raccord du certificat effectivement découvert à l'équivariante, puis au lemme existant. En l'absence de certificat, livrer l'obligation exacte, pas une hypothèse renommée.

### P2 — Loi homogène sans création radiale

Chercher depuis R et Q : `|J_L|≤A(Q,e)|J_E|`, A fini, défini sans J_L/J_E. Cette loi implique immédiatement la conservation du lieu nul. Elle est une cible forte, pas une prémisse acquise.

Essais : identité multiplicative `J_L=A J_E` ; énergie `V_L≤A V_E`, V≥0 et V=0 exactement sur ON ; règle lipschitzienne vers un transport de référence **dont la validité ON est prouvée indépendamment**.

Contre-test : `J_L=A J_E+b(Q)` ; même un b petit et sommable ne conserve pas exactement zéro. TDD générique de quelques lignes seulement s'il manque ; effort principal sur la preuve arithmétique `b=0` ou l'inégalité homogène.

### P3 — Deux échelles et pente radiale

Pour les termes exacts non nuls, le rapport d'amplitudes vaut

\[
I(x)=Kx^{β_L-β_E},\quad K=|ρ_E|/|ρ_L|>0.
\]

Pour deux nombres distincts x,y>0 : `I(x)=I(y) → β_L=β_E`, par logarithmes. Une seule égalité à deux échelles suffit algébriquement ; elle peut toutefois encoder toute la conservation recherchée. Ne pas la présenter comme cause sans produire ces deux lectures depuis les événements premiers.

Essais : raccord à deux occurrences authentiques ; deux moments d'un même événement ; identité de reconstruction testée contre deux fonctions indépendantes. Deux mesures du signal collectif ne sont pas deux amplitudes individuelles sans extraction démontrée.

**TDD** : injectivité de la puissance réelle et raccord réel à `energyRatio_const_iff` ; pas duplication de la version pour tout x.

### P4 — Phase absolue et cellules

Chercher une équation indépendante `G(Q,u,v)=0`. Trois variantes : unicité de u à v fixé ; détermination jointe (u,v) ; contrainte de branche avec normalisation globale. Substituer la formule exacte des η et vérifier si l'équation conserve une information après substitution.

Test : si G devient `0=0`, éliminer la prétention causale. Si G ne dépend plus de u, elle ne ferme pas le défaut radial. Dériver la variation de J avec les deux valeurs de T ; ne pas utiliser `ΔD=0` comme condition équivalente à `J_L=J_E` lorsque T change.

**TDD** : un raccord indépendant effectif ; sinon contre-modèle des seules équations de portée avec u variable, explicitement non modèle des vrais zéros.

### P5 — Compositions, cycles et maintien

Pour les transformations enrichies réellement définies, chercher un invariant commun. Tester les quatre arêtes, les huit compositions compatibles, puis prouver la loi pour toute longueur par induction symbolique. Ces tests sont algébriques, pas des échantillons de premiers.

Trois essais : préservation à chaque arête ; non-croissance d'une énergie positive ; invariant de cycle plus contrôle positif de toutes les étapes. Un retour de défaut à zéro peut cacher une excursion non nulle : `0→d→0` réfute la suffisance du seul bilan de cycle.

**TDD** : composition de préservateurs du lieu nul, suivie d'une preuve indépendante pour les générateurs authentiques. Ne pas réduire les magnitudes k à quatre constantes.

### P6 — Unicité globale, variation du signal et porteur nécessaire

Définir la classe admissible et l'opérateur de reconstruction S avec les conventions du projet. Si S est injectif : `S(Z')=S(Z) → Z'=Z` (à la notion d'équivalence spectrale choisie). Réutiliser l'unicité existante.

Essais : ajout d'un mode ; déplacement d'un quartet complet avec coefficients exacts ; modification d'un résidu à pôle fixé. Pour chaque modification abstraite, calculer sa trace sur le signal et vérifier si elle reste admissible. Cela interdit des modifications à arithmétique fixée, sans démontrer que Z est ON.

**TDD utile** : raccord d'une modification précise à l'unicité existante. Rechercher ensuite une propriété arithmétique de Z lui-même ; ne pas conclure depuis la seule impossibilité de le modifier.

### P7 — Source par certificats de consécutivité

Conserver les classes par plus petit facteur premier. Essais : relation de transport portant sur le nombre pondéré de candidats éliminés ; identité de moments de ces candidats ; composition de certificats sur deux séjours.

Dériver chaque somme avant majoration. L'exclusion des composites explique la sélection du prochain premier ; il faut encore prouver quel paramètre spectral cette sélection contraint. Une correspondance occurrence/rang ne suffit pas.

**TDD** : bijection des candidats éliminés et identité pondérée authentique, puis raccord si découvert. Quantifier l'information nouvelle par rapport au simple prédicat de consécutivité.

### P8 — Projection et rigidité infinie

Réutiliser Z1 fini. Trois essais : extraction par transformée de Laplace/Mellin ; projection moyennée avec reste uniformément contrôlé ; résidu local du logarithme dérivé. Ne pas supposer que le spectre possède un exposant maximal atteint.

Un budget `pour tout ε>0, |signal normalisé(ℓ)|≤Cε exp(εℓ)` serait plus approprié qu'une borne uniforme trop forte, mais il reste à démontrer depuis les premiers et à raccorder au bon signal/distribution.

**TDD** : transport d'un budget réellement disponible, avec domaine, coefficients, multiplicité et reste. Si seul l'exposant 1 est disponible, conserver cette limite.

### P9 — Séparation analytique puis couplage

T1 orienté : convergence localement uniforme sur Re z>0 ; ne pas affirmer convergence absolue de la série originale. T2 puissances : convergence normale sur Re z>1/2. Ces deux raccords sont des tâches de base pour Luna, à ne pas refaire s'ils sont déjà compilés.

Essais de couplage : certificats minimaux signés ; identités diviseurs/Möbius ; masses et moments d'excursions. Le but est une propriété du commun qui ne découle pas seulement d'un changement de coordonnées.

**TDD** : hypothèses de convergence et identité Mellin exacte ; nouvelle inégalité seulement si prouvée. La conservation ON peut ensuite être obtenue globalement sans postuler une dynamique locale.

### P10 — Couverture et induction

Essais : rang discret exhaustif ; induction par hauteur avec traitement complet de la fibre ; exclusion globale évitant toute ancre. Unicité du successeur ne prouve pas couverture. La simplicité des zéros n'est pas nécessaire à RH et ne doit pas être ajoutée comme raccourci.

**TDD** : induction avec couverture démontrée, pas introduite comme boîte noire. Rapporter séparément la certification de l'ancre et la cause de propagation ; une ancre certifiée n'explique pas la propagation.

### P11 — Essai libre : transport isométrique dans une énergie arithmétique

Conjecture exploratoire : un espace muni d'une énergie positive, construit depuis Λ et les identités de reconstruction, porte un opérateur de translation conservatif dont les modes authentiques sont des vecteurs propres. Si `U_h v=exp((β−1/2+iT)h)v`, h>0, v≠0, et U_h est isométrique, alors β=1/2 par conservation de la norme.

Preuve de l'implication conditionnelle : `||U_h v||=exp((β−1/2)h)||v||=||v||`, puis injectivité de exp. **Aucune construction d'un tel espace, aucune positivité ni identification des vrais modes n'est acquise.** Ne pas choisir une norme selon les zéros pour rendre le transport isométrique.

Variantes libres : conservation exacte ; contraction dans les deux sens ; forme quadratique positive avec règle de composition première. Trois obligations séparées : positivité indépendante, action préservant l'énergie, identification exhaustive des modes. Si l'une échoue, produire le terme de défaut. Cette piste est moins prioritaire que P0–P7 ; elle est conservée comme hypothèse originale à tester, pas promesse de fermeture.

## 6. Expériences autorisées, sans campagne de fenêtres

| Expérience | Entrée | Résultat attendu | Ce qu'elle ne prouve pas |
|---|---|---|---|
| E-SOURCE | Graphe des définitions et signatures | Dépendance éventuelle au zéro d'arrivée | Pas une réfutation des théorèmes dépendants |
| E-MIRROR | Relation symbolique, ordre, fibre | Équivariance ou terme qui la brise | Pas OFF authentique dans un contre-modèle |
| E-NULL | Loi candidate, source b(Q) | Annulation démontrée ou résidu explicite | Petitesse ≠ annulation |
| E-PHASE | Substitution de η et des contacts | Contrainte indépendante ou tautologie | Contact calculé ≠ phase produite |
| E-CYCLE | Générateurs symboliques et compositions | Invariant commun / excursion interne | Énumération de quelques cycles ≠ preuve universelle |
| E-TRACE | Modification spectrale abstraite admissible ou non | Différence exacte de reconstruction | Pas création d'un zéro de ζ |
| E-CERT | Partition disjointe de composites | Identité signée et budget tenté | Identité ≠ amélioration d'exposant |
| E-PROJECT | Série, noyau, domaine | Extraction justifiée ou défaut de convergence | Z1 fini ≠ théorème infini |
| E-COVER | Rang, fibres, multiplicités | Tous les objets couverts ou obligation précise | Chaîne infinie ≠ exhaustivité |

Réutiliser E102, E131–133, E350–373 pour retrouver conventions, questions et erreurs, jamais pour déduire une loi universelle. Les tracés de fonctions symboliques sont autorisés comme illustrations ; pas d'ajustement à des premiers ou zéros. Un témoin fini peut réfuter une implication abstraite universelle, pas établir une tendance à l'infini des premiers.

## 7. Représentations détaillées à livrer

Lire le cahier graphique `ASTRA_AUTHENTIC_TRANSPORT_FIGURES_20261025.md`. Livrer SVG/PDF autonomes avec sources, légendes, hypothèses et statut des flèches. Les figures de tendances doivent représenter une formule exacte avec paramètres libres déclarés ; aucun scénario synthétique étiqueté zéro authentique. Aucun axe masqué ni comparaison de signaux de normalisations différentes.

## 8. Contrat TDD : prémisses réduites, force logique visible

Pour chaque tentative :

1. Énoncé sur papier, définitions, domaines et quantificateurs.
2. Tableau des hypothèses : domaine / déjà démontrée / nouvelle obligation / équivalente à la conclusion.
3. Preuve de l'implication, puis tentative distincte de décharge de la nouvelle obligation.
4. Contre-modèle des hypothèses restantes, si disponible, et limite exacte de ce modèle.
5. Import minimal réellement suffisant ; éviter la chaîne terminale contaminée.
6. Compilation ciblée et `#print axioms` ; aucun sorry/admit/nouvel axiome.
7. Raccord authentique : mêmes objets, mêmes normalisations, pas de zéro injecté dans Q.
8. Bilan : argument supprimé, degré de liberté éliminé, ou seulement outil conditionnel ajouté.

Réduction préférée : une propriété primitive locale indépendante plutôt qu'une borne universelle RH cachée. Il n'existe pas de garantie qu'une hypothèse courte soit faible. Si P1/P2/P3 encode ON dans le contexte authentique, le dire et chercher sa preuve, sans compter la réduction syntaxique comme progrès causal.

## 9. Ordre d'exécution et critères de bascule

**Vague 1 : P0, P1, P4, P6.** Priorité au diagnostic de la production et à la différence entre transport et indexation. Livrer le registre des premiers paramètres non déterminés, les preuves existantes composées et au moins une tentative indépendante par voie.

**Vague 2 : P2, P3, P5, P7.** Exploiter la donnée authentique identifiée. Pour chaque voie, essayer les variantes annoncées. Si toutes les équations se réduisent à des identités ou à ON, consigner l'échec et passer à une autre famille, sans inventer une prémisse.

**En parallèle : tâches de base Luna P9**, raccord G4 authentique, T1/T2, corrections de conventions. Ne pas mobiliser toute la recherche sur la réécriture d'acquis.

**Vague 3 : P8, P10, P11**, après identification des budgets et des lois disponibles. R1–R4 et A–Z restent actives ; les masses constituent une voie complémentaire et une source possible de certificats, pas une obligation de tout ramener à elles.

Le classement mesure la probabilité de produire une réduction vérifiable, pas une probabilité chiffrée de prouver RH. Si une identité arithmétique nouvelle apparaît, lui donner priorité même hors de cet ordre.

## 10. Livrables et audit Astra après Luna

Créer un dossier `experiments/authentic_transport_causality/` contenant :

- `RESULTS.md` : propositions nouvelles avec preuve, provenance et statut ;
- `CAUSAL_MATRIX.tsv` : une ligne par déclaration pertinente inventoriée ;
- `ATTEMPTS.md` : P0–P11, variantes, hypothèses, contre-modèles, prochaine obligation ;
- `SOURCE_DEPENDENCIES.md` : graphes du producteur et de l'admissibilité ;
- `FIGURES/` : huit planches et sources ;
- TDD utiles, logs et manifeste de compilation avec HEAD ;
- `LUNA_HANDOFF.md` : une seule page de résultats à auditer et des buts résiduels exacts.

Actualiser les registres historiques par addenda. Un audit exhaustif exige un inventaire ; ne pas le déclarer par le seul nombre de fichiers lus. Publier sur main, sans branche/reset/force-push ni effacement du travail local. Ne modifier le théorème terminal qu'après décharge d'une véritable obligation.

Astra contrôlera ensuite : direction causale, force réelle des prémisses, authenticité des objets, couverture, normalisations, coefficients, axiomes, builds et correspondance entre graphiques et théorèmes. Une loi de transport non créatrice de défaut radial serait le résultat central ; en son absence, livrer les réductions prouvées sans annoncer l'impossibilité définitive de la piste grammaticale.
