# Audit contradictoire et plan de réduction — 25 octobre 2026

Base inspectée : `1081be1c9a223685383957faf6ef7e494f328e0e`, égale au main distant au début de l'audit. Ce complément conserve les fichiers historiques et rectifie explicitement leurs conclusions excessives.

## 1. Verdict de fidélité

La livraison précédente est **partielle**, contrairement à ce que pouvait suggérer « exécution publiée ». Elle contient des outils logiques, des résumés de routes et un journal du build. Elle n'exécute pas intégralement les variantes demandées.

| Demande | Pièce livrée | Verdict vérifiable |
|---|---|---|
| P0 : graphe exact du producteur, arguments et première dépendance spectrale | SOURCE_DEPENDENCIES : huit références générales | Insuffisant : aucun inventaire déclaration par déclaration ni relation R construite |
| P1 : certificat indépendant, normalisation, fibres | Résumé + lemme miroir générique | Lemme déjà couvert par le TDD historique ; admissibilité réfléchie non déchargée |
| P2 : source arithmétique, loi et annulation | Deux identités Lean de substitution à zéro | Outils conditionnels seulement, aucune source Q construite |
| P3/P4 : deux échelles et phase | Paragraphes de diagnostic | Aucun raccord authentique tenté en Lean |
| P5/P7 : compositions et certificats | Exemple de cycle et cible documentaire | Pas de loi enrichie ni estimation nouvelle |
| P6/P8/P10 : reconstruction, projection, couverture | Résumé des obligations | Inventaire des hypothèses et instanciation manquants |
| P9 : T1/T2, raccord transitionSum | Arguments papier et recompilation de G4 | T1/T2 non formalisés ; G4 logarithmique réel acquis mais raccord nominal transitionSum non établi par cette livraison |
| P11 : énergie indépendante | Conjecture répétée | Aucune construction de l'espace ou de l'action |
| Huit planches détaillées | Huit SVG de boîtes de texte | Formules utiles mais ni courbes demandées, ni coupes de Tours, ni tableau graphique complet ; aucun PDF |
| Compilations et axiomes | Journal global + tableau des cinq commandes | Build rouge correctement déclaré ; journaux ciblés historiques absents du dossier |

La matrice historique est une matrice de **routes**, pas de déclarations. Sa colonne « eliminated » décrit parfois l'effet espéré sous hypothèse. Elle ne doit pas être lue comme une liste de libertés spectrales effectivement éliminées.

## 2. Rectification de la phrase « source ou rupture d'équivarance »

La phrase publiée « une dérive doit apparaître comme b(Q) ou une non-équivariance » n'est pas un théorème exhaustif sur les passages authentiques.

Pour une loi affine déjà établie, `J_L=A J_E+b` et `J_E=0` donnent exactement `J_L=b`. Ainsi `b=0 ↔ J_L=0` dans ce contexte. Définir b par cette différence ne réduit pas le problème : cela renomme le défaut à démontrer nul.

Pour une relation déterministe équivariante sous miroir, une entrée fixe donne une sortie fixe. Mais l'invariance de la **fibre entière** n'implique pas la fixité de chaque membre. Les possibilités ouvertes incluent : absence de transport local indépendant, relation multivaluée, sélection par l'ordre non équivariante, défaut de couverture, ou absence d'une loi affine. Elles ne sont pas toutes des « sources » arithmétiques déjà identifiées.

Dans `TDD_AuthenticTransportCore`, `hequiv` est inutilisée car `hreflected` fournit déjà le passage réfléchi. L'équivalence authentique existante `mirrored_successor_iff_on` montre que cette prémisse est précisément ON de l'arrivée. La réintroduire sous un nom différent ne ferait pas avancer la preuve.

**Conséquence pour le build :** conserver le même but `False` est cohérent tant qu'aucune nouvelle hypothèse authentique n'est démontrée. En revanche, le dossier de tentatives doit progresser : sous-buts nommés, preuves des implications, tests de circularité et tentatives de décharge. Changer artificiellement le but terminal ou ajouter une prémisse serait une modification du théorème recherché.

## 3. Neuf essais effectivement formalisés dans ce complément

Fichier : `TDD_TransportReductionAudit.lean`. Les domaines sont réels, sauf le dernier essai qui utilise les vrais `TrueZero` et `PZeroMembersConsecutive` du projet.

| Essai | Conclusion prouvée | Obligation indépendante restante |
|---|---|---|
| A1 source affine | Sous ON entrant, sortie nulle ssi source nulle | Construire la loi et la source depuis Q ; l'équivalence seule n'en prouve aucune |
| A2 source au point nul | `j=F(q,e)`, `e=0`, `F(q,0)=0` donnent `j=0` | Construire F authentique et démontrer la seule identité au lieu nul |
| A3 énergie coercive | `j²≤V≤A e²`, `e=0` donnent `j=0` | Construire V depuis l'arithmétique, puis coercivité et budget |
| A4 absorption | Loi affine, `|b|≤q|j|`, `q<1`, entrée ON donnent sortie ON | Déduire la stricte absorption sans définir q comme quotient des défauts |
| A5 toutes précisions | `∀ε>0, |j|≤ε` implique `j=0` | Produire une famille de bornes sur le **même** passage, avec limite nulle |
| A6 parité du transport | `F(q,-x)=-F(q,x)` impose `F(q,0)=0` | Justifier la parité depuis un certificat premier et un miroir exact |
| A7 cycle | Il existe une suite `0,1,0` | Réfute seulement « retour nul ⇒ étapes nulles » |
| A8 fibre | L'ensemble `{-1,1}` est invariant par miroir sans membre fixe | Réfute seulement « fibre invariante ⇒ tout membre fixe » |
| A9 vrais successeurs | ON entrant + OFF sortant ⇒ passage réfléchi non consécutif | Conséquence de l'unicité ; reformulation de l'obstruction déjà connue, pas nouvelle exclusion OFF |

A2 n'exige ni affinité globale ni contrôle hors ON : il réduit les obligations de construction par rapport à une loi affine universelle. A4 autorise un résidu défini indépendamment et le force à s'annuler par absorption. A5 indique pourquoi une erreur arbitrairement petite au **même objet** peut conclure, alors qu'une petite erreur à un passage donné ou une suite de passages différents ne conclut pas.

Pour A6, utiliser `x=β−1/2` ou le miroir exact. Le J du plan n'est pas impair sous `β↦1−β`. Si Q se transforme par une involution σ, la vraie loi est `F(σQ,−x)=−F(Q,x)` ; il faut aussi σQ=Q à l'entrée considérée. L'oublier serait une nouvelle prémisse cachée.

Tous ces essais sont des outils conditionnels ou des obstructions. **Aucun ne décharge encore une obligation arithmétique terminale.** Le nombre d'obligations terminales effectivement éliminées par ce complément est zéro.

## 4. Apport réel des autres résultats

* G4 : le module terminal démontre l'unimodalité du poids logarithmique sur les positions croissantes et la borne X log X. Il apporte une estimation authentique orientée. Il reste à identifier exactement ses sommes avec `transitionSum`, bords inclus.
* Séjours : `weighted_dwell_balance` et `weighted_character_channel` séparent occupation et orientation. Ils localisent le défaut de séjour dans un canal signé supplémentaire ; ils ne contrôlent pas le commun par une estimation déjà disponible.
* Région sans zéro : `zeroFree_band` fournit une vraie restriction radiale dépendante de T. Sa marge tend vers zéro ; elle n'impose pas β=1/2. Vérifier si elle améliore des constantes dans une future absorption A4, sans présumer q<1.
* Z1 fini : `finite_exponential_sum_bounded_imp_nonpos` fournit une séparation sous borne du signal fini. La projection contrôlée du signal complet reste nécessaire. Une borne de chaque mode ON n'est pas une borne du signal infini.
* T1 papier : sommes orientées bornées → contrôle des queues par Abel → convergence localement uniforme → holomorphie de H sur Re z>0. Ce n'est pas une convergence absolue de la série originale.
* T2 papier : k≥2 → majorant sommable → convergence normale de Q sur Re z>1/2. Les termes de degré un p=2,3 sont entiers ; les séries de toutes leurs puissances sont traitées dans Q et ne sont pas entières globalement.
* T1 + T2 : excluent des singularités dans ces deux contributions spécifiques. Ils n'établissent aucune région sans zéro nouvelle pour ζ. Si des prolongements méromorphes individuels de D15 et D51 sont construits, T1 force leurs parties principales à coïncider ; leur somme peut encore porter un pôle. Ne pas supposer ces prolongements individuels acquis.
* Reconstruction complète : l'injectivité exclut deux spectres admissibles différents pour le même signal. Elle ne sélectionne pas ON sans produire un spectre ON reconstruisant indépendamment ce signal.

## 5. Plan priorisé pour Luna : réduire les obligations, puis tenter leur décharge

### Priorité 0 — Dépendances authentiques et passage exact

Extraire les signatures de `canonicalPassage`, `canonicalMember`, `first_regime_break_profile`, `PZeroMembersConsecutive`, producteur/occurrence et `imposed_contribution_eq`. Pour chaque argument marquer premier, zéro, rang, reconstruction ou hypothèse. Lire les définitions transitives jusqu'aux primitives pertinentes. Livrer un tableau avec noms exacts et lignes, et pas seulement une liste de fichiers.

Fixer le passage ENTRANT dans la première rupture pour la conservation ON. Le passage SORTANT gelé a une entrée déjà OFF : appliquer A2 à ce passage serait une erreur d'index. Raccorder l'arrivée précédente via hLater et l'entrée ON fournie par first_regime_break_profile. Vérifier hHist et la couverture avant toute récurrence.

### Priorité 1 — Trois variantes de transport sans source

1. **Point nul seulement** : construire `F(Q,0)` sans zéro d'arrivée, à partir de deux lectures authentiques ou d'un certificat global. Tester la substitution des cellules : si l'identité devient 0=0, consigner la tautologie. TDD A2.
2. **Symétrie d'un certificat** : écrire une relation R(Q,e,l), montrer son invariance miroir, puis prouver la détermination de la sortie. Séparer détermination de fibre et de membre. Tester σQ=Q et le renversement d'ordre. Réutiliser le lemme miroir historique et A9 ; ne pas admettre le passage réfléchi.
3. **Absorption d'un résidu** : dériver `b` depuis une identité arithmétique et majorer `|b|≤q|J_L|` au passage entrant ON. Dériver q depuis les données indépendantes ; tester strictement q<1. La bande sans zéro peut borner un domaine, pas fournir à elle seule ce facteur. TDD A4.

Pour chaque variante, tenter certificats de consécutivité, normalisation de la reconstruction complète et phases absolues. Une tentative terminée doit montrer le calcul ou l'échec de composition exact, avec le premier lemme manquant.

### Priorité 2 — Énergie et limites universelles

4. **Coercivité** : construire V à partir de Λ, de moments ou de certificats disjoints. Prouver séparément J²≤V et V_L≤A V_E, avec V_E=0 arithmétiquement justifié. Ne pas choisir V=J² pour prétendre avoir construit une observable première. TDD A3.
5. **Toutes précisions** : chercher une famille de décompositions symboliques du même reste donnant un résidu →0 et une coercivité uniforme. Ne pas laisser la constante de projection diverger avec la troncature. TDD A5. Ce sont des limites universelles, pas des fenêtres empiriques.
6. **Deux échelles** : utiliser I(x)=K x^(βL−βE), K>0, x≠y>0. Déduire l'égalité des exposants de deux lectures identiques puis rechercher ces lectures indépendamment dans les premiers. Deux valeurs du signal collectif ne sont pas deux amplitudes individuelles sans projecteur.

### Priorité 3 — Voie analytique complémentaire

Achever T1/T2 en Lean et le raccord G4/transitionSum en réutilisant les résultats existants. Préserver les routes masses, séjours, excursions, diviseurs, moments et Mellin. Pour une identité de couplage `C−fond = aH+B`, prouver les domaines de a et B ; le verrou se déplace vers B uniquement si sa régularité a une justification indépendante. Ne pas définir B par soustraction puis annoncer un gain.

### Essais libres conservés

* Positivité d'une forme arithmétique et action isométrique : construire espace, positivité, action et modes séparément.
* Contradiction de deux budgets indépendants : dériver une borne supérieure et une borne inférieure strictement incompatibles sur le même résidu, sans utiliser la conclusion dans l'une d'elles.
* Certification globale de l'admissibilité avant ordonnancement : vérifier si la contrainte sélectionne un membre ou seulement sa fibre miroir.
* Potentiel sur événements enrichis : contrôler ses valeurs et la somme de son résidu ; tester les excursions internes même si le bilan de cycle est nul.

Aucune de ces quatre propositions n'est une preuve. Elles sont moins prioritaires que les raccords dont les objets existent déjà.

## 6. Contrat de livraison et graphique

Conserver R1–R4 et A–Z. Ajouter pour chaque essai : formule, noms Lean utilisés, hypothèses déchargées, but résiduel exact, contre-modèle des seules hypothèses employées, conséquence authentique. Distinguer réduction de construction, équivalence logique et gain spectral.

Compléter les huit figures conformément au cahier : automate et huit compositions ; deux Tours et occurrence commune ; trois panneaux u/F, J/β et D,J/T ; fibre miroir et ordre ; cycles et loi affine ; enveloppes exactes/normalisées séparées ; domaines analytiques et bande dépendante de T ; tableau P0–P11. Les SVG historiques restent conservés comme schémas préliminaires. Aucune courbe ne certifie une causalité.

Compiler les TDD individuellement, imprimer leurs axiomes, archiver sorties et codes. Relancer le build global après modification Lean ; conserver son échec explicite tant que la preuve authentique manque. Ne modifier `authentic_engaged_cascade_forbids_insertion` qu'avec un raccord démontré sans nouvelle prémisse non déchargée.

## 7. Prompt exécutable Luna

> Sur main, lis cet audit additif et les trois documents AUTHENTIC_TRANSPORT du 25 octobre. Conserve tous les historiques. Commence par P0 et le passage entrant dans la première rupture, puis exécute les variantes 1–6 ci-dessus. Réutilise `TDD_TransportReductionAudit.lean` : les lemmes y prouvent seulement les implications annoncées. Pour chacune, tente effectivement de construire la donnée première et de décharger la prémisse ; consigne la première équation non obtenue. N'invente pas une loi affine authentique ni une antisymétrie de J. Ne réintroduis pas l'admissibilité réfléchie, déjà équivalente à ON de l'arrivée. Conserve les voies T1/T2/G4, les masses et les excursions comme travaux complémentaires. Complète les figures détaillées. Livre preuves, tentatives de composition, contre-modèles abstraits circonscrits, journaux de compilation et nombre exact d'obligations authentiques éliminées. Publie sur main sans reset, suppression ni force-push. Une réduction syntaxique ou une implication conditionnelle ne ferme pas RH.
