# Audit additif : stabilité collective et exclusion d'une dette OFF

Base : main, b63caab8488777bba32ebc150bbbb1a491633c9c.
Direction donnée par l'auteur : raisonner sur le système spectral complet,
sans tirer une preuve d'une instanciation numérique ni privilégier une taille
de fenêtre. Les anciens fichiers sont conservés. Aucun nouveau calcul
numérique de premiers ou de zéros n'est lancé pour cet audit.

## 1. Verdict scientifique

La direction physique utile est la recherche d'une loi de stabilité collective,
fondée sur une grandeur définie indépendamment depuis l'arithmétique. Le projet
possède déjà une anti-compensation spectrale globale : OFF laisse une dette
non effaçable dans toute représentation admissible du même reste et augmente
son exposant critique. Il manque une loi arithmétique qui interdise de porter
cette dette.

La meilleure cible concrète retrouvée est le transfert de la diagonale des
poids de Mangoldt vers l'énergie du reste complet. La diagonale est déjà
bornée inconditionnellement ; le transfert ne l'est pas. Ce n'est pas une
découverte de ce transfert : RemainderEnergy identifiait déjà cette obligation.
Le présent audit la remet au premier plan et précise les mécanismes à tester.

« ON est stable, donc un OFF ne peut apparaître » n'est pas encore une preuve.
La stabilité du système complet ne se déduit pas de la certification d'une
partie basse ON. Il faut une loi de propagation ou une contrainte globale
démontrée indépendamment. Le rang ou la hauteur spectrale n'est pas un temps
physique dont l'évolution aurait déjà été établie dans le projet.

## 2. Traduction contrôlée de l'intuition physique

| Intuition | Objet mathématique à employer | Statut |
|---|---|---|
| Noyau arithmétique | Somme exacte de Mangoldt, fond lissé, reste `smoothedRemainder` | Définitions existantes |
| Modes qui reconstruisent le noyau | Somme sur tous les `ExplicitIndex`, poids de multiplicité et dénominateurs exacts | Identité existante |
| Interactions | Termes croisés du carré de norme du signal complet | Il faut conserver les phases et justifier les sommes doubles |
| Régime stable ON | Borne globale du reste normalisé, pour le canal lissé | Démontrée sous RH ; réciproque également démontrée |
| Défaut radial OFF | Exposant supercritique et poids spectral non effaçable | Démontré pour un vrai membre OFF |
| Loi de stabilité | Contrôle arithmétique indépendant du signal collectif ou d'une énergie coercive | Ouvert |
| Interdiction de rupture | Incompatibilité entre cette loi et la dette OFF | Conséquence recherchée |

L'atome est ici une analogie de travail. Aucun Hamiltonien, loi de mouvement,
principe de minimisation ou identification physique des zéros avec des
électrons n'est établi par les modules examinés. Il serait circulaire
d'importer une loi de stabilité physique sans construire son analogue
mathématique et en démontrer les propriétés pour les premiers.

ON n'est pas « sans miroir » au sens de toutes les symétries : la réflexion
horizontale fixe sa position, tandis que la conjugaison subsiste. OFF possède
un membre horizontal distinct. Les constellations et les multiplicités doivent
être conservées dans tout raisonnement de perturbation.

## 3. Chaîne exacte déjà disponible

### Reconstruction complète

`RemainderRepresentation.smoothedRemainder_eq_tsum_residueTerm` (nom Lean dans
RHV6Fresh) identifie le reste lissé à la somme infinie des termes de résidus,
pour x>1. Aucun nombre de modes ou d'écarts n'intervient comme hypothèse.
Ne pas remplacer ces termes par `zeroTerm` sans conversion : les coefficients
et le lissage diffèrent.

### Stabilité du système entièrement ON

`ArithmeticReading.remainder_sqrt_growth_of_riemannHypothesis` suppose RH.
La preuve utilise la sommabilité des normes des coefficients
multiplicité/(rho(rho+1)), puis l'inégalité triangulaire pour la somme infinie.
Elle donne une borne C fois racine de x, sans supposer une annulation exacte
des phases. La stabilité suffisante dans ce canal est donc déjà comprise
mathématiquement sous l'hypothèse que tous les modes sont ON.

Cela corrige une formulation trop forte : les interférences existent, mais
une « compensation parfaite de tous les parcours ON » n'est pas une condition
nécessaire à cette preuve de borne. Il ne faut pas ajouter une propriété plus
forte, et peut-être fausse, à ce que le projet sait déjà démontrer.

### Dette OFF non effaçable

`CompensationRigidity.compensation_closure_verdict` suppose un vrai zéro OFF.
Il établit : dans toute `SpectralRepresentation` admissible du même reste,
un poids non nul reste hors ligne ; de plus `remainderExponent > 1/2`.
Les conditions de la structure de représentation sont essentielles : ce
n'est pas une affirmation sur n'importe quelle base de fonctions arbitraire.

`ArithmeticReading.cpow_series_growth_fibre_zero` traite la série complète.
Il suppose notamment localité finie des exposants, sommabilité des normes
des coefficients, parties réelles au plus un, et une borne globale de
croissance. Il annule alors la fibre d'un exposant au-delà de cette borne.
Les applications authentiques fournissent les conditions structurelles.
La borne arithmétique critique reste la condition qui manque.

### La première ancre ne contrôle pas la queue

`collectiveBudget_iff_following_onLine`, pour H≥0, dit exactement que le
budget critique de la somme de tous les suivants équivaut à leur position ON.
Poser ce budget au nom du régime déjà engagé réintroduirait le résultat à
démontrer. Le premier zéro ON n'est pas un certificat pour la queue infinie.

## 4. La distinction énergétique décisive

Écrivons D(x)=somme des Lambda(n)² pour n≤x. Le théorème
`RemainderEnergy.vonMangoldt_sq_sum_linear` démontre, pour x≥1 :

    D(x) ≤ (log 4 + 4) x log x.

C'est un contrôle indépendant des premiers authentiques. Il porte sur la
diagonale des poids, pas sur le carré du reste centré.

La cible prioritaire à examiner est l'existence d'une constante C≥0 telle que,
pour tout x>1 :

    ‖smoothedRemainder(x)‖² ≤ C (1 + D(x)).

Cette cible n'est pas démontrée. Si elle l'était, la borne diagonale donnerait
une croissance au plus racine de x log x ; l'absorption du logarithme fournirait
tous les exposants 1/2+epsilon et permettrait d'utiliser la chaîne existante.
Ce raccord précis reste à formaliser, sans nouveau postulat. Aucune réciproque
de cette cible n'est affirmée dans cet audit.

Le gain ne doit pas être caché : une estimation générique de Cauchy–Schwarz
introduit un facteur de taille effective du support. Elle ne donne pas une
constante uniforme C. Le fond soustrait, les corrélations et les termes croisés
doivent expliquer pourquoi ce facteur serait évitable pour ces poids exacts.

Les modules `CompensationRigidity` et `PrimeGrammarQuantitative` possèdent des
identités diagonale/croisés. Leurs identités finies ne deviennent pas une
inégalité positive sur la somme infinie par changement de vocabulaire.
Il faut justifier chaque passage à la limite et garder le même canal.

## 5. Audit des prétendues lois de conservation

* `ownCellEnergyDensity_flat_iff` caractérise ON par la platitude de l'énergie
  propre d'un mode. Ce n'est pas une loi de conservation arithmétique acquise.
  Les cellules sont ici définies par les contacts de la Tour, pas des tailles
  empiriques ; aucune de leurs propriétés ne borne seule le système complet.
* `PairInteraction.referenceCross_sign_changes` montre que le signe d'une
  interaction relative change arbitrairement loin. Les profils employés dans
  PairInteraction doivent garder leurs coefficients propres ; ne pas les
  identifier silencieusement aux résidus lissés exacts. Cette propriété exclut
  l'argument naïf « chaque interaction avec ON s'oppose toujours à OFF » pour
  ces profils, pas une inégalité collective intégrée différente.
* `GeometricEnergyRaccord` encadre un premier entre les contacts de sa Tour.
  Le premier n'est pas en général lui-même un contact. Les encadrements sont
  compatibles avec une position radiale quelconque.
* Les propositions de conservation énergétique déjà équivalentes à RH ne
  deviennent pas indépendantes en les appelant lois physiques.
* Un compteur entier OFF non décroissant peut conserver un saut indéfiniment.
  Ce fait constate l'irréversibilité du défaut ; il n'établit pas son impossibilité.

## 6. Relecture des expériences comme raisonnements, sans nouveau calcul

| Historique | Enseignement logique conservé | Ce qu'il ne faut pas déduire |
|---|---|---|
| E130 | Une holonomie faite de rapports d'états télescope aussi pour OFF | Une exclusion OFF par ce seul produit |
| E137bis / CompensationRigidity | La demande arithmétique fixe la réponse et donc les croisés une fois la diagonale connue | Un signe ou un budget des croisés sans estimation |
| E154 / RemainderEnergy | Les poids exacts donnent une diagonale déjà à l'échelle pertinente | Le transfert automatique de cette diagonale au reste |
| E159–E160 / PairInteraction | La phase relative commande les interactions ; le terme propre et le collectif sont distincts | Une force de rappel de signe uniforme sans preuve |
| E345–E351 | L'amplification OFF doit être confrontée au complément complet | Une impossibilité obtenue avec une somme tronquée |
| E355–E363 | Les règles d'états ne déterminent pas les masses pondérées | Une loi infinie tirée de leur fréquence dans un corpus |
| E364–E376 | L'estimation numérique exige normalisations, complément et incertitudes | Une preuve ON/OFF à partir d'une reconstruction approchée |
| Diagnostic précédent de 20000 écarts | Illustration d'un défaut de transfert des comptages aux poids | Toute justification de cette échelle pour une fermeture |

Cette table repose sur la relecture des sources et rapports ; les expériences
historiques ne sont pas réexécutées. Le diagnostic de 20000 écarts n'intervient
dans aucune implication du programme ci-dessous. Les preuves universelles de
l'audit précédent demeurent utilisables sans lui.

## 7. Quatre programmes théoriques de stabilité

### A. Transfert énergétique arithmétique — priorité immédiate

But : la majoration du carré du reste par 1+D(x) indiquée plus haut.
Départ : écrire le reste depuis Mangoldt et son fond exact ; développer son
carré, y compris les termes de fond et les corrélations. Chercher une identité
ou une inégalité qui contrôle ces corrélations grâce aux poids authentiques.
La première étape utile est une estimation avec facteur de perte explicite.
Si cette perte reste une puissance positive de x, annoncer l'exposant obtenu
et identifier le terme qui empêche de le réduire. Ne pas masquer la perte
dans une constante dépendant de x.

### B. Forme quadratique globale coercive

But : construire une forme Q sur une classe définie de fonctions tests,
calculable arithmétiquement, dont la positivité universelle exclurait OFF
par la représentation spectrale complète. La classe de tests, la convergence,
les corrections et le choix éventuel d'un test détecteur doivent être prouvés.
Le caractère positif de Lambda seul ne garantit pas celui d'une forme centrée
comportant le fond et des interactions. Aucun critère précis importé n'est
présenté ici comme déjà formalisé ; il s'agit d'un programme de construction.
Une équivalence finale avec RH serait un critère, pas encore sa preuve.

### C. Inégalité d'opérateur sur le signal complet

But : représenter le reste centré par un opérateur canonique appliqué aux
données arithmétiques et établir une norme adéquate, uniforme en l'échelle.
Ce serait un mécanisme pour A, plutôt qu'un simple changement de nom de sa
borne. L'espace source doit contenir les poids et le centrage authentiques,
sans hypothèse de cancellation déjà équivalente à la conclusion.
Une borne L2 intégrée ne se transforme pas seule en borne ponctuelle ; prévoir
le théorème d'évaluation ou le raccord analytique qui serait nécessaire.
Ni un opérateur choisi après connaissance des zéros ni sa seule auto-adjonction
ne fournit ce mécanisme sans une identification spectrale démontrée.

### D. Fonctionnelle de défaut et rigidité variationnelle

But : une fonctionnelle définie depuis l'arithmétique complète, dont on peut
démontrer une valeur ou une borne, et une coercivité spectrale imposant un
surcoût incompatible à toute configuration contenant OFF.
Les variations doivent être admissibles : déformer un zéro tout en maintenant
les autres fixes ne préserve pas nécessairement les contraintes de zêta.
Les deux côtés et le complément infini doivent être conservés. Le terme propre
OFF ne suffit pas à signer la variation totale. Sans fonctionnelle explicite
et démonstration de la contrainte arithmétique, cette voie reste une analogie.

Dans les quatre programmes, aucun TDD ne doit poser la loi recherchée puis
présenter sa conséquence comme une fermeture acquise. Formaliser les étapes
qui ont un contenu nouveau : identités exactes, pertes quantitatives, domaines,
convergence, coercivité, contraintes effectivement dérivées.

## 8. Conséquence pour le but terminal et mission suivante

Le but ouvert `authentic_engaged_cascade_forbids_insertion` extrait une
première rupture et un passage horizontal gelé. Aucun théorème disponible
dans ce contexte n'interdit arithmétiquement ce gel. Le cadre physique ne
fournit pas automatiquement une contradiction supplémentaire.

La mission suivante pour Luna est A : produire le développement exact de
l'énergie du reste depuis Mangoldt, identifier les corrélations manquantes,
et tenter une inégalité avec pertes explicites. Utiliser Mellin et
`compensation_closure_verdict` pour l'exclusion finale une fois une borne
indépendante obtenue ; ne pas refaire l'anti-compensation déjà acquise.

Verdict : la reconstruction et la visibilité d'une dette OFF sont établies.
La borne critique de la diagonale arithmétique est un acquis réel et pertinent.
La loi qui transfère ce contrôle au reste collectif manque encore. Aucune
nouvelle borne indépendante ni aucune preuve de RH n'est annoncée ici.

## 9. Vérification de cet audit

La sonde `CollectiveStabilityAuditProbe.lean` importe les modules pertinents,
affiche huit signatures et leurs axiomes. Elle ne crée ni nouvelle prémisse ni
théorème de fermeture. Son résultat figure dans `collective_stability_audit_probe.log`.
Le statut effectif et le périmètre de validation sont consignés dans
`collective_stability_validation.md`.
