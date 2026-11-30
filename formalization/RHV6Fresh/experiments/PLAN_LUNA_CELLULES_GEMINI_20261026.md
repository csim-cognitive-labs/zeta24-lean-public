# Plan d’implémentation pour Luna — sélection géométrique et certificat premier

Date : 2026-10-26. Cible : fermer `authentic_engaged_cascade_forbids_insertion`, puis obtenir un terme inconditionnel de type `RiemannHypothesis`. Livrable présent : plan et sondes, aucune modification de la chaîne Lean.

Complément demandé par l’auteur : conserver toutes les rigidités dans le système conjoint de contradiction. Voir le [modèle de dépendances et de composition](constraint_correlation_20261026/MODELE.md), son catalogue exhaustif des modules compilés et les huit compositions de `Terminal/ConstraintCorrelation.lean`, intégrées ensuite au build unique. Aucune contrainte n’est écartée parce qu’elle ne ferme pas le but isolément ; toute jointure doit respecter les mêmes objets, poids, canaux et quantificateurs.

## 1. État vérifié et point de départ

README lus intégralement : `/opt/NeuroSymbolicModel/README.md`, `/opt/zeta24-lean/README.md`, `formalization/README.md`, `formalization/RHV6Fresh/README.md`. Le premier renvoie au dépôt frère depuis le 25 octobre. Tout le travail RH doit rester dans `zeta24-lean`.

`scripts/status.sh` rapporte le build enregistré : EXIT=1, une erreur `Terminal/DemonstrationChain.lean:856:39`, théorème `authentic_engaged_cascade_forbids_insertion (p : TZeroPassage) : ¬ HorizontalMirrorRealization p`, but `False`. Le contexte possède la première rupture basse, son historique ON, le gel du passage sortant, la reconstruction exacte et la bande sans zéro. Le script compte 26 faits et aucune ligne de clôture qui les consomme. Aucun `sorry` explicite ne signifie pas absence de `sorryAx` : le relevé terminal contient ce dernier à cause du but ouvert.

Une nouvelle compilation est lancée et son résultat sera consigné dans `gemini_cells_luna_20261026/build_summary.md`, avec son journal propre. Ne pas confondre l’horodatage de copie du journal ancien avec une nouvelle exécution.

## 2. Corrections mathématiques préalables

Poser `T > 0`, `S > 0`, `φ(β,T)=arctan(T/β)`, `x=(T log S−φ)/π`, `W=π/T`, et `C(k)=exp((φ+kπ)/T)`.

**Deux conventions distinctes.** Gemini propose `kF=⌊x⌋`, qui sélectionne `[C(kF), C(kF+1)[`. Le code authentique emploie `kP=⌈x⌉−1`, qui sélectionne `]C(kP), C(kP+1)]`. Pour `x∉ℤ`, les indices coïncident. Pour `x=m∈ℤ`, `kF=m` et `kP=m−1`. Ne jamais remplacer `pivotCoordinate` par le plancher sans un lemme de raccord qui traite cette frontière.

**La stricte inégalité proposée n’est pas déduite.** Avec le plancher :

`C− ≤ S < C+`, `C+=C− exp W`, donc `C+ ≤ S exp W`.

De `S exp W ≤ P`, on déduit seulement `C+ ≤ P`. Pour conclure `C+ < P`, il faut `S exp W < P`, ou `C− < S` et `S exp W ≤ P`. L’égalité de la borne supérieure équivaut à `S=C−`. Exemple exact générique : `φ=π/4`, `T=5π/(4 log 2)`, `S=2^(1/5)`, `k=0`, `P=2`. Alors `C+=S exp W=P`. Ce n’est pas un zéro authentique ; cela réfute l’implication géométrique générique sans condition de frontière. Sous `TrueZero`, l’exclusion de cette frontière serait un lemme supplémentaire à prouver.

Avec la convention existante du pivot, `C−<S≤C+` donne au contraire `C+<S exp W`. Ainsi `S exp W≤P ⇒ C+<P` est valide pour **cette** cellule. Conserver les deux variantes avec des noms distincts.

**Critère exact, plus faible que la borne absolue.** Si `f=x−⌊x⌋∈[0,1[`, alors

`log(C+_F/S)=(1−f)W` et `C+_F<P ↔ log(P/S)>(1−f)W`.

Pour le pivot, poser `dP=⌈x⌉−x∈[0,1[` :

`log(C+_P/S)=dP W` et `C+_P<P ↔ log(P/S)>dP W`.

La condition `log(P/S)>W` est donc suffisante mais non nécessaire. La phase résiduelle donne la quantité précise à confronter à la grammaire ; ne pas abandonner une cellule dont le déficit exact est démontrable simplement parce que la borne uniforme échoue.

## 3. Réutiliser les théorèmes existants

| Besoin | Source existante | Travail réel restant |
|---|---|---|
| Encadrement de l’ancrage | `Direct/PivotCell.lean`: `entry_lt_pivot`, `pivot_le_lastRay`, `pivotCoordinate_unique` | Variante plancher et raccord aux frontières |
| Largeur logarithmique | `contactAt_consecutive_logWidth`, `FirstExceedanceRaccord.event_stage_width` | Borne exponentielle et caractérisation de son égalité |
| Miroir même cellule ou suivante | `Terminal/ReadingArithmetic.lean`: `mirror_phase_lt`, `towerPosition_mirror_sub`, `pivotCoordinate_mirror_mem` | Le sens demandé existe déjà pour le pivot ; variante plancher seulement si utile |
| Écart premier contre largeur | `ReadingArithmetic.sameRing_imp_gap_lt_pi`, `coordinate_lt_of_gap_ge_pi` | Instanciation sur `occurrence` et `expectedMinimumPrime` ; seuil `≥ W` déjà suffisant pour deux cellules semi-ouvertes |
| Lecture du miroir via écart | `secondTower_reads_of_gap_ge_pi` | Ne pas renommer cette lecture en contradiction |
| Premier suivant imposé | `Grammar/ExpectedMinimum.lean`: `expectedMinimumPrime_eq_laterOccurrence`, `eventIndex_succ_of_passage` | Relier le rang à la cellule choisie sans hypothèse circulaire |
| Cellule portée authentique | `Direct/PairTowers.lean`: `firstTower_cell_contains_expected`, `firstTower_contactPair_unique` | Justifier toute identification avec une cellule à ancrage commun |
| Raccord au premier partagé | `Terminal/TowerRaccord.lean`: `towerRaccordOf` | Le raccord existe aussi horizontalement ; son existence ne l’interdit pas |

Le résultat Gemini est exploitable comme sélection explicite, mais plusieurs composantes existent déjà. `FirstExceedanceRaccord` montre également que la disjonction des cellules est compatible avec le dépassement, et `localRaccord_iff_onLine` identifie une ancienne hypothèse de raccord à l’arrivée ON. Ne pas réintroduire cette hypothèse sous un nom de certificat.

## 4. Lot A — module géométrique autonome

Créer `RHV6Fresh/Terminal/GeometricCellSelection.lean`, sans import de `DemonstrationChain` ni de ses descendants conditionnels. Lire `CLAUDE.md` et les trois maîtres avant toute modification Lean. Le module doit être autonome dans ses dépendances, pas devenir une nouvelle cible terminale concurrente.

1. Définir uniquement le nouvel indice plancher ; réutiliser les contacts existants sur `TrueZero`. Si un noyau paramétrique est nécessaire, démontrer ensuite sa spécialisation par égalités aux objets existants.
2. `geometricCell_contains_anchor` : propriétés du plancher ⇒ `k≤x<k+1` ⇒ multiplication par `π`, division par `T` ⇒ monotonie de `exp` ⇒ encadrement.
3. `geometricCell_upper_bound` et son cas d’égalité : formule exacte du pas ⇒ multiplication de `C−≤S` par `exp W>0`.
4. `floor_selection_eq_pivot_off_contacts` et `floor_selection_at_contact` : traiter explicitement les deux cas, sans présupposer qu’un premier ne peut être un contact.
5. `mirror_cell_index_cases` : `0<β<1/2` ⇒ `φ−>φ+>0`, `φ−−φ+<π/2` ⇒ `0<δ=(φ−−φ+)/π<1/2` ⇒ `⌊x+δ⌋∈{⌊x⌋,⌊x⌋+1}`. Utiliser directement le décalage bas/miroir ; combiner deux estimations séparées par rapport à la ligne pourrait perdre une unité.
6. Ordres des contacts : même indice ⇒ différence des logarithmes `−δW<0` ; indice suivant ⇒ différence `(1−δ)W>0`. Même preuve pour les indices plafond. « Même indice » ne veut pas dire « mêmes bords ».
7. Séparation des événements : deux points dans une même cellule semi-ouverte ont un écart logarithmique strictement inférieur à `W`. Donc `r≥W` suffit pour exclure la coappartenance. Réutiliser `coordinate_lt_of_gap_ge_pi` pour la version authentique.
8. `geometric_upper_below_expected_prime` : versions plancher stricte / hors frontière et version pivot avec prémisse large, puis critères exacts en `f` et `dP` ci-dessus.

Chaque preuve doit consommer ses causes : arrondi, positivité, phase, monotonie. Ne pas créer une structure dont un champ serait précisément l’inégalité finale à démontrer.

## 5. Lot B — choisir l’ancrage sans fabriquer le déficit

Pour un passage authentique `a→b`, fixer **avant toute comparaison** `S=occurrence a` et `P=expectedMinimumPrime a=occurrence b`. Le choix ne dépend ni du signe du résultat ni d’une recherche de premier après coup. Comparer ensuite les deux grilles à cette même valeur `S`.

Deux obstacles doivent devenir des obligations explicites :

* La cellule de `a` lue à `occurrence a` n’est pas, par définition, sa cellule portée à `expectedMinimumPrime a`. Si l’écart dépasse `W`, les théorèmes existants prouvent justement que ces cellules diffèrent. Un déficit sur la première ne contredit donc pas l’atteinte de `P` sur la seconde.
* Si l’on choisit plutôt `S=P` pour récupérer le raccord porté, la sélection contient `P`. Il devient impossible d’obtenir `C+<P` pour cette même cellule. On ne peut résoudre le raccord en changeant silencieusement d’ancrage.

Pour le miroir `a*`, les événements propres sont `occurrence a*` et `expectedMinimumPrime a*`. Le code a déjà retiré la substitution de son pivot par celui de `a`. Distinguer également le miroir de `a` du successeur canonique : la réflexion donne l’existence du miroir, pas automatiquement leur consécutivité. `mirror_sourceIndex_of_consecutive` exige cette dernière comme hypothèse. Si la preuve travaille sur la première rupture et son successeur, traiter les autres membres éventuels de la fibre ou démontrer la consécutivité requise.

Livrable B : un tableau des objets effectivement utilisés (`a`, `b`, miroir, rang, `S`, `P`, indice, orientation, contact terminal), accompagné des égalités Lean qui autorisent chaque substitution. Pour une seconde Tour inversée, le dernier rayon est le contact inférieur de la grille croissante : ne pas l’appeler `C+`.

## 6. Lot C — certificat arithmétique et véritable implication manquante

Hypothèse de recherche Hgap : au passage pertinent, `T log(P/S)≥π`. Le code fournit `P>S` et des bornes grammaticales telles que `p_{n+2}≥p_n+6` ; celles-ci ne donnent pas cette comparaison à `T` sans raccord quantitatif supplémentaire. Un plancher à deux pas ne fournit pas un plancher sur chacun des pas. Auditer les signatures avant de déclarer Hgap déduite.

Hypothèse de recherche Hphase : même si Hgap échoue, la grammaire et le passage imposent `log(P/S)>dP W` (ou `(1−f)W`). C’est une cible plus fine, pas un acquis. Sa preuve doit utiliser les poids premiers exacts ou un autre invariant déjà démontré qui contraint la phase ; l’ordre des premiers seul n’y suffit pas.

**Raccord causal indispensable Hreach :** la reconstruction arithmétique et le passage authentique doivent imposer `P≤C+` à la **même** cellule et dans la **même** orientation que celle pour laquelle Hgap/Hphase donne `C+<P`. L’atteinte déjà démontrée pour la cellule sélectionnée sur `P` ne constitue pas Hreach pour celle sélectionnée sur `S`.

La chaîne visée est donc :

`passage authentique + reconstruction exacte + poids premiers`

`⇒ obligation de lecture de P dans une cellule précisément identifiée`

`⇒ P≤C+`,

tandis que `certificat premier indépendant + sélection géométrique ⇒ C+<P`, puis `False` par transitivité.

Cette forme rend le verrou visible : deux inégalités incompatibles sur le même objet. Elle n’autorise pas à poser Hreach ou Hphase comme axiomes, ni à définir « passage authentique compatible » par leur conjonction. Si le certificat se révèle équivalent à l’exclusion OFF sous les hypothèses disponibles, publier cette réduction et chercher sa cause en amont.

Dans chaque branche miroir, l’ordre de deux contacts ne garantit pas qu’un premier soit franchi. Pour établir un franchissement, identifier un entier premier `q` de l’intervalle par certificat exact, ou une différence de comptage de premiers strictement positive. Une charge de von Mangoldt positive peut provenir d’une puissance première ; elle ne certifie pas à elle seule un nouveau premier. La synchronisation par somme de tous les zéros n’oblige pas automatiquement chaque terme à atteindre un événement à son propre contact.

## 7. Expériences demandées à Luna et premières sondes

Exécuter `python3 experiments/gemini_cells_luna_20261026/probe.py`. Les sorties enregistrent 18 configurations paramétriques des deux branches et trois écarts premiers, à 80 chiffres. Les paramètres OFF sont libres, jamais présentés comme des zéros de ζ. Les cas de frontière ont une justification algébrique distincte, car un arrondi flottant ne décide pas l’intégralité.

La comparaison `101→103` échoue à `T=29` et réussit à `T=1000` : un écart premier et la positivité de `T` ne suffisent pas à forcer Hgap. Ce n’est pas une réfutation d’une loi sur les hauteurs authentiques. `3→5` à `T=29` fournit un autre contrôle positif.

Luna doit ensuite :

1. Sur les données ON déjà certifiées du dépôt, reconstituer les rangs exacts et mesurer `r/W`, `dP`, le déficit exact et les deux indices. Documenter tout décalage d’indexation ; ne pas substituer une liste de hauteurs à `canonicalMember` sans raccord.
2. Pour des miroirs synthétiques `β,1−β`, garder `S,P,T` fixés et varier uniquement `β`. Mesurer où l’indice saute et où un premier est réellement franchi. Faire tendre `β` vers `1/2` pour vérifier les zones où la cellule reste inchangée (`small_translation_cells_blind`).
3. Tester les ancrages `occurrence a`, `expectedMinimumPrime a`, et ceux propres au miroir séparément ; publier aussi les échecs. Aucun changement d’ancrage opportuniste.
4. Pour toute conjecture de raccord, donner un énoncé Lean précis et les résultats amont nécessaires, puis chercher un contre-exemple paramétrique. Un contre-exemple libre ne réfute que les prémisses qu’il satisfait ; un succès fini ne prouve aucune universalité.

## 8. Ordre d’exécution et critères de livraison

A (géométrie et frontières) → B (identité des objets) → C (certificat arithmétique + obligation de lecture) → intégration terminale. Priorité scientifique à B/C : éviter d’accumuler des lemmes de géométrie sans consommateur possible.

Compiler le module isolé pour le diagnostic, sans créer de seconde bibliothèque terminale. Examiner `#print axioms` des résultats réutilisés et nouveaux. Ensuite importer le module dans le build unique et lancer `lake build RHV6Fresh`. Tant que le raccord manque, conserver exactement le but terminal ouvert ; ne pas faire passer le build en ajoutant une prémisse.

Avant la clôture, vérifier le graphe d’imports et les axiomes pour exclure toute dépendance à `radius_premise`, `riemannHypothesis_terminal` ou au théorème ouvert lui-même. Le test final exige EXIT=0 et `#print axioms riemannHypothesis_terminal` limité aux axiomes standard, sans `sorryAx` ni hypothèse restante.

Rapport demandé à Luna : théorèmes réellement compilés ; correspondance des sept propositions initiales avec le code ; cas de frontière ; résultats et échecs expérimentaux ; implication exacte encore ouverte avec ses dépendances. Le progrès vers RH se mesure à la dérivation du raccord consommé par la contradiction, pas au nombre de constats ajoutés au contexte.
