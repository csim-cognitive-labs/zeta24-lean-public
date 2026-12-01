# Audit de RHV6Fresh et plan de fermeture pour Luna

Audit du 22 octobre 2026, sources au commit
`5c479d06f7635f7024a69119f352ca18476ef3e9`, branche `main`.
Cet audit ne change aucune définition ni preuve existante. Les rapports historiques
sont des pièces documentaires ; les signatures et les vérifications actuelles priment.

## 1. Verdict et périmètre

Le projet possède une chaîne analytique substantielle, des certificats finis de
comptage, une géométrie exacte des Tours et des réductions arithmétiques exploitables.
Il ne possède pas encore une majoration indépendante assez forte du reste collectif.
La propriété attendue est déjà définissable, et définie sous plusieurs formes :
ce qui manque est sa **dérivation depuis les poids premiers authentiques**.

Deux difficultés doivent être séparées :

1. Le but mathématique de `authentic_engaged_cascade_forbids_insertion`, ligne 854,
   reste `False`. Les faits présents ne fournissent pas la contradiction cherchée.
2. Un problème d'intégration supplémentaire a été reproduit : `GapTranslationInvariance`
   et `SpectralWindowProjection` définissent tous deux `RHV6Fresh.windowProjection`,
   avec des ordres d'arguments différents. Les deux sont importés dans `RHV6Fresh.lean`.
   Leur import commun échoue. Le build global s'arrête auparavant sur le premier point.

Il serait donc inexact de promettre que la résolution du seul but mathématique
suffirait, sans réparation d'intégration, à faire passer l'ensemble du build.

L'inventaire couvre tous les fichiers de `RHV6Fresh/`, plus les 14 fichiers TDD
directement présents dans `experiments/`. Ce n'est pas un audit de chaque ancien
projet RHV1–RHV5 ni une reproduction de toutes les expériences numériques historiques.
Le comptage exhaustif, les contrôles machine et la revue mathématique ciblée sont
trois niveaux distincts : un inventaire n'est pas une lecture humaine de 30 000 preuves.

## 2. Inventaire et compilations

Le script `project_audit_inventory.py` enlève les commentaires imbriqués et les
chaînes avant de compter les déclarations. Il fournit une entrée par fichier et
par déclaration avec son emplacement dans `project_audit/source_inventory.json`.

| Périmètre source | Nombre |
|---|---:|
| Modules sous `RHV6Fresh/` | 512 |
| Déclarations `theorem` | 4 649 |
| Déclarations `lemma` | 25 234 |
| Total théorèmes et lemmes nommés dans les sources | 29 883 |
| Définitions reconnues par l'inventaire | 913 |
| Structures / inductifs | 58 / 1 |
| Théorèmes et lemmes des fichiers ZetaBox et EulerMaclaurin | 24 495 |
| Théorèmes et lemmes hors de ces certificats | 5 388 |
| Sous-ensemble Terminal hors de ces certificats | 3 191 |

Ces catégories sont définies par les chemins, pas par une mesure de nouveauté
mathématique. Les certificats sont utiles, mais une inégalité numérique élémentaire
et un théorème de Mellin ne représentent pas le même apport. Le chiffre historique
« plus de 1 300 » n'est donc plus un inventaire adéquat du code actuel.

Contrôles exécutés :

- `lake build RHV6Fresh` : **échec**, but historique à `DemonstrationChain.lean:854:39`.
- Build ciblé des **511 autres modules** : **succès**, message `Build completed successfully (9344 jobs)`.
  Cela vérifie les modules séparément et leurs dépendances ; cela ne prouve pas
  qu'ils peuvent tous être importés ensemble sans conflit de noms.
- Les **14 fichiers TDD** passent individuellement. Les sorties d'axiomes imprimées
  ne contiennent pas `sorryAx`. Voir `project_audit/tdd_results.json` et les logs.
- Sonde d'import des deux projections : **échec reproductible**, dans
  `project_audit/import_collision.log`.
- Aucune occurrence de `sorry` ou `admit` comme token de code dans les 512 sources
  après suppression des commentaires. Cela n'efface pas les buts non résolus :
  Lean emploie `sorryAx` dans les déclarations élaborées après une erreur.
- Le build actuel imprime `sorryAx` pour `riemannHypothesis_terminal` et
  `mirror_domination_premise_iff_riemannHypothesis`. Ces déclarations terminales
  actuelles ne sont pas des preuves acceptables de RH ou de leur équivalence.

Le relevé exhaustif des axiomes a terminé avec **EXIT=0 dans les deux
environnements compatibles**. Il couvre **51 052 déclarations de type théorème**
des 511 modules importés, auxiliaires générés par Lean compris. Toutes dépendent
uniquement d'un sous-ensemble de `propext`, `Classical.choice`, `Quot.sound`.
**Aucune ne dépend de `sorryAx` ni d'un autre axiome.** Le module terminal en
échec est explicitement exclu de ce résultat. Le tableau déclaration par
déclaration est `project_audit/theorem_axioms.tsv` ; la méthode utilisée est
`Lean.collectAxioms`, celle de `#print axioms`.

Les logs de l'inventaire noyau sont séparés en environnements compatibles.
Une liste d'axiomes standard ne signifie pas qu'un théorème est inconditionnel :
ses arguments, les hypothèses de section et les classes de type doivent encore
être lus. Les sorties `#print axioms` ne remplacent jamais la lecture de la signature.

## 3. Acquis mathématiques utilisables

| Acquis | Théorèmes / modules exacts | Portée et hypothèses réelles |
|---|---|---|
| Premiers, rangs, événements, états | `Foundation`, `Grammar/Mod6Rigidity`, `fnPrimeAtRank`, `state6`, `gapClass6` | Arithmétique des premiers ; les règles modulo six s'appliquent après les petits premiers exceptionnels. |
| Masse arithmétique intégrée | `PrimeBlockDecomposition.primeMass` (nom Lean `RHV6Fresh.primeMass`), `smoothedVonMangoldtSum_natCast` | Identité finie exacte avec toutes les puissances de premiers ; pas une borne critique. |
| Fond et couverture entre entiers | `background_sub_half_le`, `remainder_cover`, `remainder_growth_of_blocks` | Le passage d'une borne sur tous les blocs entiers à tous les réels est déjà démontré. |
| Séparation premiers / puissances | `primeMass_split`, `powerPart_le`, `primeMass_blocks_of_prime_blocks` | La part des puissances est contrôlée par `2 N^(3/2) log N`, absorbable avec epsilon ; le défaut signé des seuls premiers reste ouvert. |
| Partition grammaticale pondérée | `primePart_four_transitions`, `prime_blocks_of_transition_bounds` | Quatre transitions avec poids `log p (N-p)` et bord explicite `{2,3}`. La partition ne produit pas la compensation. |
| Borne arithmétique acquise | `smoothedRemainder_linear_growth`, `primeMass_block_linear` | Borne linéaire du reste / quadratique de la masse centrée, sans RH. |
| Compensation logarithmique authentique | `rank_mertens`, `logGapResidual_cumulative_bounded` | Borne uniforme explicite pour la somme de `log(p_next/p)-log(p)/p`, sans RH. C'est une amélioration réelle sur la borne logarithmique triviale. |
| Résidu exact des écarts | `windowResidual_eq`, `cumulativeResidual_eq`, `cumulativeResidual_shift` | Le résidu cumulé corrigé est exactement `p_m-rankTheta m`. Tous les termes et les bords sont identifiés. |
| Énergie collective et canaux | `cumulativeResidual_sq`, `windowResidual_sq_split`, `cross_eq_sum_classCross`, `residualMode_inverse`, `residualMode_energy` | Identités exactes ; aucune borne automatique du canal commun à partir des canaux différentiels. |
| Formule explicite lissée | `smoothedRemainder_eq_tsum_residueTerm`, `localSynchronization`, `imposed_contribution_eq` | Identités pour les vrais zéros ; soustraire les autres contributions isole formellement une contribution, sans fournir une borne sur le complément. |
| Anti-compensation analytique | `cpow_series_growth_fibre_zero`, `radial_strip_of_remainder_growth` | Sous une borne globale, Mellin lit séparément les exposants ; les conditions de sommabilité/localité sont établies dans les applications. |
| Exposant critique | `remainderExponent_mem_bracket`, `mirror_pair_exponent_le_remainderExponent` | Sans RH : exposant entre un demi et un, chaque paire miroir au-dessous de cet exposant. |
| Fermeture analytique | `riemannHypothesis_iff_remainder_growth_all_eps`, `riemannHypothesis_iff_remainderExponent_eq_half` | Équivalences compilées, non preuves de leur côté arithmétique. |
| Ancre finie certifiée | `three_arrivals_certified`, `anchor_permanent`, `arrivals_count_fifteen`, `arrivals_count_twentytwo`, `arrivals_count_twentyeight` | Trois premières arrivées ON, comptages 1, 2, 3 aux hauteurs 15, 22, 28. Ne transmet pas ON à l'infini. |
| Géométrie des Tours | `Tower/Incidences`, `TangentialInversion`, `TranslationVsProgression`, `GeometricEnergyRaccord` | Contacts authentiques, inversion avec domaines appropriés, largeur intra-Tour, comparaisons de cellules. Aucune séparation minimale universelle inter-Tours n'en découle. |
| Certificat OFF | `mirror_pair_both_present`, `off_amplification_certificate`, `mirror_exceeds_domination_at_prime` | Un OFF impose son miroir et un dépassement à un premier témoin ; l'interdiction de ce dépassement reste à produire. |
| Raccord sous domination | `first_off_arrival_impossible_of_domination`, `low_arrival_impossible_of_one_prime` | Conséquences conditionnelles ; le mot « domination » ne désigne pas un acquis universel. |
| Extraction et tolérances analytiques | `isolatedMode_projection_ratio`, `isolatedMode_radial_inversion`, `radial_estimator_perturbation_bound` | Outils complexes à fréquences réelles déjà disponibles. La borne d'erreur de l'estimateur exige une borne relative explicite du complément sur deux fenêtres. |

Le patrimoine pertinent n'est pas seulement géométrique. Le contrôle du fond, la
couverture entre entiers et le traitement des puissances éliminent déjà plusieurs
obligations qu'il ne faut pas rouvrir à chaque TDD.

## 4. Ce que les expériences ont réellement ajouté

| Série | Apport utilisable | Limite |
|---|---|---|
| E111–E116 | Contacts, traduction des énergies en positions, audit translation/progression | Identités souvent vraies pour toute position radiale. |
| E202–E205 | Vues de comptage et comparaison des contributions | Les canaux de comptage et le reste lissé ont des noyaux distincts. |
| E327–E331 | Pistes de compensation, termes croisés, complément, extraction fréquentielle | Corrélations et calculs finis ne bornent pas les queues infinies. |
| E345–E351 | Normalisations clarifiées ; projection complexe ; amplification et dérive | Les lois universelles de stabilité de mode sont des caractérisations de ON/RH. |
| E352–E357 | Télescopage des transitions et fenêtres fixes ; contre-modèles pondérés | L'équilibre des nombres de transitions ne contrôle pas leur masse pondérée. |
| E358–E363 | Corpus de 100 fenêtres ; mots de classes de longueur 2–12 et raccords | « Exhaustif » concerne les mots observés de classes, pas tous les écarts exacts ni une grammaire sémantique complète. Les familles riches restent à spécifier. |
| E364–E370 | Signaux fixes, résidus incluant les puissances, inversions de contrôle | Estimations numériques et contacts générés depuis les zéros ne constituent pas une inversion indépendante certifiée. |
| E371–E376 | Détection de pics distincts, ajustement joint, appariement sans obligation, scénarios quartets | Protocole partiel, pas de tolérance certifiée ni de preuve de position des zéros. |

Corrections nécessaires à mon bilan précédent E371–E376, constatées dans le code :

- E371 échantillonne **700 rangs premiers**, donc pas 700 points uniformément
  espacés en logarithme. La projection simple doit tenir compte de cette géométrie.
- La méthode appelée « variable-projection » dans le JSON ajuste en réalité
  conjointement fréquences et coefficients ; l'élimination linéaire des coefficients
  n'est faite qu'à l'initialisation. Le plafond est `max_nfev=18`, sans statut de
  convergence publié. Prony, matrix pencil et ESPRIT ne sont pas implémentés ici.
- E372 emploie un appariement glouton avec seuil heuristique, non une tolérance
  déduite de contrôles indépendants. Toutes les estimations de beta sont `None`.
- E373 utilise une seule grille synthétique, sans campagne multi-précision ni
  bruit effectivement injecté ; comparer deux listes triées ne remplace pas un
  appariement en présence de modes manquants.
- E374 contrôle seulement l'étage zéro en précision machine, avec une perturbation
  finie. Il ne certifie pas une propagation d'erreur uniforme aux étages 0–100.
- `TDD_ExactFixedSpectralSignal` définit une somme de cosinus à fréquences réelles,
  sans la phase générale ni les coefficients complexes du signal exact demandé.
  Congruence et télescopage sont corrects, mais ne prouvent pas cette identification.
- `TDD_ContactErrorPropagation` prouve l'inversion de la largeur et sa non-nullité,
  pas une borne de propagation d'erreur.
- `compatible_on_does_not_certify_zero` a pour conclusion `True`. Ce théorème
  trivial ne formalise pas une impossibilité de certifier un zéro.

Ces limites n'annulent pas les théorèmes corrects. Elles interdisent de compter
les livraisons comme des obligations scientifiques entièrement satisfaites.
Le module antérieur `SpectralWindowProjection` contient déjà un meilleur théorème
de perturbation à réutiliser, une fois le conflit de noms résolu.

Convention d'indices vérifiée : E355 et E358 éliminent les premiers 2 et 3 via
`primes[2:]`. Leur première fenêtre commence donc à 5. Dans les formules Lean
ci-dessous, `p_0=2`. Luna doit transporter explicitement le décalage de deux rangs
et les termes de bord ; il ne faut pas comparer silencieusement ces deux origines.

## 5. Les builds verts à prémisse unique : historique exact

Signatures vérifiées avec `git show`, sans changer de branche :

| Commit | Condition terminale | Statut historique et logique |
|---|---|---|
| `fcbfb025` | Domination du miroir aux premiers, sur les passages d'historique ON | Le journal annonce EXIT=0 ; la signature de `riemannHypothesis_terminal` prend explicitement `hDomPrime`. L'équivalence de cette prémisse avec RH est écrite dans le même fichier. |
| `85bdd271` | Un seul premier au-delà de l'horizon du miroir | Réduction du domaine du témoin ; l'obligation reste équivalente à ON dans le cas concerné. |
| `fb8681dc` | Un seul point réel au-delà de l'horizon | Même contenu fermant, formulation plus courte ; pas de preuve arithmétique nouvelle. |
| `e24427f3` | Raccord à un contact du premier dépassement | Condition locale équivalente à la position ON de l'arrivée. |
| `5adb654d` | `GrammarTransportAtEvent` | La signature terminale prend explicitement `hRaccord`. La loi est équivalente au raccord radial recherché. |
| `974d2243`, puis `421b5064`, `22ef59f0` | Non-insertion authentique demandée sans paramètre | Le corps doit désormais produire lui-même la contradiction. Le but `False` demeure. |

Les anciens builds n'ont pas été recompilés sous leur toolchain et leur ensemble
de dépendances historiques dans cet audit. Les journaux établissent une déclaration
de réussite à ces commits ; les signatures vérifiées établissent sans ambiguïté
leur nature conditionnelle. Ils ne prouvent pas un build vert actuel.

La route `hGain` est à distinguer : l'historique de `FirstGainPremise` documente
`hDom → RH`, mais le raccord `hGain → hDom` demeure ouvert. Compter une unique
prémisse nommée ne supprime pas les obligations de représentation, d'interaction
et de transport nécessaires pour l'utiliser. L'identité `D_n = E_n + 2 I_n`
explique pourquoi le gain collectif ne majore pas automatiquement l'énergie propre.

Je confirme donc l'existence des versions conditionnelles vertes. Les décrire
comme une fermeture indépendante acquise puis perdue aurait été incorrect.

## 6. Pourquoi le dernier but ne se ferme pas

Le contexte complet est conservé dans `project_audit/terminal_goal.log`.
Sa structure est la suivante :

1. Un passage miroir horizontal est supposé ; on en déduit la négation de RH.
2. `exists_first_regime_break` extrait la première arrivée basse, avec tout son
   historique ON. `first_regime_break_profile` établit le passage vertical entrant.
3. `low_arrival_freezes_cascade` établit le passage horizontal sortant et la
   constance de ses décalages. C'est le fait `hFrozen`.
4. La lecture fréquentielle, les contacts miroirs distincts, les contributions
   imposées et la synchronisation arithmétique exacte sont tous en contexte.
5. Il manque une conséquence indépendante des premiers incompatible avec cette
   configuration. Aucune borne critique n'est fournie par les identités précédentes.

Un pas horizontal gelé n'est pas, à lui seul, une contradiction : c'est précisément
la configuration d'une paire miroir à même hauteur. Les contacts distincts sont
compatibles avec ce gel. La reconstruction totale donne une égalité, pas un
contrôle du signe ou de la taille du complément.

Les TDD actuels vérifient surtout les flèches **après** la borne manquante.
Ajouter des faits vrais pour toute partie réelle ou des équivalences supplémentaires
ne donne pas à `linarith` une inégalité nouvelle. Ce n'est pas un problème de
syntaxe, de namespace ou de recherche de tactique dans le but mathématique.
Cela ne prouve pas non plus que les acquis ne peuvent mener à une preuve : il
reste possible d'en tirer une nouvelle estimation, mais cette estimation doit
être formulée et démontrée.

Distinction cruciale : une condition suffisante à RH ne peut pas être logiquement
plus faible que RH dans la même théorie. Son équivalence à RH n'interdit pas de
chercher à la prouver. « Indépendante » doit signifier ici **démontrée sans utiliser
RH ou une condition non démontrée qui la réintroduit**, et non « sans lien logique
avec RH ». Une prémisse courte n'est pas nécessairement une petite difficulté.

## 7. Manques précis, sans rouvrir les acquis

### Verrou central

Le contrôle **signé, pondéré et uniforme** des sommes premières centrées, assez
fort pour diminuer l'exposant de croissance du reste lissé. Les puissances de
premiers, le fond, la couverture réelle et la lecture Mellin sont déjà traités.

### Obligations propres aux voies choisies

- Grammaire : formaliser les familles riches et une loi sur les poids réels,
  la position et les compositions ; modulo six seul ne suffit pas. Les témoins
  `residual_not_function_of_transition` et `residual_not_function_of_two_gap_state`
  réfutent des descriptions locales précises, pas toute loi arithmétique future.
- Fenêtres : contrôler les sommes signées et les préfixes terminaux, puis toutes
  les échelles. Une fenêtre de 5 000 écarts n'a pas une longueur logarithmique fixe.
  Deux fenêtres stables séparément peuvent accumuler un biais de même signe.
- Spectre : majorer le complément avec les bons coefficients avant d'appliquer
  l'inversion. L'anti-compensation asymptotique de Mellin est déjà disponible ;
  l'identifiabilité numérique d'une troncature est un autre problème.
- Mertens : ne pas identifier `logGapResidual` et `gapResidual / p`. Leur différence
  est `g/p - log(1+g/p)`, positive, dont l'accumulation doit être contrôlée.
- Certification : les 36 hauteurs décimales utilisées par les scripts ne sont
  pas, à elles seules, 36 certificats Lean de position et de comptage.

Les anciennes lois `PNoRegimeChange`, progression verticale universelle, absence
de passage nul, domination universelle, stabilité de chaque mode et
`collectiveBudget_iff_following_onLine` ne sont pas des prémisses indépendantes
gratuites. Leurs formes universelles sont des caractérisations ou comportent les
hypothèses que leurs signatures exposent.

## 8. Cinq essais avec une seule condition de fermeture chacun

Ce sont des **contrats de recherche**, pas cinq théorèmes nouveaux. Le nombre de
conditions est syntaxique ; leur portée universelle est explicitée. Les essais
1, 2 et 4 sont prioritaires ; 3 est une tentative locale plus forte, donc à réfuter
rapidement si nécessaire ; 5 sert de référence fidèle à l'ancien build vert.

### Essai 1 — Somme pondérée au seul exposant qui exclut la première rupture

Pour une première arrivée basse `l`, poser
`alpha_l = (3/2 - beta_l)/2`. Alors `1/2 < alpha_l < 1-beta_l`.

**Une condition :** il existe `B` tel que, pour tout rang `m`,
`|weightedResidual alpha_l m| ≤ B`.

La contradiction est déjà compilée : `weighted_law_excludes_low` appliqué à `l`.
Dans le but historique, `l = canonicalMember n`. On ne demande ainsi qu'un
exposant intermédiaire pour cette rupture, pas d'emblée toute la famille epsilon.
La loi affirmée pour toute première rupture reste de force RH ; sous RH son
antécédent est vide. Elle n'est donc pas une découverte indépendante.

**Tentative concrète :** décomposer la somme en fenêtres, appliquer Abel avec les
positions exactes, isoler le défaut entre résidu logarithmique et résidu linéaire,
puis rechercher un majorant des queues signées. Tester d'abord un exposant fixé
à trois quarts. Une borne à cet exposant exclurait seulement les zéros plus à
droite que trois quarts ; elle ne fermerait pas RH.

**Succès intermédiaire :** une borne uniforme à un seul exposant strictement
inférieur à un, avec preuve issue des premiers. Pas une régression finie.

### Essai 2 — Défaut signé entre deux échelles de masse intégrée

Définir `E(N) = primeMass N - N²/2`, puissances comprises.

**Une condition :** pour tout epsilon positif, il existe `C_epsilon` tel que,
pour tout entier `N ≥ 2`,
`|E(N) - E(floor(N/2))| ≤ C_epsilon N^(3/2+epsilon)`.

En itérant la division par deux jusqu'à 1, une série géométrique donne
`E(N) = O_epsilon(N^(3/2+epsilon))`. `remainder_growth_of_blocks` donne alors
la borne du reste en `1/2+epsilon`, puis RH. Le lemme de récurrence géométrique
est à formaliser ; la suite des raccords existe déjà.

**Tentative concrète :** développer exactement la différence en contributions
de l'ancienne moitié et des nouveaux événements. Garder la soustraction du fond
avant toute valeur absolue ; répartir par transitions avec les poids réels.
Chercher une compensation entre ces deux contributions. Ne pas tester seulement
`N = 2^k` : cela laisserait les autres entiers sans contrôle.

**Raffinement :** viser d'abord `N^(7/4)` au lieu de `N^(3/2+epsilon)`.
Ce premier palier ne fermerait pas RH mais améliorerait réellement la borne.
La condition critique et la borne globale correspondante ont une force comparable ;
son intérêt est la décomposition locale exploitable, pas une faiblesse logique.

### Essai 3 — Budget d'énergie à chaque raccord grammatical

Poser `D(m)=p_m-rankTheta m`, `H(m)=p_m (log p_m)^4`,
et `V(a,b)=D(b)-D(a)`. Les blocs commencent en `a=5000j`.

**Une condition :** il existe `C ≥ 0` tel que, pour tout `j` et tout
`b` avec `a ≤ b ≤ a+5000`,
`2 D(a) V(a,b) + V(a,b)^2 ≤ C (H(b)-H(a))`.

La gauche est exactement `D(b)^2-D(a)^2`. Le télescopage sur les blocs entiers,
puis le dernier bloc partiel, donne `D(m)^2 ≤ D(0)^2+C(H(m)-H(0))`, donc
`|D(m)| = O(sqrt(p_m) log²(p_m))`. Le raccord terminal
`riemannHypothesis_of_cumulative_residual_bound` existe.

Cette loi locale est **plus exigeante** que la simple borne cumulée ; RH ne
garantit pas automatiquement cette monotonie corrigée. Il serait incorrect de
l'annoncer probable à partir de la stabilité des fréquences.

**Tentative concrète :** mesurer les rapports des incréments positifs d'énergie
aux incréments de `H`, garder les pires témoins et les positions. Tester tous les
préfixes de chaque fenêtre, pas seulement ses extrémités. Les termes croisés de
`windowResidual_sq_split` permettent de localiser les violations.

**Raffinement si échec :** chercher un potentiel explicite issu d'un état
grammatical enrichi qui absorbe les pics ; exiger une formule finie non définie
comme « la somme des erreurs passées ». Sans majoration indépendante de ce
potentiel, le raffinement n'a rien résolu. Ne pas poursuivre ce candidat si les
données exigent des constantes croissant systématiquement avec l'horizon.

### Essai 4 — Un lemme d'amélioration automatique de l'exposant

**Une condition :** pour tout exposant admissible `theta > 1/2`,
`(theta+1/2)/2` est encore admissible pour le même reste lissé.

L'exposant un est déjà admissible. L'itération produit trois quarts, cinq huitièmes,
puis une suite convergeant vers un demi. Les constantes peuvent dépendre du rang
de l'itération ; aucune uniformité de ces constantes n'est nécessaire pour
borner l'infimum. La route `remainderExponent` ferme ensuite RH.

**Tentative concrète :** viser uniquement le premier pas, de un à trois quarts,
par les différences de masses de l'essai 2 et une identité signée. Si le raisonnement
se généralise, prouver le lemme paramétrique ; sinon conserver le palier obtenu.
Une application de Cauchy–Schwarz sans contrôle des corrélations ne suffit pas.

Le lemme complet est lui-même de force RH : RH fournit la borne racine carrée,
et sa monotonie fournit tous les exposants supérieurs. Son intérêt est d'organiser
des progrès mesurables plutôt que de demander immédiatement le seuil critique.

### Essai 5 — Un seul premier témoin, référence du build historique

**Une condition :** sur le passage de première rupture, il existe un premier
au-delà de `mirrorHorizon` où la contribution du miroir reste sous le champ
du premier zéro ON.

`low_arrival_impossible_of_one_prime` donne la contradiction. C'est bien la
forme locale de l'ancien build fermé à prémisse unique, et son équivalence
radiale est documentée par `one_prime_iff_onLine` dans son domaine.

**Tentative concrète :** construire ce contrôle depuis une fonctionnelle
arithmétique dont la décomposition complète et le reste sont majorés. Toute
estimation du complément doit être indépendante de la position ON du miroir.
La valeur du signal tronqué à 12, 24 ou 36 zéros ne suffit pas.

**Critère d'arrêt :** si la justification se réduit à « la grammaire est stable »
ou « le premier domine », aucun progrès n'a été fait. Ne conserver cet essai
comme piste active qu'après obtention d'un contrôle arithmétique nouveau du témoin.

## 9. Plan d'exécution confiable à Luna

### Lot A — Intégration et registre de preuve

Réparer le conflit de `windowProjection` en conservant les deux conventions
explicitement nommées et en prouvant leur conversion, sans changement sémantique.
Vérifier tous les consommateurs : l'ordre des paramètres réels diffère et Lean
ne détecterait pas une permutation de réels bien typée mais mathématiquement fausse.
Intégrer explicitement `CriticalRemainderIntegration` au graphe voulu ; le module
était absent des objets compilés avant ce build ciblé et n'est pas importé par
la racine actuelle. Garder le but terminal ouvert.

Livraison : test d'import commun, inventaire des signatures et axiomes ; aucun
nouveau théorème conditionnel présenté comme une preuve indépendante.

### Lot B — Contrats et tests discriminants

Écrire les contrats des essais 1–4 dans des modules expérimentaux distincts.
Réutiliser les fermetures existantes, sans recopier leurs preuves. Formaliser
seulement les raccords nouveaux nécessaires : récurrence de demi-échelle,
télescopage d'énergie et itération des exposants.

Pour chaque contrat, fournir un modèle abstrait satisfaisant les règles déjà
connues mais violant, si possible, la propriété candidate. Distinguer ce modèle
d'un contre-exemple sur les vrais premiers. Tester aussi les premiers authentiques.

### Lot C — Expériences arithmétiques utiles à la preuve

Conserver les 100 fenêtres de 5 000 écarts et ajouter les préfixes partiels.
Mesurer `D`, les masses intégrées, leurs différences de demi-échelle, les sommes
pondérées et les termes croisés avec les mêmes conventions. Consigner les bornes
maximales, pas seulement des moyennes ou des fréquences de patterns.

Séparer découverte F1–F50 et validation F51–F100 ; réserver ensuite un horizon
plus lointain. Une constante ajustée sur l'ensemble des données n'est pas une
prédiction hors échantillon. Documenter les erreurs d'arrondi des sommes signées.

### Lot D — Recherche de preuve, ordre de priorité

1. Essai 2 : développer le défaut exact et tenter un premier exposant sous un.
2. Essai 1 : exploiter Abel/Mertens en contrôlant explicitement le défaut de poids.
3. Essai 4 : tester si une amélioration acquise s'itère.
4. Essai 3 : conserver seulement les lois d'énergie qui résistent aux témoins.
5. Essai 5 : réutiliser le témoin si les étapes précédentes produisent sa majoration.

Chaque itération doit livrer soit une inégalité prouvée, soit un contre-exemple
explicite, soit un sous-but exact plus exploitable. Une nouvelle équivalence seule
ne compte pas comme amélioration de la borne.

### Lot E — Réintégration terminale

Lorsque l'une des bornes arithmétiques est réellement prouvée, l'appliquer à la
première rupture extraite dans le but historique. Vérifier la dépendance complète
du théorème terminal et son absence de `sorryAx`, puis relancer le build global.
Tant que cela échoue, publier le sous-but et la meilleure borne prouvée, même si
des modules conditionnels passent.

## 10. Conclusion de direction scientifique

Le meilleur changement de stratégie est de mesurer le progrès par la réduction
d'un exposant ou par le contrôle d'un terme signé auparavant libre. Le nombre
de théorèmes, la finesse des contacts et la stabilité des fréquences ne constituent
pas à eux seuls cette réduction.

La piste grammaticale reste ouverte et mérite un travail ciblé sur les poids,
les positions et les termes croisés. Les acquis de Mertens, de décomposition
premiers/puissances, de couverture et de Mellin permettent désormais un programme
plus précis qu'au temps du premier build conditionnel vert. Ils ne fournissent
pas encore la majoration manquante. Luna peut implémenter les lots ; la validation
doit rester fondée sur les signatures, les axiomes, les contre-exemples et les
builds effectivement reproduits.
