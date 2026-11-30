# Grammaire modulo six, canaux et fermeture : audit additif

Sources examinées sur main, base e023ae385d087dde72a80cb0dc23bb03f2af8c92.
Ce document ajoute une direction de recherche ; il ne remplace aucun audit ni
aucune expérience. Le texte proposé est traité comme un programme à tester.

## 1. Ce que la direction apporte et ce qu'elle doit corriger

L'idée utile est de chercher une loi quantitative de composition valable pour
toute longueur, et de conserver les quatre transitions avec leurs poids réels.
L'alphabet à deux états est exact pour les premiers strictement supérieurs à 3.
Le type des transitions a quatre éléments. Cela ne veut pas dire que chaque
fenêtre réalise les quatre, ni que quatre unités matricielles sont quatre
transports inversibles : elles sont de rang un et leurs produits peuvent être nuls.

Le caractère chi3 vaut bien +1 et -1 sur ces deux classes. Mais une somme de
Mangoldt tordue par chi3 décrit une distribution signée, pas à elle seule toute
l'information d'adjacence. Le canal L(s,chi3) n'est pas le spectre de zêta.
Un coefficient commun égal à 1/2 pour une unité matricielle dépend du choix de
base normalisée. Avec nos masses, la coordonnée commune est leur somme ; la
normalisation n'ajoute aucune inégalité.

La formule explicite non lissée du texte est incomplète. Pour x>1, il faut psi0
(moyenne aux sauts), la somme symétrique en hauteur, -log(2 pi), et
-1/2 log(1-x^-2). Source : Strömbergsson, *Analytic Number Theory*, §13,
https://www2.math.uu.se/~ast10761/analtalt08/www_notes.pdf.
Le reste lissé de RHV6Fresh a son propre fond et les dénominateurs rho(rho+1).
Le transfert d'une estimation entre ces objets exige leurs identités exactes.

Le compteur W est non décroissant, pas strictement croissant. Sa positivité
n'est pas sa monotonie. Un saut permanent est parfaitement compatible avec
un compteur entier non décroissant initialement nul. Pour obtenir une
contradiction, il faut une borne supérieure indépendante ultérieure.
Le nouveau TDD démontre ce contre-modèle abstrait et un critère cofinal précis.

La rigidité d'Euler assure la reconstruction du signal authentique. Elle ne
fournit pas par elle-même une borne de taille critique de ce signal. Le théorème
`mirror_pair_exponent_le_remainderExponent` a déjà isolé le coût d'un OFF ;
c'est le budget arithmétique global qui reste absent.

## 2. Relecture des acquis et des expériences

| Source | Résultat utilisable | Conséquence pour la piste |
|---|---|---|
| Grammar/Mod6Rigidity | `prime_goodMod6`, `primeGapClass6_alternates` | Lois universelles d'états ; pas de contrôle des poids |
| Terminal/PrimeTransitionDecomposition | `primePart_four_transitions`, `powerPart_le`, `prime_blocks_of_transition_bounds` | Le raccord arithmétique existe, y compris bord et puissances ; conserver les signes |
| Terminal/PrimeGrammarQuantitative | `residualMode_inverse`, `residualMode_energy`, `logGapResidual_cumulative_bounded` | Un canal différentiel ne détermine pas algébriquement le commun ; Mertens donne un vrai contrôle mais à un poids différent |
| Terminal/OnRegimeInduction | `offLine_fiber_contribution_even`, `lineDefect_invariant_iff_riemannHypothesis` | La parité est acquise ; l'absence universelle de nouveaux défauts est déjà équivalente à RH |
| Terminal/LineCountingDefect | `lineDefect_zero_of_total_le_sign_changes` | Un certificat de comptage peut exclure OFF sur une bande ; une exhaustion infinie reste à établir |
| E130 | holonomie de quartet par rapports d'états | Le produit télescope aussi pour OFF ; ne pas relancer ce critère comme exclusion |
| E350 | canaux commun/différentiel, retours d'état, fenêtres appariées | Les pics différentiels rapportés concernent L(chi3). Aucun gain grammatical observé à longueur logarithmique appariée ; ce n'est pas une impossibilité théorique |
| E355–E363, audit projet §4 | conservation d'états, mots de classes, raccords | Distinguer support fini et règle universelle ; les familles riches ne sont pas intégralement reconstruites |
| E364–E376, audit projet §4 | reconstruction et calibration partielles | Aucun résultat de ces inversions ne certifie la queue infinie ou une position OFF |

Les nombres expérimentaux historiques ci-dessus sont relus dans leurs rapports,
pas reproduits intégralement dans cette itération.

Point de provenance : `sector_residue_one_parameter` se trouve dans
`formalization/rh_gap_criterion/RhGapCriterion/Round26DIChi3SpectralSeparation.lean`.
`grammarCombinedChannel_eq_sum_logDeriv` se trouve dans Round26DM du même ancien
projet et suppose Re(s)>1. Leur présence dans les fragments d'audit historique
ne constitue pas un import ni une recompilation dans RHV6Fresh.

Round26EA explique explicitement que `TrueZeroPrimePowerIntervalRealization`
est une cible. `RealizesPrimeHolonomyUpToUnitPhase` et
`RealizesHarmonicTowerModulus` sont les deux raccords requis. Le module un de
l'actif grammatical n'établit pas ces raccords pour les vrais zéros.
Regrouper ces obligations dans une seule proposition ne les démontre pas.

## 3. Ajouts vérifiables de cette itération

`TDD_GrammarChannelObstructions.lean` réutilise le type Bool × Bool de
`transitionSum`, avec true=1 et false=5, sans nouvelle classification de familles.

* `four_transition_types` : cardinal exactement quatre.
* `common_shift` : ajouter la même masse aux quatre cases conserve trois
  coordonnées différentielles et change le commun.
* `positive_common_unbounded` : même la positivité des quatre masses et
  l'annulation des trois différences ne bornent pas le commun.
* `authentic_common_mass` : raccord à l'identité des vrais poids de Mangoldt.
* `weighted_coboundary` : sommation par parties exacte pour toute longueur.
* `monotone_defect_countermodel` : ancre zéro et monotonie permettent un défaut.
* `cofinal_subunit_defect` : une borne strictement sous un sur un ensemble cofinal
  annule un compteur entier non décroissant. Aucune telle borne n'est fournie
  pour le compteur des zéros.

Ces contre-modèles sont algébriques, pas des suites alternatives de premiers.
Ils excluent certaines déductions à partir des seules règles retenues ; ils
n'excluent pas l'existence d'une relation supplémentaire des premiers authentiques.

`grammar_channel_diagnostics.py` vérifie quatre fenêtres supplémentaires de
5000 écarts à partir de 5, soit 20000 écarts. Ce corpus ne remplace pas E355.
Il calcule les quatre comptages, les masses log(p)(P-p), le terme de bord et
le terme intérieur de sommation par parties. Les nombres non pondérés satisfont
exactement le bilan d'états. Le bilan pondéré conserve un terme intérieur.
Le JSON donne chaque valeur ; les logarithmes sont flottants, pas certifiés.
Des cycles artificiels fermés réalisant les quatre transitions montrent aussi
que les mêmes règles d'ordre autorisent des masses communes arbitrairement grandes.

Exemple concret de la première fenêtre, de 5 à 48647 : les deux transitions
croisées comptent chacune 1490 événements. Pourtant leurs masses pondérées
valent environ 352195907,51 et 352242110,53. La différence pondérée n'est donc
pas nulle malgré le retour d'état. Il s'agit d'une mesure flottante ; le
lemme universel de sommation par parties explique exactement quel terme
intérieur doit être conservé, sans inférer de borne asymptotique du calcul.

## 4. Quatre essais de fermeture, obligations et critères d'arrêt

Une condition courte n'est pas nécessairement faible. Les cibles suffisantes
ci-dessous ne sont pas des prémisses acquises. Le travail consiste à démontrer
leur mécanisme arithmétique, pas à compiler encore leur implication finale.

### Essai A — Correcteur pondéré des quatre transitions (priorité 1)

Noter A(N)=primePart(N)-N²/2. Chercher un potentiel arithmétique canonique V,
calculé depuis les événements et leurs poids, tel que l'accroissement de A soit
celui de V plus une erreur dont la somme est contrôlée. La seule condition
finale visée est un budget cumulé O_epsilon(N^(3/2+epsilon)) pour ce correcteur
et son erreur. Elle se raccorde à `mirror_closes_of_prime_blocks`.

Première tentative : utiliser le potentiel d'état ±1. Le nouveau lemme de
sommation par parties donne exactement le terme intérieur manquant, et le
contre-modèle commun montre que ce potentiel seul ne suffit pas.
Raffinement : conserver position, poids et dépendance à l'histoire ; déduire
une équation de correcteur depuis les identités de Mangoldt, puis en borner
la variation. Interdire le choix tautologique V=A. Une borne du correcteur
reste une obligation, pas une conséquence de l'alphabet fini.

La borne finale sur A pour tout epsilon est déjà une caractérisation connue
de la fermeture dans cette chaîne. La découverte éventuelle serait une
construction indépendante du correcteur et sa majoration.

### Essai B — Compensation quadratique du canal commun (priorité 2)

Pour une partition arithmétique et ses masses centrées d_j, exploiter l'identité
(somme d_j)² = somme d_j² + 2 somme_{i<j} d_i d_j. Condition unique visée :
ce budget quadratique, bords et partitions partielles compris, est
O_epsilon(N^(3+2epsilon)). Il entraîne le budget d'A par racine carrée.

L'identité seule ne borne rien. Chercher une inégalité de compensation sur
les termes croisés à partir des poids authentiques, après séparation des
quatre transitions. Tester d'abord des suites positives avec même chemin
d'états : les nouvelles masses constantes éliminent toute preuve fondée
seulement sur les différences. Réutiliser `cumulativeResidual_sq` et
`windowResidual_sq_split` en respectant leur canal d'écarts ; démontrer
séparément le transfert vers les masses intégrées, sans les identifier.
La condition globale carrée n'est pas plus faible que la borne de A ;
l'intérêt est une éventuelle inégalité locale qui la produise par induction.

### Essai C — Résidu sectoriel et couplage analytique (priorité 3)

Condition unique visée : la somme des résidus des quatre séries sectorielles
est nulle à tout pôle potentiel dans Re(s)>1/2, hors pôle principal, après
traitement des puissances et des facteurs exceptionnels. Avec les raccords
méromorphes adéquats, cela interdit les pôles de -zêta'/zêta dans cette zone.

Avant toute fermeture : porter et compiler les définitions anciennes dans
un module isolé, démontrer la convergence de la queue des puissances pour
Re(s)>1/2 et préciser les domaines de continuation. Ne pas postuler que
L(chi3) ne s'annule pas au point étudié. Les zéros communs éventuels exigent
leurs multiplicités ; le produit zêta·L additionne les résidus de ses dérivées
logarithmiques, il ne les annule pas automatiquement.

Tentative déjà réfutée algébriquement : rendre les coordonnées différentielles
régulières suffit à rendre le commun régulier. Quatre résidus égaux non nuls
ont trois différences nulles. Même supprimer le paramètre cross de l'ancien
lemme ne supprime donc pas nécessairement le résidu commun. Il faut une
relation supplémentaire sensible à la masse totale. L'absence universelle
de pôles visée reformule la région sans zéros ; elle n'est pas indépendante
tant que cette relation n'est pas prouvée depuis les séries premières.

### Essai D — Certificats cofinaux et quantification entière (priorité 4)

Condition unique visée : pour toute hauteur T, trouver U≥T avec un certificat
indépendant N(U)-N0(U)<2. La parité force le défaut nul à U, puis la monotonie
l'annule à T. Le nouveau TDD démontre le mécanisme abstrait W(U)<1.

Essayer une borne supérieure de comptage par intégrale de contour et une
borne inférieure par changements de signe, déjà raccordées dans
`LineCountingDefect`. Il faut une construction effective à hauteur arbitraire
avec erreur absolue sous deux ; une erreur relative petite, ou o(N), ne
suffit pas. Un défaut constant égal à deux résiste à ces dernières bornes.
La grammaire n'apporte un progrès que si elle améliore rigoureusement cette
erreur absolue. Aucun relèvement d'argument ne sera identifié au compteur
de zêta sans preuve de cette identification.

Avec les identités de comptage, la propriété cofinale est équivalente à
l'annulation universelle du défaut. Sa formulation ne réduit pas à elle seule
la difficulté de RH ; elle propose un mode de certification différent.

## 5. Pourquoi l'ancien but ne se ferme pas

Dans `DemonstrationChain.authentic_engaged_cascade_forbids_insertion`, le code
extrait une première rupture OFF, puis prouve le gel du passage horizontal
suivant. Il reste à obtenir False. Les quatre états de transition, la parité,
la permanence du défaut et le télescopage n'affirment aucune interdiction de
ce gel. Les ajouter au contexte ne crée pas la contradiction manquante.

Une nouvelle preuve doit relier ce phénomène à une quantité arithmétique
indépendamment bornée. Ni un budget nommé « stabilité » ni un transport nommé
« holonomie » ne suffit si sa borne est précisément le raccord ouvert.
L'ancien build sous une prémisse établissait l'implication ; le retirer sans
preuve de cette prémisse reste exactement le travail mathématique à accomplir.

La meilleure borne indépendante du reste lissé demeure celle d'exposant un.
Cette itération apporte des identités et contre-tests universels, ainsi qu'un
plan de raccord ; elle n'apporte pas de nouvelle bande sans zéros.

## 6. Protocole pour l'implémentation suivante

1. Commencer par A : écrire l'accroissement exact des masses de transition et
   isoler tous les termes de variation des poids ; aucun postulat de fréquence.
2. Réfuter les correcteurs d'état seuls avec le TDD et les cycles artificiels.
3. Tester les correcteurs enrichis sur données de découverte et validation
   distinctes ; garder la formule candidate exacte avant tout ajustement.
4. Pour chaque piste survivante, prouver d'abord une estimation indépendante,
   même plus faible que le seuil critique, et annoncer son exposant réel.
5. Explorer B avec cette estimation ; conserver C et D comme essais séparés
   dont les raccords analytiques et les erreurs doivent être explicités.
6. Contrôler les axiomes et les signatures ; ne jamais utiliser la déclaration
   terminale élaborée après erreur comme lemme valide.

Les résultats effectifs de compilation sont consignés dans le fichier
`grammar_channel_validation.md` et les journaux associés.
