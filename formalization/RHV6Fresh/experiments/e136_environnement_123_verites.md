# E136 — environnement du raccord : les 123 vérités confirmées de l'audit et leur porteur dans le code au 2026-09-30

Tableau de correspondance ; aucune clôture. RH_FOUND=FALSE.

**Note de contrôle (2026-09-30).** Tableau rédigé par un agent auxiliaire, relu par sondage sur huit lignes (V48, V54, V63, V121, V149, V170, V174, V182) et sur l'existence de cinq porteurs dans le code. Après sa rédaction, `Terminal/PrimalEventRaccord.lean` a reçu ses sections 11 et 12 : V149 et V182 (injectivité du pointeur) sont désormais lues par `grammaticalRaccord_M_injective` ; le décompte de la dernière colonne devient 64 oui, 59 non. Les lignes du tableau ne sont pas modifiées.

Contrôle du décompte : les 123 numéros confirmés fournis (2, 7, 8, 12, 15–29, …, 188, 190) coïncident exactement avec les vérités de verdict « confirmée » (sans condition) de `AUDIT_SEMANTIQUE_RHV6Fresh.md` (révision B6, section 3) : aucune différence, la liste de l'audit est la liste utilisée.

Conventions. Intitulés : verbatim de l'audit (référence de section retirée) ; le signe « … » marque une coupure au premier « ; » ou à 200 caractères. Porteurs : noms de l'audit, au plus trois, les présents d'abord (ordre de l'audit conservé) ; « (champ) » désigne un champ de structure que l'audit range parmi les théorèmes. Colonne 4 : `présent` si au moins un porteur de la liste complète de l'audit est déclaré dans `RHV6Fresh/RHV6Fresh/` ou `rhv3_lean/RHV3Lean/`, `retiré` si aucun ne l'est (les vérités partiellement retirées sont listées dans les Incertitudes). Colonne 6 : `oui` si un porteur de l'audit est cité par nom dans `TowerRaccord.lean`, `RaccordDetector.lean` ou `PrimalEventRaccord.lean` (preuves comprises), ou si un champ ou théorème de ces trois fichiers énonce le contenu ; nom précis donné. Lecture de `PrimalEventRaccord.lean` : la version lue en dernier compte 734 lignes (sections 1 à 10, dont `spectral_organism_member`, `spectral_organism_reconstructs`, `reconstructedHistory_descriptor`).

| V | intitulé | porteur(s) compilé(s) selon l'audit | présence dans le code actuel | composante de l'environnement | lu par le raccord grammatical ? |
|---|---|---|---|---|---|
| V2 | Le port zeta23 est validé par Lean et par des mathématiciens. | `isNontrivialZero_iff` | présent | formule explicite | non |
| V7 | Chaque zéro considéré a partie réelle strictement entre 0 et 1, partie imaginaire strictement positive, et existence issue de la seule théorie analytique de zêta. | `isNontrivialZero_iff`, `analyticOrderAt_riemannZeta_ne_top`, `multiplicity_ne_top` | présent | formule explicite | oui (théorème : amplitude_le_of_radial_ge) |
| V8 | L'ensemble des vrais zéros est ordonné par partie imaginaire croissante puis partie réelle croissante … | `consecutive_successor_unique`, `passage_height_le`, `passage_trichotomy_ABC` | présent | ordre et passage | oui (théorème : passage_height_le) |
| V12 | Personne ne sait calculer un zéro hors de la droite critique … | `isNontrivialZero_iff`, `zeroMult_eq_toNat_multiplicity`, `zetaReflect_eq_mirrorSupport` | présent | miroir et quartet | oui (théorème : window_mem_mirror_iff) |
| V15 | Chaque vrai zéro possède une Tour propre unique et déterministe, entièrement déterminée par (β, T). | `firstTowerOf_properState`, `canonicalOrigin_eq`, `TrueTower.phase_eq_motion` | présent | Tour et cellule | non |
| V16 | La Tour porte une phase (déduite de β et T) et une vitesse de rotation fixée par T seul … | `towerMotion_phase_pos`, `towerMotion_phase_lt_pi_div_two`, `towerMotion_incidence_mono` | présent | Tour et cellule | non |
| V17 | Le pas de log-rayon entre deux croisements consécutifs ne dépend que de T … | `logIncidence_eq_origin_add_halfTurns`, `halfTurn_logStep`, `contactAt_consecutive_logWidth` | présent | Tour et cellule | non |
| V18 | À chaque rayon où la courbe traverse l'axe algébrique réel, le passage change de côté (positif-négatif-positif en alternance stricte, une traversée par demi-tour). | `crossing_argument`, `crossing_on_axis`, `crossing_side` | présent | Tour et cellule | non |
| V19 | Cette alternance est vérifiée exactement sur tous les zéros publiés. | `crossing_side_alternates`, `crossing_side`, `crossing_on_axis` | présent | Tour et cellule | non |
| V20 | La Tour a exactement deux contacts avec l'axe algébrique : l'incidence d'entrée et le dernier rayon … | `AnalyticContactPair.cell_nonempty`, `reaches_analyticPairAt_iff`, `lastRayContact_eq_contactPlusAt` | présent | Tour et cellule | oui (champ : exitCell_contains) |
| V21 | Les questions de multiplicité des contacts, du début du mouvement et du type infini d'états sont closes à jamais. | `canonicalOrigin_isLeast`, `one_lt_incidence_iff`, `TrueTower.readings_injective` | présent | Tour et cellule | non |
| V22 | L'origine canonique est le premier croisement de l'axe algébrique après l'abscisse un, point de départ unique obtenu sans premier, rang ni comptage, depuis les seuls (β, T). | `canonicalOrigin_lt_iff_zero_le_pivotCoordinate`, `canonicalOrigin_eq`, `canonicalOrigin_pos` | présent | Tour et cellule | non |
| V23 | Le mouvement commence à l'origine canonique et avance d'un demi-tour à chaque croisement … | `towerMotion_incidence_mono`, `towerMotion_incidence_lt_iff`, `logIncidence_eq_origin_add_halfTurns` | présent | Tour et cellule | non |
| V24 | La Tour propre n'est pas une collection de cellules … | `towerMotion_subsingleton`, `TrueTower.toTowerMotion_eq` | présent | Tour et cellule | non |
| V25 | Le zéro miroir hors ligne possède deux Tours distinctes (première Tour dans le sens croissant, seconde Tour de la paire dans le sens opposé), chacune mouvement unique à deux contacts. | `off_pair_towers_unique_like_control` | retiré | miroir et quartet | non |
| V26 | L'état propre est précisément (incidence d'entrée, dernier rayon) … | `AnalyticContactPair.cell_nonempty`, `reaches_of_mem_cell`, `crossing_on_axis` | présent | Tour et cellule | oui (champ : exitCell_contains) |
| V27 | Le zéro a un rang dans la source des zéros … | `occurrence_eq_canonicalAnchor`, `InvertedContactPair.reaches_occurrence_iff`, `occurrence_prime` | présent | ordre et passage | oui (champ : entry_eq ; théorème : GrammaticalRaccord.event_predecessor) |
| V28 | Règle du pivot, cas droite/première Tour : pour tout zéro de la droite et pour la première Tour d'une paire hors ligne, le parcours va dans le sens croissant et le pivot est le premier qui suit … | `firstTowerOf_properState`, `pivotPair_entryContact`, `pivotPair_lastRayContact` | présent | Tour et cellule | oui (champ : exit_eq) |
| V29 | Règle du pivot, seconde Tour : c'est la Tour du zéro réfléchi par l'équation fonctionnelle, parcours en sens opposé, pivot propre = minimum attendu du miroir (premier qui suit l'occurrence du miroir). | `invertedPivotPair_entryContact`, `invertedPivotPair_lastRayContact`, `secondTowerOf_properState` | présent | miroir et quartet | non |
| V32 | Le parcours part de l'origine canonique, avance d'un demi-tour par croisement, s'arrête au premier croisement dont le suivant atteint le pivot … | `invertedPivotPair_stageCount`, `pivotPair_entryContact`, `pivotPair_lastRayContact` | présent | Tour et cellule | oui (champ : exitCell_eq) |
| V33 | Orientation croissante : l'incidence d'entrée est le croisement d'arrêt, le dernier rayon est le suivant. | `pivotPair_entryContact`, `pivotPair_lastRayContact` | présent | Tour et cellule | oui (champ : exitCell_contains) |
| V34 | Seconde Tour : les contacts sont inversés (incidence d'entrée = croisement au-dessus du pivot … | `invertedPivotPair_entryContact`, `invertedPivotPair_lastRayContact`, `invertedPivotPair_upright` | présent | miroir et quartet | non |
| V35 | Le seul changement de partie réelle (β ↦ 1−β) ne renverse rien … | `reflectedPhase_eq_neg`, `reflected_step`, `mirror_step_positive` | présent | miroir et quartet | non |
| V36 | La détermination de la cellule n'admet rien d'autre : ni cellule choisie parmi plusieurs, ni formule arbitraire de coordonnée, ni lecture de l'autre Tour, ni argument tiré de la partie imaginaire … | `firstTower_contactPair_unique`, `pivotCoordinate_unique`, `pivotCoordinate_eq_of_same_cell` | présent | Tour et cellule | oui (théorème : towerRaccord_eq) |
| V37 | La référence est le pivot, fixé par la progression première avant toute Tour … | `pivot_le_lastRay`, `pivotPair_reaches`, `pivotPair_reaches_of_le` | présent | Tour et cellule | oui (champ : exitCell_contains) |
| V38 | La cible peut dépasser la référence (sauts de l'histoire première) … | `InvertedContactPair.reaches_iff_le_countedPrime`, `pivot_le_counted`, `occurrence_lt_expectedMinimumPrime` | présent | histoire et reconstruction | oui (théorème : occurrence_div_expectedMinimum_mem) |
| V39 | Il n'y a pas de circularité : la règle fixe la cellule depuis la référence, la cible s'y lit ensuite. | `secondTowerOf_properState`, `firstTowerOf_properState`, `pivotCoordinate_isLeast` | présent | Tour et cellule | oui (champ : exitCell_eq) |
| V40 | Sur les 300 premiers zéros publiés, la cellule contient le minimum attendu dans tous les cas. | `firstTower_cell_contains_expected`, `entry_lt_pivot`, `pivot_le_lastRay` | présent | Tour et cellule | oui (champ : exitCell_contains) |
| V43 | La position de l'état dans la suite des croisements (nombre de demi-tours depuis l'origine canonique) et le nombre d'étages sont des lectures de l'état, jamais des entrées ni des paramètres. | `invertedPivotPair_entryCoordinate`, `invertedPivotPair_stageCount`, `firstTower_readings` | présent | Tour et cellule | oui (champ : exitCell_eq) |
| V44 | Aucune formule de sélection de la coordonnée n'est cherchée … | `pivotCoordinate_unique`, `pivotCoordinate_isLeast` | présent | Tour et cellule | oui (théorème : towerRaccord_eq) |
| V45 | Propriété centrale, l'inversion : les deux contacts redonnent exactement T par leur rapport, puis β par la loi tangentielle … | `mirrorMember_contactMinusAt`, `mirrorMember_contactPlusAt`, `contactAt_tangent_minus` | présent | Tour et cellule | non |
| V46 | Deux zéros distincts ne partagent jamais les mêmes deux contacts … | `firstTower_contactPair_unique`, `AnalyticContactPair.same_state_same_zero`, `entry_separates_in_fiber` | présent | Tour et cellule | non |
| V47 | On applique le comptage de Von Mangoldt et Chebyshev à l'unique histoire première. | `countedPrime_eq_vonMangoldt`, `countedRank_eq_vonMangoldt`, `occurrence_eq_primeAtRank` | présent | histoire et reconstruction | oui (théorème : reconstructedEvent_eq_primalEvent) |
| V48 | La première partie de la démonstration reconstruit la grammaire première depuis les zéros : le canal Chebyshev/Von Mangoldt redonne exactement l'unique histoire (poids, primalité, comptage, rangs, … | `countedRank_eq_vonMangoldt`, `countedPrime_eq_vonMangoldt`, `liaison_analytic` | présent | histoire et reconstruction | oui (théorème : reconstructedEvent_eq_primalEvent) |
| V49 | Cette reconstruction rigidifie la relation zéros/premiers : chaque zéro porte sa place dans l'ordre des zéros … | `InvertedContactPair.reaches_occurrence_iff`, `reaches_occurrence_iff`, `occurrence_eq_primeAtRank` | présent | ordre et passage | oui (théorème : GrammaticalRaccord.event_predecessor) |
| V50 | Lorsque plusieurs zéros partagent la même partie imaginaire, la fibre de cette partie imaginaire est finie, ordonne ces zéros et fournit leur passage consécutif. | `consecutive_successor_unique`, `zeta_window_finite`, `entry_separates_in_fiber` | présent | ordre et passage | oui (théorème : passage_exit_radial_ge_half) |
| V51 | Cette rigidité prouve la liaison entre zéros et premiers et prouve la progression obligatoire. | `pivotCoordinate_unique`, `firstTower_contactPair_unique`, `countedPrime_eq_vonMangoldt` | présent | histoire et reconstruction | oui (théorème : spectral_organism_reconstructs) |
| V52 | Le comptage s'effectue depuis le début de l'histoire jusqu'au dernier rayon de l'état propre … | `InvertedContactPair.not_reaches_iff`, `InvertedContactPair.reaches_of_le`, `InvertedContactPair.not_reaches_of_lastRay_lt` | présent | histoire et reconstruction | non |
| V53 | L'événement de comptage n'entre jamais dans la construction de l'état propre … | `AnalyticContactPair.entryContact_eq_incidence`, `AnalyticContactPair.lastRayContact_eq_incidence`, `pivotPair_entryContact` | présent | Tour et cellule | non |
| V54 | Pour deux zéros consécutifs, leurs occurrences dans l'unique histoire sont consécutives … | `occurrence_successor_of_passage`, `expectedMinimumPrime_pos`, `reaches_expected_iff` | présent | ordre et passage | oui (champ : entry_eq ; théorème : GrammaticalRaccord.event_successor) |
| V55 | Le minimum attendu est une propriété de la progression universelle des premiers, établie par la rigidité … | `expectedMinimum_eq_succ_occurrence`, `expectedMinimumPrime_prime`, `expectedMinimumPrime_injective` | présent | événement premier | oui (théorème : GrammaticalRaccord.event_successor) |
| V56 | Sur un passage consécutif, la place avance de un et l'occurrence avance du premier courant au premier suivant. | `occurrence_strict_of_passage`, `occurrence_successor_of_passage`, `reaches_expected_of_reaches_occurrence` | présent | ordre et passage | oui (champ : rank_succ) |
| V57 | Compilé : la place avance de un et l'occurrence avance sur tout passage, que la hauteur avance ou non … | `eventIndex_succ_of_passage`, `passage_event_increment`, `rank_grammar_unconditional` | présent | ordre et passage | oui (champ : rank_succ) |
| V58 | L'énoncé « la place avance donc la hauteur avance », pris sur tout passage ou sur les seuls passages à extrémité hors ligne, est RH elle-même. | `passage_height_lt_of_riemannHypothesis` | présent | détecteur et caractérisations | oui (théorème : towerRaccordOrientation_of_riemannHypothesis) |
| V59 | La grammaire par hauteurs de la base (une hauteur, un événement) coïncide avec la grammaire par membres si et seulement si RH. | `sourceIndex_eq_heightEventIndex_of_riemannHypothesis`, `passage_heightEventIndex_dichotomy`, `clock_h_le_n` | présent | détecteur et caractérisations | oui (théorème : towerRaccordOrientation_iff_heightStrict) |
| V61 | Il y a des sauts mais un premier unique à pointer dans chaque intervalle, sans choix … | `tower_reads_any_prime` | présent | événement premier | oui (théorème : towerRaccord_eq) |
| V62 | Hors droite critique, la symétrie fonctionnelle produit un second vrai zéro distinct … | `zetaReflect_eq_mirrorSupport`, `zeta_reflect_zero`, `upperMirror_support_eq_reflect` | présent | miroir et quartet | oui (théorème : passage_exit_radial_ge_half) |
| V63 | D'un zéro hors ligne naissent quatre zéros de même multiplicité : ρ, son conjugué, son miroir fonctionnel (1 − conjugué), et le zéro réfléchi (1 − ρ, conjugué du miroir). | `analyticOrderAt_zeta_conj`, `analyticOrderAt_zeta_one_sub`, `zeta_reflect_zero` | présent | miroir et quartet | non |
| V64 | L'énumération de la source ne compte que les zéros de partie imaginaire positive … | `reflectedZero_not_member` | retiré | miroir et quartet | non |
| V65 | Le miroir a la même partie imaginaire que le zéro, partie réelle complément à un, même multiplicité … | `mirrorMember_ordinate`, `mirrorMember_radial`, `mirrorMember_mirrorMember_radial` | présent | miroir et quartet | oui (théorème : passage_exit_radial_ge_half) |
| V67 | Le miroir possède sa Tour propre par le même mécanisme que tout zéro (formules identiques appliquées à ses coordonnées) … | `mirrorMember_phase`, `mirrorMember_contactMinusAt`, `mirrorMember_contactPlusAt` | présent | miroir et quartet | non |
| V68 | Dans l'ordre d'énumération, le miroir vient strictement après le zéro original … | `exists_consecutive_predecessor` | retiré | miroir et quartet | oui (théorème : passage_exit_radial_ge_half) |
| V69 | Donc l'occurrence du miroir est exactement le minimum attendu du premier zéro. | `reaches_expected_of_reaches_occurrence` | présent | ordre et passage | oui (champ : entry_eq) |
| V71 | Les deux Tours du miroir arrêtent leur parcours dans le même anneau (celui du minimum attendu du miroir) et le lisent en sens opposés : la première a pour dernier rayon le croisement du haut, la … | `invertedPivotPair_upright`, `secondTower_ring_eq_mirror_firstTower`, `mirror_two_towers_same_ring` | présent | miroir et quartet | non |
| V72 | Le mouvement réfléchi n'a aucun événement d'arrêt depuis sa propre origine, ses rayons descendant sous un dès le premier pas … | `reflected_lastRay_lt_one`, `reflected_no_stop_event`, `invertedPairAt_coordinate_le_zero` | présent | miroir et quartet | non |
| V74 | Hors ligne, le miroir est un membre authentique et distinct : vrai zéro, différent, strictement postérieur, d'index avancé, d'occurrence au moins le minimum attendu … | `zeta_reflect_zero` | présent | miroir et quartet | oui (champ : rank_succ) |
| V75 | Sa première Tour (sens croissant) lit l'histoire jusqu'à son occurrence : théorème, liaison portée par cette Tour. | `firstTower_reaches_occurrence`, `mirrorMember_firstTower_reaches_occurrence` | présent | miroir et quartet | non |
| V76 | La seconde Tour du miroir pivote sur le même pivot que sa première Tour (son propre minimum attendu) depuis l'orientation opposée … | `secondTowerOf_properState`, `secondTower_ring_eq_mirror_firstTower`, `secondTower_coordinate_eq_unique_mirrorContactPair` | présent | miroir et quartet | non |
| V77 | Sur la droite, le zéro et son miroir sont confondus … | `radialOffset_eq_zero_iff_fixed` | retiré | miroir et quartet | non |
| V78 | Aucune question n'est posée à la géométrie du miroir prise seule : les contacts d'une Tour ne sont pas libres, calculés depuis le pivot, qui est l'événement premier que le zéro doit pointer. | `pivotPair_entryContact`, `pivotPair_lastRayContact`, `firstTower_contactPair_unique` | présent | Tour et cellule | oui (champ : exitCell_eq) |
| V79 | Deux informations distinctes au miroir : son ancre canonique (prochaine occurrence prévue, propre) et l'obligation de progression minimale (minimum attendu du précédent, héritée) … | `occurrence_eq_canonicalAnchor` | présent | événement premier | oui (champ : entry_eq) |
| V80 | La seconde Tour est la Tour du zéro 1 − ρ = (1 − β, −T), conjugué du miroir supérieur … | `invertedPivotPair_entryCoordinate`, `mirrorMember_phase`, `mirrorMember_contactMinusAt` | présent | miroir et quartet | non |
| V81 | Le miroir supérieur tourne dans le même sens (β ↦ 1−β seul ne renverse rien). | `mirror_step_positive` | présent | miroir et quartet | non |
| V82 | La seconde Tour pivote sur son propre minimum attendu … | `invertedPivotPair_cell_contains`, `invertedPivotPair_lastRay_lt_pivot`, `invertedPivotPair_not_reaches` | présent | miroir et quartet | non |
| V83 | Rien ne vient de la progression de T, nulle entre les deux zéros de la paire. | `off_consecutive_translation_signature`, `off_event_increment_without_height`, `mirror_sameHeightEvent` | présent | ordre et passage | oui (théorème : off_towerRaccord_reverses) |
| V84 | Le constat de vérification (dernier rayon sous le minimum attendu du zéro original) est un constat lu … | `InvertedContactPair.not_reaches_iff`, `InvertedContactPair.not_reaches_of_lastRay_lt`, `mirror_counted_lt_expected_iff` | présent | miroir et quartet | non |
| V85 | Le constat de lecture (seconde Tour lit l'occurrence) tient exactement lorsque l'occurrence est dans un anneau strictement inférieur à celui du minimum attendu du miroir : constat lu, non un théorème … | `secondTower_reads_occurrence_iff_coordinate_lt`, `mirror_two_towers_same_ring`, `secondTower_reads_iff_progression_pos` | présent | miroir et quartet | non |
| V86 | Le comptage seul décide et constate au dernier rayon le dernier premier atteint. | `countedPrime_eq_vonMangoldt`, `reaches_iff_le_countedPrime`, `countedPrime_le_lastRay` | présent | histoire et reconstruction | non |
| V88 | Première Tour, référence effective : avec ses contacts propres, la Tour du zéro original atteint le minimum attendu … | `firstTower_reaches_expected`, `firstTower_reaches_occurrence`, `pivotPair_reaches` | présent | Tour et cellule | oui (champ : exitCell_contains) |
| V91 | La lecture de la seconde Tour n'est pas un théorème de la géométrie de la seconde Tour, qui la rend équivalente à une position de l'occurrence dans ses anneaux … | `secondTower_reads_occurrence_iff_coordinate_lt`, `mirror_two_towers_same_ring`, `secondTower_reads_iff_progression_pos` | présent | miroir et quartet | non |
| V96 | Compilé : le mouvement réfléchi (zéro de hauteur négative) n'atteint aucun premier depuis son origine, pour tout zéro, sur la droite comme hors ligne … | `reflected_lastRay_lt_one`, `reflected_no_stop_event`, `properTowerOfMirror_and_reflectedMotion_coexist` | présent | miroir et quartet | non |
| V97 | Compilé : le membre miroir a sa Tour propre par la production uniforme et elle lit son occurrence par théorème … | `mirror_ownTower_reads` | retiré | miroir et quartet | non |
| V99 | Compilé : avant l'inversion la Tour droite du miroir lit et la vérification est fausse (aucune collision) … | `pivotPair_mirror_reaches_of_ge` | présent | miroir et quartet | non |
| V100 | Compilé : l'anneau du miroir n'est pas une géométrie posée à côté de zêta … | `zeroTerm_im_eq_sin_towerPosition`, `zeroTerm_real_iff_sin`, `towerPosition_contactMinusAt` | présent | formule explicite | oui (théorème : spectral_organism_member) |
| V101 | L'inversion est la conjugaison de ce terme (terme du conjugué = conjugué du terme, partie imaginaire opposée, somme réelle) : le nombre imaginaire, source de l'inversion. | `conjugate_term_eq_conj`, `conjugate_term_im`, `pair_term_real` | présent | formule explicite | oui (théorème : spectral_organism_member) |
| V102 | La position radiale entre dans l'amplitude du terme : hors ligne l'amplitude du miroir domine celle du zéro original … | `zeroTerm_norm`, `mirror_zeroTerm_norm`, `mirror_amplitude_ratio` | présent | énergie et transport | oui (théorème : spectral_organism_member) |
| V103 | La liaison des deux grammaires existe en forme analytique compilée : Tchebychev reconstruit depuis les zéros, et le terme de la Tour est la dérivée du terme du zéro dans cette reconstruction. | `liaison_analytic`, `zeroTerm_is_derivative_of_explicit_term`, `explicit_term_derivative` | présent | histoire et reconstruction | oui (théorème : spectral_organism_reconstructs) |
| V104 | La forme automatique du constat (croisement du bas sous un pivot posé égal au minimum attendu du zéro original) est retirée avec le pivot commun : elle ne testait rien. | `invertedPivotPair_lastRay_lt_pivot`, `invertedPivotPair_not_reaches`, `secondTower_not_reaches_own_expected` | présent | miroir et quartet | non |
| V111 | Collision typée à l'entrée (instruction 2026-09-24, implémentée et compilée) : la seconde Tour atteint son pivot et lit son occurrence à son entrée, par théorème, et hors ligne y atteint le minimum … | `secondTower_entry_reaches_own_expected`, `secondTower_entry_reaches_mirror_occurrence` | présent | miroir et quartet | non |
| V112 | À l'entrée, le premier compté est au moins le pivot, de sorte que la régression comptée est réfutée à l'entrée. | `secondTower_entry_reaches_own_expected`, `pivot_le_counted`, `invertedPivotPair_entryContact` | présent | miroir et quartet | non |
| V114 | La lecture à l'entrée et la vérification au dernier rayon tiennent ensemble sur la Tour produite et ne se contredisent pas … | `secondTower_entry_reaches_mirror_occurrence` | présent | miroir et quartet | non |
| V121 | La fonction de Tchebychev, sa reconstruction exacte depuis les zéros et la formule explicite lissée qui l'exprime comme somme sur tous les zéros sont pleinement compilées … | `liaison_analytic` | présent | histoire et reconstruction | oui (théorème : spectral_organism_reconstructs) |
| V127 | Compilé : le côté premier de la formule explicite compte les membres et non les événements, un terme par zéro … | `mirror_heightEventIndex_eq`, `mirror_sameHeightEvent`, `mirror_no_new_height_event` | présent | formule explicite | oui (théorème : zeroContribution_eq_mul_zeroTerm) |
| V128 | Compilé : la caractéristique de la criticité est l'accord des deux grammaires (index par membres = index par hauteurs) … | `grammarsAgree_at_iff_onLine_below`, `grammarsAgree_at_iff_pastOnLine` | retiré | détecteur et caractérisations | oui (théorème : towerRaccordOrientation_iff_heightStrict) |
| V131 | La grammaire par hauteurs est déjà la représentation non bifurquée et tolère un zéro hors ligne (même premier au membre et à son miroir) : la non-bifurcation ne force pas le miroir à être le membre. | `mirror_heightEventIndex_eq`, `mirror_sameHeightEvent`, `mirror_sameHeightIndex` | présent | détecteur et caractérisations | non |
| V132 | Produits et théorèmes (liste) : Tour propre des deux zéros de la paire par la règle du pivot … | `firstTower_reaches_expected` | présent | Tour et cellule | non |
| V133 | Point clé (auteur 2026-09-25, jamais rouvert) : les points clés de zeta23 sont les mêmes … | `passage_event_increment`, `eventIndex_succ_of_passage`, `upperMirror_multiplicity` | présent | miroir et quartet | oui (champ : rank_succ) |
| V135 | Établi par théorème : le miroir hors ligne est un membre authentique et distinct … | `invertedPivotPair_lastRay_lt_pivot`, `invertedPivotPair_not_reaches`, `invertedPivotPair_not_reaches_of_le` | présent | miroir et quartet | non |
| V137 | Ce qui demeure de l'énoncé du 2026-09-24 : « atteindre » = compté jusqu'au dernier rayon, jamais rencontré pendant le trajet … | `reaches_iff_le_countedPrime`, `not_reaches_iff`, `countedPrime_eq_vonMangoldt` | présent | histoire et reconstruction | non |
| V138 | La forme « le dernier rayon inversé est sous le minimum attendu sur la totalité des passages » (299/299) est retirée : automatique, ne testait rien … | `secondTower_not_reaches_own_expected`, `secondTower_counted_lt_own_expected`, `invertedPivotPair_lastRay_lt_pivot` | présent | miroir et quartet | non |
| V139 | Expérience E086 (300 hauteurs publiées, β = 0,4/0,6/0,8 ordonnées par l'auteur, jamais des zéros, jamais rejouée) : les deux mouvements descendants n'ont aucun événement d'arrêt depuis leur origine … | `reflected_no_stop_event` | présent | miroir et quartet | non |
| V142 | Rigidification confirmée (auteur 2026-09-27) : trois blocs sont désormais théorèmes compilés, noyau qu'aucune objection ne peut rouvrir sans invalider une preuve Lean. | `pivotCoordinate_unique`, `pivotCoordinate_isLeast`, `firstTower_contactPair_unique` | présent | Tour et cellule | oui (théorème : towerRaccord_eq) |
| V143 | Bloc 1 : pour tout zéro, quel que soit β, la cellule contenant son minimum attendu est unique, jamais une sélection libre … | `firstTower_readings`, `firstTower_cell_contains_expected`, `firstTower_contactPair_unique` | présent | Tour et cellule | oui (théorème : towerRaccordOfShared (prime_raccord_has_unique_tower_cell)) |
| V144 | Bloc 2 : sous consécutivité stricte, l'occurrence du miroir égale exactement le minimum attendu du zéro original et les deux minima attendus s'ordonnent strictement. | `progression_occurrence` | présent | ordre et passage | oui (champ : entry_eq) |
| V145 | Bloc 3 : le rang et le premier constatés à tout contact d'une Tour sont, par théorème, exactement la fonction de comptage de Tchebychev/Von Mangoldt évaluée à ce contact, à toute coordonnée, dans les … | `InvertedContactPair.countedRank_eq_vonMangoldt`, `InvertedContactPair.reaches_primeAtRank_iff`, `InvertedContactPair.reaches_occurrence_iff` | présent | histoire et reconstruction | non |
| V147 | La rigidité ne dit rien sur C_lecture … | `secondTower_reads_iff_progression_pos` | présent | miroir et quartet | non |
| V149 | Fait 1 : injectivité du pointeur minimum attendu : deux zéros distincts de la branche supérieure pointent sur deux premiers de référence distincts … | `expectedMinimumPrime_injective` | présent | événement premier | non |
| V150 | Fait 2 : sur tout passage consécutif, l'index avance d'exactement un et le minimum attendu avance strictement, sans hypothèse sur β … | `occurrence_strict_of_passage`, `occurrence_successor_of_passage`, `expectedMinimumPrime_eq_laterOccurrence` | présent | ordre et passage | oui (champ : rank_succ) |
| V151 | Fait 3 : « une cellule peut contenir plusieurs premiers » est un constat de la première expérience du dépôt (2026-09-23), jamais théorème requis ni question ouverte. | `pivotCoordinate_eq_of_same_cell` | présent | Tour et cellule | non |
| V153 | Fait 5 : la seconde Tour, lue au sens de sa propre orientation inversée, n'atteint jamais son propre pivot (0/300, β synthétique) … | `invertedPivotPair_not_reaches`, `secondTower_not_reaches_own_expected`, `secondTower_counted_lt_own_expected` | présent | miroir et quartet | non |
| V155 | Cascade 2026-09-28 : le paragraphe « poussée verticale/horizontale » confirme sans les affaiblir tous les objets établis (trois objets, Tour et deux contacts, règle du pivot, M^Z = M, progression, … | `passage_double_constraint`, `double_constraint_required_displacement`, `succession_invariants` | présent | énergie et transport | oui (théorème : grammaticalRaccord_environment) |
| V157 | Cette chaîne est garantie par les théorèmes du maître : identité Tour ↔ terme du zéro dans la formule explicite compilée | `zeroTerm_is_derivative_of_explicit_term`, `explicit_term_of_member`, `zeroTerm_norm` | présent | formule explicite | oui (théorème : spectral_organism_member) |
| V158 | Les deux coordonnées jouent des rôles différents : la hauteur gouverne le rythme et l'échelle de la progression … | `phase_increment_eq_of_sameHeight`, `sameHeight_grid_rigid_translation`, `sameHeight_pitch_invariant` | présent | énergie et transport | oui (champ : transport) |
| V159 | En projetant la Tour sur la grammaire première (rangs, occurrences, écarts, transitions, ordre) une partie de l'information disparaît … | `mirror_span_eq`, `span_eq_on_sameHeight_fiber` | présent | événement premier | oui (théorème : off_grammaticalRaccord_complete_and_reversed) |
| V161 | Sur la ligne critique, l'image d'un zéro par la symétrie retombe sur lui-même : un seul point à cette hauteur, une seule Tour … | `mirror_contact_eq_iff_onLine`, `mirror_radial_shift_eq_zero_iff`, `onLine_of_mirror_phase_shift_eq_zero` | présent | miroir et quartet | non |
| V162 | Hors ligne, la symétrie produit réellement un second zéro à la même hauteur (jamais un point recopié) … | `onLine_of_mirror_contact_eq` | présent | miroir et quartet | oui (théorème : passage_exit_radial_ge_half) |
| V163 | Théorème compilé : hors ligne, aucun contact du miroir ne coïncide avec un contact du zéro original … | `contactMinus_eq_iff_radial_eq`, `mirror_contact_eq_iff_onLine` | présent | miroir et quartet | non |
| V165 | Deux modes de réalisation : poussée verticale (succession = augmentation de hauteur) et poussée horizontale (à hauteur inchangée, deux positions radiales distinctes) … | `nullPassage_horizontal`, `horizontal_nullPassage`, `heightProgression_of_horizontalExclusion` | présent | énergie et transport | oui (théorème : off_towerRaccord_reverses) |
| V166 | La ligne critique porte une continuité dynamique : le zéro suivant arrive dans une progression déjà engagée … | `amplitude_lt_of_height_lt` | présent | énergie et transport | oui (théorème : towerRaccord_oriented_of_vertical) |
| V167 | Un zéro hors ligne appartient à une autre configuration : dissymétrie radiale (contacts, amplitudes différents — chaque terme apparié à sa norme de support, jamais forme croisée — énergie dépendant … | `mirror_amplitude_ratio`, `amplitude_ratio_sameHeight`, `energyRatio_unbounded_of_deltaBeta_pos` | présent | énergie et transport | oui (théorème : towerRaccord_reverses_of_sameHeight) |
| V170 | Fait établi et compilé : deux égalités d'amplitude en deux raccords distincts, à deux premiers ordonnés, forcent l'égalité des deux positions radiales … | `passage_raccords` | présent | énergie et transport | non |
| V172 | Le terme énergétique de chaque zéro est déjà un objet isolé propre à ce zéro, jamais mélangé aux autres … | `expectedMinimumPrime_injective`, `zeroTerm_norm`, `explicit_term_of_member` | présent | formule explicite | oui (théorème : spectral_organism_member) |
| V173 | Le compilateur ramène la condition à exactement deux égalités d'amplitude aux deux raccords, réductibles à l'exposant réel de l'amplitude du terme explicite … | `zeroTerm_norm`, `horizontal_energy_action`, `energyRatio_eq` | présent | énergie et transport | oui (champ : transport ; théorème : two_raccord_transport) |
| V174 | L'énoncé de M^Z = M / rigidité mod 6 : (i) tout premier > 3 est en état A (6k−1, résidu 5) ou B (6k+1, résidu 1) … | `prime_goodMod6`, `gapClass6_eq_zero_iff`, `gapClass6_eq_two_iff` | présent | événement premier | oui (théorème : primalEvent_certificate) |
| V177 | Sous le modèle d'E094/E095 (premier suivant dans le rang de la séquence fusionnée), la couche mod 6 est préservée par construction, comme progression et injectivité de `pmin` … | `expectedMinimumPrime_gapClass6_alternates` | présent | événement premier | oui (théorème : primalEvent_certificate) |
| V180 | Vérité 1 : un zéro et son miroir tirent horizontalement en sens opposés … | `mirror_net_horizontal_force_zero`, `mirror_horizontal_tension_eq_zero_iff`, `mirror_verticalEnergy_eq_zero_iff` | présent | énergie et transport | non |
| V181 | Un passage ON est de la verticalité pure : hauteur strictement croissante, énergie horizontale nulle pour tout premier, énergie verticale positive, poussée strictement décroissante. | `energyRatio_const_of_deltaBeta_zero`, `energyRatio_lt_one_of_vertical`, `amplitude_lt_of_height_lt` | présent | énergie et transport | oui (théorème : towerRaccord_oriented_of_vertical) |
| V182 | Vérité 2 : la distance entre deux zéros consécutifs passe par le pointage sur le premier … | `expectedMinimumPrime_injective` | présent | événement premier | non |
| V183 | Correction : « β détruit l'entrelacement » est faux … | `mirror_relative_position`, `mirror_contact_lt_iff`, `contact_lt_mirror_iff` | présent | miroir et quartet | non |
| V184 | β détruit la SUPERPOSITION : le rayon du miroir ne se pose plus sur celui de z, il glisse à l'intérieur de la cellule. | `mirror_contact_ratio_const`, `onLine_of_mirror_contact_eq`, `sameHeight_grid_rigid_translation` | présent | miroir et quartet | non |
| V185 | La bonne loi d'exclusion est la capture (rayon miroir posé sur le rayon) … | `onLine_of_mirror_phase_shift_eq_zero`, `mirror_degeneracy_tfae`, `insertionDepth_eq` | présent | détecteur et caractérisations | non |
| V188 | Échelle `premise_ladder_tfae` : pas de passage nul ⟺ exclusion horizontale ⟺ superposition ⟺ absence d'entrelacement strict ⟺ D ≡ 0 ⟺ RH. | `insertionDepth_eq_zero_iff`, `rayStrictlyInterlaced_iff`, `raySuperposed_iff` | présent | détecteur et caractérisations | non |
| V190 | Bloc d'état : `VERTICAL_FORCE=COMPILED`, `RAY_CAPTURE=COMPILED`, `RH_FOUND=FALSE`. | `mirror_net_horizontal_force_zero`, `superposed_xor_strictlyInterlaced` | présent | détecteur et caractérisations | non |

## (a) Décompte par composante (colonne 5)

| composante | nombre |
|---|---|
| Tour et cellule | 29 |
| ordre et passage | 11 |
| événement premier | 8 |
| histoire et reconstruction | 10 |
| miroir et quartet | 41 |
| énergie et transport | 10 |
| détecteur et caractérisations | 7 |
| formule explicite | 7 |
| **total** | **123** |

## (b) Décompte de la colonne 6

- oui : 62
- non : 61
- total : 123

## (c) Vérités dont tous les porteurs sont retirés du code

6 vérités : V25, V64, V68, V77, V97, V128.

- V25 : porteur(s) de l'audit tous absents du code (aucune déclaration ni occurrence du nom dans `RHV6Fresh/RHV6Fresh/` et `rhv3_lean/RHV3Lean/`).
- V64 : porteur(s) de l'audit tous absents du code (aucune déclaration ni occurrence du nom dans `RHV6Fresh/RHV6Fresh/` et `rhv3_lean/RHV3Lean/`).
- V68 : porteur(s) de l'audit tous absents du code (aucune déclaration ni occurrence du nom dans `RHV6Fresh/RHV6Fresh/` et `rhv3_lean/RHV3Lean/`).
- V77 : porteur(s) de l'audit tous absents du code (aucune déclaration ni occurrence du nom dans `RHV6Fresh/RHV6Fresh/` et `rhv3_lean/RHV3Lean/`).
- V97 : porteur(s) de l'audit tous absents du code (aucune déclaration ni occurrence du nom dans `RHV6Fresh/RHV6Fresh/` et `rhv3_lean/RHV3Lean/`).
- V128 : porteur(s) de l'audit tous absents du code (aucune déclaration ni occurrence du nom dans `RHV6Fresh/RHV6Fresh/` et `rhv3_lean/RHV3Lean/`).

Autres : 117 vérités `présent` (au moins un porteur déclaré).

## (d) Incertitudes

Méthode de présence. La commande `grep` demandée cherche `theorem|def|lemma <nom>` ; pour les noms qualifiés de l'audit (`AnalyticContactPair.cell_nonempty`, etc.) j'ai utilisé un index équivalent avec suivi des `namespace`, qui accepte aussi `structure`, `abbrev`, `inductive`, `instance`. Vérification directe (grep littéral) faite sur les six vérités entièrement retirées et sur un échantillon de noms retirés : zéro occurrence, même comme mot isolé. Non vérifié par compilation : rien n'a été lancé.

Noms de l'audit qui ne sont pas des déclarations `theorem/def/lemma` : 34 occurrences de champs de structure (`TowerMotion.phase_eq`, `TowerMotion.logIncidence_eq`, `TowerMotion.incidence_eq`, `AnalyticContactPair.{ordered, rotationLaw, tangentLaw, entryContact_pos, lastRayContact_pos}`, `InvertedContactPair.{ordered, rotationLaw, tangentLaw, entryContact_pos, lastRayContact_pos}`, `ZeroConfig.{one_le_mult, strip, reflect_mem, mult_reflect, finite_window}`, `ReflectedMotion.{phase_eq, logIncidence_eq, incidence_eq}`) : comptés `présent` (le champ existe), bien que la commande demandée ne les trouve pas ; aucune vérité n'en dépend seule (chacune a d'autres porteurs présents). Le nom `inversion` (liste de V45) n'existe ni comme déclaration ni comme mot dans le code : non compté ; V45 reste `présent` par d'autres porteurs.

Vérités partiellement retirées (colonne 4 `présent`, mais au moins un porteur de la liste complète de l'audit est retiré) : 45. Détail (noms retirés, jusqu'à quatre par ligne) :
- V8 : `height_pos_of_precedes`, `exists_consecutive_predecessor`
- V15 : `control_two_onLine_towers_unique`, `off_pair_towers_unique_like_control`
- V18 : `geometry_of_tower`
- V22 : `geometry_of_tower`
- V23 : `geometry_of_tower`
- V26 : `cell_contains_expected`, `expected_mem_cell`
- V27 : `countedPrime_eq_occurrence_iff`, `countedPrime_eq_occurrence_iff_rank_succ`
- V32 : `stop_event`, `readings`
- V33 : `stop_event`
- V34 : `secondTower_inversion_is_unconditional`, `reflection_reverses_existing_ring`, `reflected_presents_via_functional_reflect`
- V37 : `expected_le_counted`
- V38 : `expected_le_counted`
- V39 : `expected_le_counted`
- V40 : `cell_contains_expected`
- V43 : `readings`
- V52 : `countedRank_eq_zero_iff`, `one_le_countedRank_of_two_le`, `countedPrime_eq_occurrence_iff_of_lt_two`, `countedRank_eq_succ_iff`
- V54 : `countedPrime_eq_expected_iff`, `countedPrime_eq_expected_iff_rank_succ`, `regime_captive_of_prime`
- V62 : `quartet_chain`, `radialOffset_eq_zero_iff_reflect_fixed`, `zetaReflect_eq_self_iff`
- V63 : `quartet_chain`
- V65 : `mirror_ordinate`, `mirror_beta`, `explicitIndex_mirror_im`
- V67 : `mirror_phase`
- V71 : `trajectory_reversal`
- V72 : `reflected_reads_no_prime`, `reflected_mirror_reads_nothing`, `reflection_creates_no_prime_event`
- V75 : `mirror_ownTower_reads`, `reaches_occurrence`, `upright_presents_forward`
- V80 : `mirror_phase`, `secondTower_inversion_is_unconditional`, `trajectory_reversal`, `reflection_reverses_existing_ring` (+1)
- V82 : `secondTower_inversion_is_unconditional`, `reflected_presents_reversed`
- V83 : `mirror_ordinate`
- V84 : `countedPrime_ne_expected_iff_cell`, `reads_expected_imp_ne_previous_expected`
- V85 : `countedPrime_eq_occurrence_iff_cell`, `reads_expected_imp_not_occurrence`, `reads_expected_imp_ne_previous_expected`, `remaining_open_question_is_readout_only`
- V88 : `mirror_ownTower_reads`, `reaches_expected`, `reaches_occurrence`, `upright_presents_forward`
- V91 : `remaining_open_question_is_readout_only`
- V96 : `reflected_reads_no_prime`, `reflected_mirror_reads_nothing`, `reflection_creates_no_prime_event`, `reflectedZero_not_member`
- V112 : `expected_le_counted`, `expected_le_counted_lt_expected_false`
- V127 : `explicitIndex_term`, `explicitIndex_injective`, `explicitIndex_mirror_im`
- V131 : `mirror_heightEventTransition_eq`
- V133 : `quartet_chain`
- V135 : `remaining_open_question_is_readout_only`, `reflected_presents_reversed`
- V137 : `reflected_presents_via_functional_reflect`
- V143 : `control_two_onLine_towers_unique`, `off_pair_towers_unique_like_control`, `regime_captive_of_prime`, `stop_event` (+3)
- V145 : `countedPrime_eq_occurrence_iff`, `countedPrime_eq_expected_iff`, `countedPrime_eq_occurrence_iff_rank_succ`, `countedPrime_eq_expected_iff_rank_succ` (+3)
- V149 : `forcing_shared_expectedMinimum_is_collage`
- V159 : `memberTransition_eq_canonical`
- V161 : `radialOffset_eq_zero_iff_fixed`, `radialOffset_eq_zero_iff_reflect_fixed`, `zetaReflect_eq_self_iff`
- V163 : `grids_never_coincide`
- V182 : `forcing_shared_expectedMinimum_is_collage`

Étiquettes de la colonne 5 (une seule par ligne, jugement de rattachement) :
- V2, V7 : zéros comme objets du domaine (`isNontrivialZero_iff`, bornes de β et de T) ; rangés `formule explicite` faute d'étiquette « domaine des zéros » ; `ordre et passage` était possible.
- V12 : réflexion, multiplicité, fenêtres finies dans le port ; rangé `miroir et quartet` ; `formule explicite` (fenêtres) était possible.
- V38, V137, V145, V52, V86 : comptage au dernier rayon ; rangés `histoire et reconstruction` (le libellé cite « comptage »), alors que ce sont des lectures de Tour ; `Tour et cellule` était possible.
- V49, V54, V56, V57, V69, V144, V150 : occurrence, rang, consécutivité ; rangés `ordre et passage` ; `événement premier` était possible pour V69 et V150 (premier attendu, occurrence).
- V61, V79, V149, V182 : pointeur vers le minimum attendu ; rangés `événement premier`.
- V83 : « rien ne vient de la progression de T entre les deux zéros de la paire » (passage horizontal) ; rangé `ordre et passage` ; `détecteur et caractérisations` était possible.
- V100, V101, V172 : terme d'un zéro ; rangés `formule explicite` ; V101 (conjugaison, inversion) pouvait aller à `miroir et quartet`.
- V131 : grammaire par hauteurs qui tolère un hors-ligne ; rangé `détecteur et caractérisations` ; `miroir et quartet` était possible.
- V132, V155 : énoncés-catalogues (listes de produits) ; V132 rangé `Tour et cellule`, V155 rangé `énergie et transport` par son objet (poussée verticale/horizontale) ; aucun n'a une composante unique.
- V158, V180, V190 : rangés `énergie et transport` (V190 : `détecteur et caractérisations`) par leur objet ; rattachement approximatif.
- V25, V64, V68, V77, V97 : retirés ; étiquette donnée d'après l'intitulé de l'audit seul.

Colonne 6 (`oui` à contenu voisin plutôt qu'identique, donc discutables) :
- V32, V39, V43, V78 : lus par le champ `exitCell_eq` (`exitCell = pivotCoordinate e M`), qui fixe la cellule à partir du pivot ; le libellé de V32 (nombre d'étages = 1) et de V43 (lectures de l'état) n'est pas énoncé tel quel.
- V36, V44, V142 : lus par `towerRaccord_eq` (aucun champ choisi) ; l'unicité de `pivotCoordinate` elle-même n'est pas citée dans les trois fichiers.
- V38 : seul le porteur `occurrence_lt_expectedMinimumPrime` est cité (via `occurrence_div_expectedMinimum_mem`) ; le contenu « la cible ne descend jamais sous la référence » n'est pas énoncé.
- V7 : `amplitude_le_of_radial_ge` utilise `thm_zeroRadialPosition_lt_one`, `thm_zeroRadialPosition_positive` et `0 < rZeroHeight` ; aucun des porteurs de V7 n'est cité.
- V12 : `window_mem_mirror_iff` utilise miroir et fenêtres ; réflexion et fenêtres seulement, multiplicité non énoncée.
- V50, V62, V65, V68, V74, V162 : lus par `passage_exit_radial_ge_half` / `passage_entry_radial_le_half` (miroir de même hauteur, β ↦ 1 − β, ordre lexicographique hauteur puis position radiale) ; aucun porteur de l'audit n'y est cité.
- V59, V128 : lus par `towerRaccordOrientation_iff_heightStrict` (« deux horloges » dans son en-tête) ; forme dérivée de l'accord des deux grammaires, pas le même énoncé. C'est le cas le plus discutable.
- V127 : `zeroContribution_eq_mul_zeroTerm` et `symmetricZeroSum_increment` (un terme par membre) ; la partie « paire hors ligne = deux termes à même événement de hauteur » n'est pas énoncée.
- V155 : lu par `grammaticalRaccord_environment` comme composite ; V132 (catalogue dont la plupart des items sont des Tours inversées) mis `non`.
- V159 : lu par `off_grammaticalRaccord_complete_and_reversed` (le certificat complet n'exclut pas le hors-ligne) ; les autres membres de l'énoncé (deux Tours indiscernables) ne sont pas lus.
- V158 : lu par le champ `transport` (dépendance en β dans `M^{β_l − β_e}`) ; rôles de la hauteur et de la position radiale non énoncés comme tels.
- V166, V167, V181 : lus via `towerRaccord_oriented_of_vertical` (cite `amplitude_lt_of_height_lt`) et `towerRaccord_reverses_of_sameHeight` (cite `sameHeight_amplitude_inverts_at_raccords`) ; les porteurs propres de V167 (`mirror_amplitude_ratio`, etc.) ne sont pas cités.

Colonne 6 (`non` où un rapprochement était possible) :
- V15 : `zeroPoint_norm_sq` (porteur de V15) est utilisé dans `amplitude_le_of_radial_ge` (norme² = β² + T²), mais le contenu de V15 (Tour unique déterminée par β et T) n'y est pas énoncé : `non`.
- V149, V182 : l'injectivité du pointeur `expectedMinimumPrime_injective` n'est citée par aucun des trois fichiers : `non` ; `GrammaticalRaccord.event_successor` lit le pointeur, pas son injectivité.
- V170 : `fibre_transport_product_off` / `two_raccord_transport` traitent trois ou deux raccords successifs, non « deux égalités d'amplitude forcent l'égalité des positions radiales » : `non`.
- V180 : `memberStep_eq_one_iff` et `fibre_charge_eq_one_iff` sont des neutralités « ssi en ligne » voisines de « tension propre nulle seulement sur la ligne », mais ce n'est pas le même objet (tension 2δ²) : `non`.
- V63, V133 : le quartet complet n'est cité par aucun des trois fichiers ; V133 est lu seulement pour « l'événement avance de un » (champ `rank_succ`) : `oui` pour V133, `non` pour V63.
- V29, V34, V35, V71, V72, V76, V80–V82, V84, V85, V91, V96, V99, V104, V111, V112, V114, V135, V138, V139, V147, V153 : seconde Tour / mouvement réfléchi / constats de lecture ; aucun de ces noms n'apparaît dans les trois fichiers.

Fragilité du fichier lu : `PrimalEventRaccord.lean` a grandi pendant la rédaction (685 puis 734 lignes) ; le décompte de la colonne 6 correspond à la version de 734 lignes. Si le fichier évolue encore, les lignes V100, V101, V102, V103, V121, V157, V172 (portées par `spectral_organism_member` / `spectral_organism_reconstructs`) et V51 sont celles qui changeraient.
