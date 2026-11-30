# Inventaire exp_4 — fragments/C1.md (audit sémantique de rhv3_lean)

Fichier unique de la liste : /opt/zeta24-lean/formalization/RHV6Fresh/experiments/audit_semantique/fragments/C1.md (3466 lignes, 473 Ko).

Note de lecture (honnêteté) : lu de la ligne 1 à la ligne 3466. Les tables sémantiques (l. 205-1040 et sections 1-8, l. 3160-3466) ont été lues ligne par ligne, en entier. Les tables purement analytiques « INFRA » (port Mathlib/P4Port/PerronPort/Zeta*, environ 1370 lignes, l. 1041-3159) ont été lues en entier jusqu'à l. 1480, puis, de l. 1481 à 3159, seules les lignes non-INFRA ont été lues intégralement ; les lignes INFRA de cette tranche ont été balayées par grep ciblé (RvM, Backlund, sorry, axiom) sans relecture une à une. Elles ne touchent aucune vérité Vi (l. 3227).

## 0. Nature du fichier

- Rôle : fragment « C1 » de l'audit cumulé de la BASE de RHV6Fresh, le projet `formalization/rhv3_lean`. Une ligne par théorème (2146 théorèmes, 161 modules : 158 sous `RHV3Lean.Objects`, 1 sous `Research`, 2 sous `Certification`). Pour chaque théorème : énoncé en mots, statut, lien aux vérités du maître (Vi, `VERITES_MAITRE.md` V1…V194, O1…O24, T1…T20) ou AJOUT/INFRA, nombre d'utilisateurs.
- Statuts du fichier (l. 3465) : CONFIRMÉE 1987 ; CONFIRMÉE SOUS CONDITION 146 ; IMPLIQUE RH SOUS PRÉMISSE 11 ; RÉFUTATION COMPILÉE 1 ; ÉQUIVALENTE À RH 1. 1371 lignes INFRA, 22 AJOUT, 753 lignes rattachées à une Vi (60 Vi distinctes).
- AXIOME/SORRY : aucun. Le fichier déclare (l. 29-30, 3362) sorryAx : 0 et axiome hors standard : 0 (seuls `propext`, `Quot.sound`, `Classical.choice`), contrôlé « par script » sur les champs `uses_sorry`, `nonstandard_axioms` du jsonl. C'est une affirmation du fragment ; seul le compilateur compte.
- Convention de statut du fragment (l. 22-28) : « CONFIRMÉE » = énoncé fidèle au maître, une hypothèse qui n'est que le domaine ou l'antécédent de la relation (hauteur > 0, x > 1, égalité de supports, hauteurs égales…) reste CONFIRMÉE ; « CONFIRMÉE SOUS CONDITION » = restriction substantielle (zéro hors ligne, 2π ≤ log(3/2)·T, prémisse nommée T1, T2, PMirrorCollision, PM9a…, loi locale, Source de sommabilité, estimation RvM).
- Équivalence en statuts de la consigne : CONFIRMÉE = COMPILÉ ; CONFIRMÉE SOUS CONDITION = COMPILÉ (conditionnel, prémisse nommée) ; IMPLIQUE RH SOUS PRÉMISSE = COMPILÉ (implication P ⟹ RH, P OUVERT) ; RÉFUTATION COMPILÉE = COMPILÉ + RÉFUTÉ ; ÉQUIVALENTE À RH = ÉQUIVALENT-À-RH.

Vocabulaire de la base (l. 11-17) : membre = zéro de la branche supérieure (T > 0) ; Tour = objet géométrique propre d'un zéro (phase, densité T/π, incidences x_k avec T·log x_k = phase + kπ) ; contacts C⁻ (incidence d'entrée) et C⁺ (dernier rayon) ; cellule = intervalle algébrique (C⁻, C⁺] ; « nombres trouvés » = premiers dans la cellule ; premier central ; T1 = régime où la cellule d'un membre contient exactement un premier (PUniqueCenterRegime) ; T2 = succession canonique des premiers centraux le long d'un passage (PCanonicalSuccession) ; PMirrorCollision = original et miroir ont le même premier central ; M9a/M9b = identité de canal reconstruction-depuis-les-zéros = ψ de Tchebychev, puis reconstruction de toute la grammaire ; passage = couple de zéros consécutifs ; place = (p_r, p_{r+1}) de l'histoire première ; fibre = zéros de même hauteur.

## 1. Modules sémantiques (une entrée par module ; noms Lean entre parenthèses)

### 1.1 Axe, cellule, contacts, comptage (le « lecteur » de la Tour)

**Objects.AlgebraicAxis (15)** — intervalle algébrique et ensemble des « nombres trouvés ».
- COMPILÉ : un entier est trouvé dans un intervalle ssi il est premier et dans (bord gauche, bord droit] (`thm_mem_foundPrimes_iff`). Tout trouvé est un vrai premier dans l'intervalle (`thm_foundPrimes_isPrime`, `thm_foundPrimes_in_interval`). Aucun premier n'est déplacé (`thm_foundPrimes_no_prime_is_moved`).
- RIGIDITÉ COMPILÉE : l'ensemble trouvé est fonction des seuls bords (`thm_foundPrimes_determined_by_endpoints`).
- COMPILÉ : l'intervalle témoin (1,4] contient au moins deux premiers, une cellule peut en contenir plusieurs (`thm_foundPrimes_generallyPlural`, V151). Ordre de l'axe préservé par log (`thm_algebraicAxis_log_lt_log_iff`, INFRA).

**Objects.ContactsAndCell (11)** — contacts et cellule d'une fenêtre.
- COMPILÉ (inversion, V45) : le diamètre logarithmique de la cellule vaut exactement m·π/T (`thm_cellLogDiameter_formula`) ; la hauteur se retrouve depuis les contacts, T = m·π/(log C⁺ − log C⁻) (`thm_inversion_recovers_height`) ; la position radiale se retrouve depuis le contact d'entrée, β = T/tan(T·log C⁻) (`thm_inversion_recovers_radialPosition`).
- RIGIDITÉ COMPILÉE : même empan, mêmes deux contacts ⟹ même membre (`thm_sameContactData_sameMember`, V46) ; l'inversion (C⁻,C⁺,m) → (T,β) est une application.
- COMPILÉ : C⁻ < C⁺ (`thm_contacts_strictOrder`), contacts positifs, cellule = Ioc (`thm_cellCarrier_eq_Ioc`).

**Objects.CountingRigidity (12)** — rigidité du comptage.
- RIGIDITÉS COMPILÉES : N = b − a, le cardinal des trouvés est la différence des rangs de comptage aux deux bords (`thm_cellFoundCount_eq_edgeRankDifference`, utilisé 13 fois) ; dualité comptage/rang (`thm_edgeRank_le_iff_lt_primeAtRank`, 7 utilisateurs RHV6) ; l'ensemble trouvé est l'image par « premier de rang » de l'intervalle des rangs [a,b) (`thm_foundPrimes_eq_image_rankInterval`) ; N = 1 ⟺ unique premier dans la cellule (`thm_cellFoundCount_eq_one_iff_existsUniquePrime`).
- COMPILÉ : le comptage lit sans déplacer les contacts (`thm_countingReads_doesNotMoveContacts`, V52/V53). Premier central premier, dans la cellule si compte non nul (`thm_cellCentralPrime_*`, `thm_memberCentralPrime_*`).

**Objects.CanonicalTowerOperator (12)** — opérateur de Tour canonique : relectures.
- COMPILÉ : κ = (T·log C⁻ − phase)/π, entier (`thm_kappa_eq_entry_quotient`, `thm_kappa_quotient_isInteger`) ; empan = densité · diamètre log (`thm_span_eq_density_mul_logDiameter`) ; T = nb d'étages · π / diamètre log de la cellule (`TCanonicalTowerOperator.thm_operator_height_eq_span_pi_div_logDiameter`) ; β = T / tan(T·log C⁻) (`thm_operator_radialPosition_eq_height_div_tan`).
- RIGIDITÉS : même empan + mêmes contacts ⟹ même membre (`thm_operator_sameContactData_sameMember`) ; toutes les lectures sont fonctions du seul membre (`thm_operatorReadings_are_functions_of_member`).

**Objects.CanonicalTrueTowerState (20)** — état canonique de la Tour vraie ; fenêtres.
- COMPILÉ : largeur log entre contact canonique et suivant = π/T (`thm_canonicalContact_consecutive_width`) ; loi tangentielle β·tan(T·log C⁻) = T (`thm_canonicalContact_tangent_law`) ; contact d'entrée canonique ≥ 2 (`thm_canonicalContactMinus_ge_two`) ; contact terminal ≤ 2·exp(2π/T) (`thm_canonicalContactPlus_lt_two_mul_exp_twicePi`) ; fenêtre doublante contient au moins un premier (Bertrand) (`thm_tWindowSpanDoubling_foundCount_ge_one`).
- RIGIDITÉ : même paire de contacts canoniques ⟹ même membre (`thm_canonicalTrueTowerState_injective`).
- CONFIRMÉE SOUS CONDITION (2π ≤ log(3/2)·T) : cellule canonique sans aucun premier (`thm_canonicalCell_foundCount_eq_zero_of_height_large`).
- RÉFUTATION COMPILÉE (conditionnelle) : pour T ≥ 2π/log(3/2), « la cellule canonique contient exactement un premier » est FAUSSE (`thm_PCanonicalCellFoundCountOne_is_false`, V151).
- NO-GO COMPILÉ (V43, sous 2π ≤ log(3/2)·T) : le compte de trouvés n'est pas déterminé par (T, β) seul : deux fenêtres légitimes du même membre donnent compte 0 et ≥ 1 (`thm_count_not_determined_by_T_beta_alone`, version corrigée empan 1 fixé `..._v2`).

**Objects.CanonicalWindowRule (10)** — opérateur de rapport quatre.
- COMPILÉ : C⁺/C⁻ ≥ 4 ; un intervalle de bord gauche ≥ 1 et de rapport ≥ 4 contient deux premiers distincts (`thm_ratioFourInterval_containsTwoPrimes`) ; cellule de l'opérateur de rapport quatre non vide, premier central dedans.

**Objects.HarmonicTower (14)** — Tour harmonique d'un membre.
- COMPILÉ : hauteur, position radiale, phase, densité > 0 ; phase < π/2 (`thm_rTowerPhase_lt_piDivTwo`) ; équation d'incidence T·log x_k = phase + kπ (`thm_rTowerLogIncidence_phaseEquation`) ; décalage exact log x_{k+n} − log x_k = nπ/T (`thm_rTowerLogIncidence_shift`) ; rayons strictement croissants (`thm_rTowerIncidence_strictOrder`).
- RIGIDITÉ : état de Tour injectif (même état ⟹ même membre) (`thm_tTowerState_injective`) ; coordonnées de Tour fonctions du seul membre (`thm_towerCoordinates_are_functions_of_member`).

**Objects.TrueTowerState (11), Objects.TrueTowerCarrier (18)** — porteur de Tour vraie, état (contactMinus, contactPlus).
- COMPILÉ : largeur π/T ; loi tangentielle ; la largeur inverse exactement la hauteur, la loi tangentielle inverse exactement β (`thm_decodedHeight_eq_zeroHeight`, `thm_decodedRadialPosition_eq_zeroRadialPosition`) ; inversion de la cellule sans prémisse ni premier : T = π/log(C⁺/C⁻) (`thm_carrierCell_heightInversion`).
- RIGIDITÉ : une même paire de vrais contacts ne peut porter deux membres (`thm_same_true_contacts_same_member`, `thm_sameCarrierProvenance_sameMember`). Deux membres distincts ont des occurrences distinctes sans prétendre que les premiers nus le soient (`thm_distinctMembers_distinctCarrierOccurrences`).
- COMPILÉ : la reconstruction Λ → ψ → J → π lit la cellule contacts-only du porteur (`thm_carrierVonMangoldtChebyshev_sameCell`).
- CONFIRMÉE SOUS CONDITION (loi locale) : sur le porteur, R-PASS ⟺ loi locale (COMPILÉ, `thm_carrier_rpass_iff_localLaw`) ; sous la loi locale : premier central d'entrée < sortie, distincts, couloir vide (`thm_carrier_rpassClause_order`, `..._endpointsDistinct`, `..._corridorEmpty`).

**Objects.RatioFourStateControl (1), Objects.PrimeOccurrence (11), Objects.TowerTransition (6), Objects.Triple/TripleGrammarEvolution/TripleTransitionRigidity (7+5+8)** — occurrence première, transitions, triples.
- COMPILÉ : l'occurrence porte le premier de son rang ; même provenance de lecture ⟹ même membre (R-ATT, `thm_rATT_sameProvenance_sameMember`) ; deux occurrences distinctes peuvent porter le même premier : la provenance ne sépare pas les premiers (`thm_rATT_doesNotSeparatePrimes`, V131).
- COMPILÉ : largeurs de cellules π/T_gauche, π/T_droit ; écart de largeur = π·(1/T_droit − 1/T_gauche) (`thm_widthGap_eq_heightGap_reciprocal`) ; si la hauteur croît, la cellule de sortie est strictement plus étroite (`thm_widthRight_lt_widthLeft_of_heightGap_pos`).
- COMPILÉ : dans un triple de zéros consécutifs, le médian est la sortie du premier passage et l'entrée du second ; l'adjacence des deux images grammaticales ⟺ le premier passage atteint son membre postérieur ⟺ rang du médian = rang de l'antérieur + 1 (`thm_sameMiddlePrime_iff_reachesOwnLaterMember`, `thm_sameMiddlePrime_iff_midRank_succ_prevRank`). Les trois premiers canoniques d'un triple sont strictement croissants (`thm_threeCanonicalPrimes_strict`). Aucune transition première canonique n'est diagonale (`thm_primeTransition_notDiagonal`, V60).
- COMPILÉ (AJOUT, NO-GO local) : la moyenne de deux écarts ne détermine pas le couple (`thm_triple_mean_does_not_determine_pair`).

### 1.2 Zéros, ordre, fibres, passages, événements de hauteur

**Objects.TrueZero (11), Objects.UpperRepresentative (6), Objects.Universalization (5), Objects.ZetaRealSegment (17)** — vrais zéros.
- COMPILÉ : ζ s'annule au support ; deux vrais zéros de même support sont le même (`thm_zero_identity_of_sameSupport`) ; β ∈ ]0,1[ (`thm_zeroRadialPosition_positive`, `..._lt_one`) ; hauteur d'un zéro supérieur > 0 ; la hauteur d'un vrai zéro n'est jamais nulle, la branche supérieure est exhaustive (`thm_zeroHeight_ne_zero`) ; pas de zéro réel dans (0,1).
- COMPILÉ, sens ÉQUIVALENT-À-RH côté « conséquence » : RH (Mathlib) ⟹ tout vrai zéro a β = 1/2 (`thm_zeroRadialPosition_half_of_riemannHypothesis`, AJOUT A7 ; 11 utilisateurs RHV6). Le nom promet RH, le type est le SEUL sens RH ⟹ centralité (l. 3365). Ne doit pas servir d'entrée de la preuve.
- COMPILÉ : conjugué de même multiplicité, hauteur opposée, même β ; représentant supérieur ; si tout zéro supérieur est central, tout zéro l'est (`thm_allRadialPositions_of_upperBranch`).
- IMPLIQUE RH SOUS PRÉMISSE : si tout zéro supérieur a β = 1/2 alors RH (`thm_riemannHypothesis_of_allUpperOnCriticalLine`) ; la prémisse est la conséquence de RH par A7 : circulaire comme entrée.

**Objects.ZeroGapGrammar (13)** — ordre des membres.
- RIGIDITÉ COMPILÉE : l'ordre des membres est exactement « hauteur d'abord, position radiale ensuite » (`thm_zeroMemberPrecedes_iff_height_radial_lex`, utilisé par 14 théorèmes RHV6) ; la clé (hauteur, β) est injective (`thm_zeroOrderKey_injective`) ; deux membres distincts sont comparables ; écart de hauteur d'un couple ≥ 0 et nul ⟺ même fibre (`thm_zeroPairHeightGap_zero_iff_sameFiber`) ; deux membres distincts de même hauteur ont un écart nul (`thm_distinctSameFiberMembers_haveNullGap`).

**Objects.OffFibreAndPassage (8), Objects.Passage (7)** — fibres et passages.
- COMPILÉ : fibre de hauteur finie (`thm_zeroHeightFiber_finite`) ; un membre entre deux membres de même hauteur a cette hauteur (`thm_sameFiberInterposition`) ; une fibre à deux membres porte un couple consécutif (`thm_existsConsecutiveInFiber`).
- RIGIDITÉS : passage nul ⟺ même hauteur (`thm_zeroPassage_null_iff_sameHeight`, 8 utilisateurs RHV6) ; non nul ⟺ écart de hauteur > 0 (`thm_zeroPassage_nonNull_iff_gapPositive`) ; écart de passage ≥ 0.
- CONFIRMÉE SOUS CONDITION (zéro hors ligne) : un zéro hors ligne produit un passage consécutif d'écart de hauteur nul (`thm_offCriticalLine_existsNullPassage`, V66/V68).

**Objects.HeightEventPrimeGap (18)** — événements de hauteur ↔ écarts premiers.
- COMPILÉ : deux membres de même hauteur ont le même événement et le même index de hauteur (`thm_sameHeight_sameHeightEvent`, `thm_heightEventIndex_eq_of_sameHeight`, V131) ; β n'avance pas l'événement premier (`thm_beta_does_not_increment_primeEvent`) ; l'index d'événement avance de un sur un écart de hauteur (`thm_consecutiveHeightEvents_index_succ`) ; l'occurrence M^Z d'un événement de hauteur est son premier canonique sans hypothèse (`thm_heightEventMZOccurrence_eq_canonicalPrime_unconditional`).
- RIGIDITÉ COMPILÉE : un écart de hauteur s'envoie exactement sur l'écart premier (entrée = premier de rang, sortie = successeur) (`thm_T2_heightGap_maps_to_exact_primeGap`, `thm_heightGap_primeGap_exact`, `thm_heightGrammarEvent_is_exact_primePair`).
- CONFIRMÉE SOUS CONDITION (zéro hors ligne) : original et miroir ont même événement de hauteur et même occurrence M^Z par hauteurs (`thm_offMirror_sameHeightEvent`, `..._samePrime`) ; le couple hors ligne ne peut pas former les deux extrémités d'un écart de hauteur (`thm_offMirror_cannot_consume_primeGap`).

**Objects.MemberZeroSourceOccurrence (8), MemberSensitiveMZCorrespondence (6), MemberPassagePrimeNonNull (5), PrimeGrammarTransitionRigidity (2)** — index zéro-source, ancre canonique.
- RIGIDITÉS COMPILÉES : l'index zéro-source est strictement croissant et injectif (`thm_zeroSourceIndex_strictMono`, `thm_zeroSourceIndex_injective`) ; il avance d'exactement 1 sur un passage consécutif (`thm_zeroSourceIndex_succ_of_passage`, V56/V57/V150, 3 utilisateurs RHV6) ; M^Z = M sans hypothèse : l'occurrence M^Z d'un membre est son ancre canonique (`thm_memberMZOccurrence_eq_canonicalAnchor_unconditional`) ; l'ancre canonique du postérieur est le successeur premier de l'index de l'antérieur (`thm_memberCanonicalAnchor_succ_of_passage`) ; ancres canoniques des deux extrémités d'un passage strictement ordonnées (`thm_memberCanonicalAnchors_strict_of_passage`).
- COMPILÉ : sur un passage, ou bien la hauteur croît strictement, ou bien elle est égale et β croît (`thm_passage_height_strict_or_sameHeight_radial`).
- CONFIRMÉE SOUS CONDITION (PM9aChannelIdentityOnNaturals) : versions « sous M9a » (le même résultat est ensuite prouvé sans hypothèse).

**Research.SameHeightPrimeStability (11)** — stabilité à même hauteur.
- COMPILÉ : à même hauteur, cellules propres de même largeur log ; membres distincts ⟹ cellules propres distinctes (V46) ; pour un zéro hors ligne, original et miroir ont des cellules propres distinctes, des ancres canoniques distinctes et des occurrences M^Z distinctes (`thm_trueOff_mirrorOwnCells_distinct`, `thm_offMirror_canonicalAnchors_distinct`, `thm_offMirror_memberMZOccurrences_distinct`, V69/V74) ; ancre atterrit dans sa cellule ⟺ index zéro-source dans la fenêtre de rangs (`thm_memberCanonicalAnchor_mem_ownCell_iff_sourceIndex_rankWindow`).
- CONFIRMÉE SOUS CONDITION (consécutivité) : deux membres consécutifs ont des ancres strictement croissantes et distinctes ; occurrences M^Z = ancres successives (z_n ↔ p_n, z_{n+1} ↔ p_{n+1}) (`thm_consecutive_canonicalPrimes_strict`, `thm_consecutive_memberOccurrences_eq_successiveCanonicalPrimes`).

### 1.3 Premiers : grammaire, successions, mod 6

**Objects.PrimeGapGrammar (12)** — histoire première unique.
- RIGIDITÉS COMPILÉES : énumération par rang strictement croissante, injective, surjective sur les premiers (`thm_primeAtRank_strictMono`, `..._injective`, `..._surjective_onPrimes`) ; l'écart premier ne dépend que du rang (`thm_primeGap_depends_on_rank_alone`) ; l'histoire première est unique : toute énumération croissante d'image les premiers est l'énumération canonique (`thm_primeHistory_unique`, V13/V14) ; tout écart premier > 0 (`thm_primeGap_positive`) ; aucun premier strictement entre deux successifs (`thm_noPrimeStrictlyBetweenSuccessivePrimes`).

**Objects.PrimeSuccessionBridge (10)** — pont succession ↔ comptage.
- RIGIDITÉ COMPILÉE : pour deux premiers, succession canonique complète ⟺ écart de comptage = 1 (`thm_isNextPrime_iff_countDiff_one`) ; deux premiers en succession occupent les rangs Nat.count p et successeur (`thm_isNextPrime_gives_rank`) ; rang de comptage de n = nombre de premiers ≤ n.
- COMPILÉ (V174) : deux premiers successifs avec p > 3 portent exactement une des quatre transitions mod 6 (`thm_grammar_promotion_of_isNextPrime`).

**Objects.PrimeTransitionGrammar (13)** — grammaire mod 6.
- COMPILÉ : tout premier > 3 ≡ 1 ou 5 mod 6 ; quatre transitions (keep11, switch15, switch51, keep55) exhaustives et uniques ; classe d'écart mod 6 ∈ {0,2,4}, unique ; les écarts non nuls mod 6 consécutifs alternent 2,4 / 4,2 (`thm_change_skeleton_alternates`) ; une suite de transitions de maintenance conserve l'état (`thm_state_preserved_of_maintenance_run`). (Seule la « première couche » est compilée, aucun motif/famille/méta-pattern, l. 3347.)

**Objects.TowerGrammarMorphism (5), Objects.PlaceAndLocalLaw (5), Objects.TransportOnOperator (9), Objects.RPassFull (4)** — image grammaticale d'un passage, loi locale, R-PASS.
- COMPILÉ : le rang grammatical d'un passage est le rang premier du membre d'entrée ; l'entrée de l'image grammaticale est le premier central de la cellule propre du membre d'entrée (`thm_grammarImageEarlier_eq_leftCentralPrime`) ; un passage atteint son membre postérieur ⟺ rang de sortie = rang d'entrée + 1 (`thm_reachesOwnLaterMember_iff_rank_succ`) ; aucune place n'est nulle, écart positif, couloir vide (`thm_place_isNeverNull`, `thm_place_gap_positive`, `thm_place_corridorEmpty`).
- RIGIDITÉ COMPILÉE : un transport sensible aux membres ⟺ loi locale du transport sur la place (`thm_rpass_iff_localLaw_generic`, `thm_rpass_iff_localLaw`).
- CONFIRMÉE SOUS CONDITION : sous loi locale, les premiers centraux sont les extrémités de la place, entrée < sortie, distincts, couloir vide (`thm_rpassClause_*`) ; sous transport complet, passage nul ⟺ image nulle (`thm_fullRpass_null_iff`).

**Objects.CanonicalT1 (7), Objects.CanonicalT2 (8)** — régimes T1 et T2.
- COMPILÉ : T1 ⟺ R = L + 1 entre rangs de comptage des deux bords (`thm_T1_iff_rightEdgeRank_eq_leftEdgeRank_succ`) ; T1 ⟺ la cellule de chaque membre atterrit sur exactement un rang (`thm_T1_iff_existsUniqueGrammarLanding`).
- CONFIRMÉE SOUS CONDITION (T1 = PUniqueCenterRegime) : sous T1 la cellule contient exactement un premier, le premier central est cet unique premier (`thm_T1_existsUniquePrime`, `thm_T1_centralPrime_eq_C3`, `thm_T1_centralPrime_unique`) ; rang de comptage du premier central = rang au bord droit (`thm_centralPrime_countRank_eq_rightEdgeRank`).
- CONFIRMÉE SOUS CONDITION (T2 = PCanonicalSuccession) : T2 est la loi locale du transport (`thm_T2_localLaw`), le premier central de sortie dépasse strictement celui d'entrée (`thm_T2_order`), extrémités distinctes, couloir vide ; sous T1 + T2 la cellule de sortie porte le successeur canonique et son inversion redonne la hauteur du membre postérieur (`thm_T1_T2_heightRecoveredAtSuccessorCell`, V45/V54). Le comptage (PT2CountingSuccession) suffit à produire T2 (`thm_PCanonicalSuccession_of_countingHypothesis`, AJOUT).

**Objects.T1AloneCounterexampleForT2 (8)** — NO-GO local (AJOUT A3).
- COMPILÉ (contre-exemple) : deux cellules témoins à un seul premier chacune (T1 sur les deux) ont pour premiers centraux 2 et 5, écart de comptage 2 : T1 seul ne force ni écart de comptage 1 ni égalité de rangs (`thm_T1_alone_does_not_force_T2_countDiff`, `thm_T1_alone_does_not_force_T2_rankEquality`, `thm_counterexample_*`). T2 n'est donc pas conséquence de T1.

### 1.4 Hauteur, portée première, lecture de l'écart (lien avec (b))

**Objects.TowerPrimeGapSpan (12)** — portée première d'une Tour sur une place.
- COMPILÉ : la portée première vaut T/π · log(1 + g_n/p_n) (`thm_towerPrimeGapSpan_eq_log_one_add`) ; différence de portée entre deux membres sur la même place linéaire dans l'écart de hauteur (`thm_towerPrimeGapSpan_diff`).
- RIGIDITÉS COMPILÉES (V60, V158) : la portée coïncide sur une place ⟺ les hauteurs coïncident (`thm_towerPrimeGapSpan_eq_iff_height_eq`, 4 utilisateurs RHV6) ; la portée croît ⟺ la hauteur croît (`thm_towerPrimeGapSpan_gt_iff_height_gt`) ; l'écart de hauteur se retrouve exactement depuis l'écart de portée (`thm_towerPrimeGapSpan_heightGap_formula`).
- RIGIDITÉ COMPILÉE : l'écart premier se retrouve depuis la portée d'un seul membre, g_n = p_n·(exp(π·D/T) − 1), D = portée (`thm_primeGap_recovered_from_span`). Rapport log d'une place > 0 (`thm_primeGapLogRatio_pos`, 9 utilisateurs RHV6).
- CONFIRMÉE SOUS CONDITION (écart de hauteur nul) : un passage d'écart nul lit la même portée que son extrémité gauche sur toute place (`thm_towerPrimeGapSpan_eq_of_heightGap_zero`).

**Objects.TerminalCoreStrength (11)** — conservation de la nullité d'écart.
- COMPILÉ : l'écart de hauteur source est conservé par l'attachement de place ; la Tour décode exactement l'écart T(B) − T(A) (`thm_towerDecodedPassageHeightGap_eq_sourceHeightGap`) ; la nullité est conservée comme provenance ⟺ nullité de la relation du passage.
- CONFIRMÉE SOUS CONDITION (zéro hors ligne) : l'objet enrichi conserve un écart source nul ET porte une place première non nulle : les deux coexistent (`thm_off_zeroSourceGap_and_strictPrimePlace_coexist`).
- ÉQUIVALENT-À-RH : il existe une conversion « nullité zéro ⟹ diagonalité première » ⟺ aucun passage n'a une relation nulle (PNoNullPassage, prouvé ↔ RH par `RHV6Fresh.noNullPassage_iff_riemannHypothesis`) (`thm_existsZeroNullityToPrimeDiagonal_iff_noNullPassage`, V188). Face de la clé, pas une entrée.
- IMPLIQUE RH SOUS PRÉMISSE : PZeroNullityForcesPrimeDiagonal ⟹ RH (`thm_zeroNullityToPrimeDiagonal_implies_riemannHypothesis`, V110) ; mêmes prémisses ⟹ aucun zéro hors ligne / tout zéro supérieur central.

### 1.5 Hors ligne : paire miroir, signature, bandes, défaut critique

**Objects.FunctionalMirror (7), Objects.SamePrimeCollision (6)** — miroir fonctionnel.
- COMPILÉ : miroir de support Re = 1 − β, Im = T (même hauteur) (`thm_mirrorSupport_re`, `..._im`, `thm_mirror_sameHeight`, `thm_mirror_radialPosition`) ; ζ s'annule au miroir.
- CONFIRMÉE SOUS CONDITION (zéro hors ligne) : le miroir est distinct, même hauteur, comparable, écart de hauteur nul (`thm_offCriticalLine_mirror_distinct`, `thm_offCriticalLineUpper_twoDistinctSameFiberMembers`).
- CONFIRMÉE SOUS CONDITION : si le premier central du porteur est injectif et coïncide sur original/miroir, False (`thm_off_impossible_by_samePrimeCollision`) ; sous cette collision sur tout zéro hors ligne, tout zéro supérieur est central (`thm_allUpperCentral_by_samePrimeCollision`).
- IMPLIQUE RH SOUS PRÉMISSE : injectivité du premier central + collision de même premier ⟹ RH (`riemannHypothesis_of_samePrimeCollision`, `thm_riemannHypothesis_of_named_mirrorCollision`). Prémisses OUVERTES.

**Objects.CanonicalRiemannHypothesis (4)**.
- CONFIRMÉE SOUS CONDITION : sous POffMirrorSameReconstructedPrime (égalité des occurrences M^Z du zéro et de son miroir pour tout zéro hors ligne), aucun zéro supérieur hors ligne (`thm_offMirror_sameReconstructedPrime_contradiction`, `thm_allUpperOnCriticalLine_of_sameReconstructedPrime`).
- IMPLIQUE RH SOUS PRÉMISSE : POffMirrorSameReconstructedPrime ⟹ RH (`thm_riemannHypothesis`, `thm_riemannHypothesis_of_sameReconstructedPrime_alone`). Note du fragment (l. 3333-3335, lecture de type, non compilée) : `thm_offMirror_memberMZOccurrences_distinct` établit que les occurrences M^Z de original et miroir sont DISTINCTES pour tout zéro hors ligne ; la prémisse en exige l'égalité ; elle n'est donc satisfaite que si aucun zéro hors ligne n'existe (prémisse équivalente à RH en pratique, non compilée comme équivalence). Ne peut servir d'entrée.

**Objects.OffGrammarDetection (3), OffGrammarSuccessionContradiction (1), OffMirrorCollisionViaCanonicalSuccession (5)** — détection hors grammaire.
- COMPILÉ : l'entrée de l'image grammaticale du passage hors ligne est le premier central du membre original ; elle coïncide avec celui du miroir ⟺ même premier central (`thm_offGrammarImageEarlier_eq_mirrorCentralPrime_iff`) ; un passage hors ligne atteint son membre postérieur ⟺ le successeur du rang de l'image est le premier central du miroir (`thm_offReachesOwnLaterMember_iff_successorCollision`).
- NO-GO COMPILÉ conditionnel (AJOUT A4) : T2 étendue à la fibre + PMirrorCollision incompatibles : False pour tout zéro hors ligne (`thm_off_impossible_of_T2_and_mirrorCollision`) ; PMirrorCollision + T2 sur transition hors ligne incompatibles (`thm_off_impossible_of_mirrorCollision_and_t2Off`) ; ce sont des exclusions entre prémisses nommées, pas inconditionnelles (l. 3356-3358). Le « collision » du fragment n'est pas la collision lecture/vérification du maître.
- IMPLIQUE RH SOUS PRÉMISSE : T1 + T2 + PMirrorCollision ⟹ RH (`thm_riemannHypothesis_of_T1_T2_mirrorCollision`).

**Objects.OffMirrorDifferenceBands (12), OffMirrorOverlapReduction (4), OffMirrorChebyshevChannel (12)** — bandes de différence (AJOUT A1, A2).
- COMPILÉ : pour un zéro hors ligne, β et phase de l'original diffèrent de ceux du miroir (`thm_offRadialPosition_ne`, `thm_offPhase_ne`, V162) ; écart de phase miroir/original < π/2 en valeur absolue.
- CONFIRMÉE SOUS CONDITION (PMirrorSameStageLogGap = même étage de décalage log) : le décalage log entre les contacts d'entrée du miroir et de l'original est non nul et strictement inférieur à la largeur π/T (`thm_mirrorLogGap_ne_zero`, `thm_mirrorLogGap_abs_lt_width`, V183/V186 « capture presque réalisée, défaut en 1/T, sans jamais l'être ») ; chaque contact d'entrée est strictement sous le second contact de l'autre (`thm_crossContactMinus_lt_contactPlus_of_stage`, entrelacement strict) ; bandes de différence nichées dans une des cellules ; bande gauche finit avant que la droite ne commence (`thm_leftBand_lt_rightBand_of_stage`).
- CONFIRMÉE SOUS CONDITION (étage + T1) : les deux bandes ont même compte, égal à 0 ou 1 (`thm_mirrorBand_count_mem_zeroOne_of_T1`) ; collision miroir ⟺ bande gauche vide (`thm_mirrorCollision_iff_leftBandEmpty_of_T1`) ; si la bande gauche contient un premier, son poids Chebyshev est strictement inférieur à celui de la bande droite (`thm_mirrorBand_Dpi_one_imp_Dtheta_strict_of_T1`) ; si étage commun et deux bandes sans premier (POffDifferenceBandsPrimeFree) alors PMirrorCollision (`thm_mirrorCollision_of_stageAndBandsPrimeFree`).
- COMPILÉ : poids Chebyshev d'un intervalle à compte 0 est nul ; à compte 1 il vaut log du premier ; monotonie du compte par emboîtement (`thm_cellFoundCount_mono_of_nested`).

**Objects.OffNullPassageContactSeparation (2), OffPassageHeightSignature (3), OffTripleInsertion (2), TowerTransitionOffSignature (8), TowerCriticalDefect (2)** — signature hors ligne.
- RIGIDITÉS COMPILÉES : signature hors ligne complète : écart de hauteur nul, écart de largeur nul, écarts radial et de phase NON nuls (`thm_offTransition_signature`, V66/V162/V165) ; deux membres de même hauteur et de β distincts ont des contacts d'entrée distincts (`thm_contactMinus_distinct_of_sameHeight_diffRadial`) ; le passage nul d'un zéro hors ligne porte deux contacts d'entrée distincts (`thm_offNullPassage_contacts_distinct`, V163) ; les deux Tours de la paire redécodent la même hauteur (`thm_offMirror_ownDecodedHeights_eq`) ; un passage hors ligne n'est jamais non nul (`thm_offPassage_never_nonNull`).
- COMPILÉ (V180, algébrique, sans RH) : défaut critique d'une Tour = π(1/β − 2) (`thm_towerCriticalDefect_eq_radial`) ; il s'annule ⟺ β = 1/2 (`thm_towerCriticalDefect_eq_zero_iff`) ; somme des défauts d'un couple miroir = π(2β−1)²/(β(1−β)), nulle ⟺ β = 1/2, > 0 hors ligne (`thm_offCriticalDefectSum_eq`, `thm_criticalDefectSum_eq_zero_iff`, `thm_offCriticalDefectSum_pos`).
- COMPILÉ : sur l'arête du passage central, les deux membres du couple hors ligne lisent la même portée première (`thm_offCentral_sameArete_sameSpan_atOwnRank`, `thm_offCentral_sameSpan_allRanks`).
- CONFIRMÉE SOUS CONDITION : un zéro hors ligne produit une transition zéro dégénérée en hauteur ; si toute transition zéro dégénérée se transportait sur une transition première diagonale, un zéro hors ligne serait impossible (`thm_off_impossible_of_transitionDegeneracyTransport`, prémisse de loi de transport OUVERTE).

### 1.6 Canal de Tchebychev, reconstruction depuis les zéros (M9a/M9b)

**Objects.VonMangoldtChebyshev (7), ExplicitFormulaArithmeticBridge (9)** — COMPILÉ : saut de ψ en n = Λ(n) ; n premier ⟺ n ≥ 2 et Λ(n) = log n ; comptage reconstruit depuis J = π de Mathlib ; rang de comptage aux bords = rang reconstruit depuis Λ → ψ → J (`thm_edgePrimeRank_eq_primeCountingFromJ`, 3 utilisateurs RHV6) ; sur (C⁻,C⁺], le canal Chebyshev/Von Mangoldt donne le cardinal des trouvés et le premier central (`thm_vonMangoldtChebyshev_reads_same_interval`, V145) ; formes d'Abel Π-Mangoldt ↔ ψ.

**Objects.ZeroSourceReconstruction (21), ZeroSourceExplicitFormulaChannel (10)** — canal zéro-source ψ_Z.
- RIGIDITÉS COMPILÉES (V48/V121) : l'identité de canal M9a aux entiers est un théorème sans hypothèse (`thm_M9aChannelIdentityOnNaturals_proved`) ; la reconstruction depuis les zéros redonne, composante par composante, primalité, premier de rang, comptage, écarts, sans hypothèse (`thm_M9a_M9b_components_unconditional`) ; le premier de rang, comptage, successeur, écart reconstruits depuis le canal de Tchebychev sont les canoniques (`thm_reconstructedPrimeAtRank_eq_canonicalPrimeAtRank`, `..._Gap_eq_canonicalGap`, `..._Counting_...`, `..._Successor_...`).
- CONFIRMÉE SOUS CONDITION (ψ_Z = ψ ou accord aux entiers) : M9b grammar rigidity (`thm_M9b_grammar_rigidity`, `thm_M9b_pointwise_components`, `..._weak`) ; un canal d'accord aux entiers avec ψ reconstruit exactement Nat.Prime (`thm_primeFromPsi_eq_of_agree_on_naturals`) ; M9a sur le domaine x > 1 ⟹ identité totale (`thm_M9a_total_of_domain`).
- COMPILÉ (anti-trivialité) : le canal nul ne reconstruit aucun premier (`thm_zeroChannel_reconstructs_no_primes`) ; la reconstruction n'est pas un alias définitionnel ; ψ_Z et ψ valent 0 en 1 mais pour des raisons distinctes.
- COMPILÉ (V124/V157) : la somme tronquée sur les zéros est assemblée depuis des contributions étiquetées par membre avant agrégation (`thm_symmetricZeroSum_eq_labelled_sum`) ; fenêtre symétrique en hauteur finie (`thm_symmetricZeroWindow_finite`).

**Objects.Zeta… (P4_4*, P4_5, P4_6, P5, Perron*), Kadiri/Backlund/Hadamard** — formule explicite lissée de Riemann (V100/V102/V121).
- COMPILÉ : résidu de l'intégrande de Perron en un zéro ρ = −m(ρ)·f(x,ρ), terme explicite propre du zéro (`zetaPerron_residue_at_zeta_zero`, `residue_perronZetaIntegrand_zero`, `tendsto_mul_neg_logDeriv_riemannZeta_zero`) ; formule explicite lissée de Riemann : somme lissée de von Mangoldt = x/2 + termes en 0, −1 + Σ résidus triviaux + Σ résidus non triviaux (`smoothed_riemann_explicit_formula`) ; −ζ'/ζ = Σ Λ(n)/n^s sur Re s > 1 ; ψ reconstruit depuis les zéros = ψ de Chebyshev (`psiRecoveredFromZeros_eq_psi`) ; Π reconstruit = Π de von Mangoldt ; module du terme de zéro ≤ x·m(ρ)/|Im ρ|² (`norm_nontrivialZeroResidueTerm_le_weighted`, V102) ; séries résiduelles sommables ; factorisation de Hadamard de ξ (`riemannXi_hadamard_factorization*`) ; ζ ne s'annule pas sur Re s = 1 (`ZetaNoZerosOn1Line`).
- COMPILÉ (bornes de comptage) : seul majorant inconditionnel compilé : |N(T)| ≤ A·T^(3/2) (`Backlund.zetaCounting_crude_majorant`) ; les énoncés de type Riemann–von Mangoldt sont reçus en prémisse (« estimation RvM », `Kadiri.*_of_RvM`, `Source`) : CONFIRMÉE SOUS CONDITION (INFRA).
- Symétries : équation fonctionnelle ζ(z) = 2(2π)^(−w)Γ(w)cos(πw/2)ζ(w) (`Complex.riemannZeta_eq_reflected`), Λ(s) = Λ(1−s), orbite {ρ, ρ̄, 1−ρ, 1−ρ̄} de même multiplicité (`zetaConjugationReflectionOrbit_zero`, `..._multiplicity_eq`, `zetaZeroMultiplicity_zetaReflect`).

### 1.7 Certification

**Certification.Challenge (82) / Certification.Solution (82)** — énoncés gelés / rejoués (section 7 du fichier, l. 3440-3458).
- Mêmes 82 noms, types identiques 82/82, dépendances identiques ; preuves = termes de production. `Challenge` : `TRUSTED_CHALLENGE = true`, `FROZEN_AFTER_CREATION`, blob Git gelé 344644304c… ; `Solution` : régénéré à chaque tour. `run_comparator.sh` : gardes, blob inchangé, 63 cibles de `comparator.json`, `#print axioms` (propext, Quot.sound, Classical.choice seulement), rejeu noyau (lean4export, landrun, nanoda) ; `INFRA_MISSING`/`NOT_RUN` ≠ PASS.
- 19 énoncés gelés non ciblés par Comparator (9 en C1, 2 en C2 rATT, 7 en C6, `cmp_CONTROL_principal_branch_carrier`) ; 18 sans `#print axioms`.
- Aucun énoncé RH sans hypothèse gelé : seuls `cmp_C7_riemannHypothesis_of_allUpperOnCriticalLine` et `cmp_Y_riemannHypothesis_consumer` (conditionnels, IMPLIQUE RH SOUS PRÉMISSE). `comparator_manifest.json` : `families_not_covered = ['C7 — theorem RiemannHypothesis SANS hypothèse']`, 17 cibles NOT_REALISED (dont RIEMANN-HYPOTHESIS), 4 REALISED, `rh_equivalent_contracts = []`.

## 2. Résumé des statuts « sensibles » (à ne pas confondre)

- Aucun terme de type `RiemannHypothesis` fermé dans la base (l. 3363). 10 théorèmes (hors Solution) mentionnent RH : 8 implications P ⟹ RH (IMPLIQUE RH SOUS PRÉMISSE) : `thm_riemannHypothesis`, `thm_riemannHypothesis_of_sameReconstructedPrime_alone`, `thm_riemannHypothesis_of_T1_T2_mirrorCollision`, `riemannHypothesis_of_samePrimeCollision`, `thm_riemannHypothesis_of_named_mirrorCollision`, `thm_zeroNullityToPrimeDiagonal_implies_riemannHypothesis`, `thm_riemannHypothesis_of_allUpperOnCriticalLine`, + les deux jumeaux Certification ; plus le sens inverse `thm_zeroRadialPosition_half_of_riemannHypothesis`.
- ÉQUIVALENT-À-RH : `thm_existsZeroNullityToPrimeDiagonal_iff_noNullPassage` (V188, échelle `premise_ladder_tfae` : pas de passage nul ⟺ exclusion horizontale ⟺ superposition ⟺ absence d'entrelacement strict ⟺ D ≡ 0 ⟺ RH).
- Prémisses nommées OUVERTES (non déchargées par la base) : POffMirrorSameReconstructedPrime ; PUniqueCenterRegime (T1, déclarée non générale par V151) ; PCanonicalSuccession (T2) ; PT2CountingSuccession ; PMirrorCollision ; PCentralPrimeInjective ; PMirrorSameStageLogGap ; POffDifferenceBandsPrimeFree ; PT2AppliesToOffTransition ; PZeroNullityForcesPrimeDiagonal ; loi de transport de la dégénérescence ; PM9aChannelIdentityOnDomain (le cas aux entiers est prouvé) ; PIsMemberSensitivePassageTransport / loi locale ; estimations RvM (comme Source).

## 3. Cascades, correspondance RHV6Fresh (sections 3 et 6)

- 52 théorèmes de `rhv3_lean` sont utilisés directement par 148 théorèmes distincts de RHV6Fresh (206 usages, 45 modules) ; fermeture transitive : 779 théorèmes sur 1982 (dont 154 hors INFRA) (l. 3376-3378). Les plus utilisés par RHV6 : `thm_zeroRadialPosition_positive` (24), `thm_primeAtRank_strictMono` (14), `thm_zeroMemberPrecedes_iff_height_radial_lex` (14), `thm_zeroRadialPosition_half_of_riemannHypothesis` (11), `thm_primeGapLogRatio_pos` (9), `thm_zeroPassage_null_iff_sameHeight` (8), `thm_edgeRank_le_iff_lt_primeAtRank` (7), `thm_primeAtRank_isPrime` (7).
- Théorèmes de RHV6Fresh qui consomment ces racines (cités par le fragment) : `AnalyticContactPair.recovers_beta`, `InvertedContactPair.recovers_beta`, `contactMinus_eq_iff_radial_eq`, `grids_never_coincide`, `mirror_contacts_interlace`, `insertionDepth_le`, `mirror_phase_gap_eq_arctan`, `clock_ph_le_pn`, `expectedMinimum_le_mirror_occurrence`, `forcing_shared_expectedMinimum_is_collage`, `mirror_occurrence_strict`, `occurrences_agree_iff_riemannHypothesis`, `off_mirror_two_grammars`, `passage_heightEventIndex_dichotomy`, `grammarsAgree_at_iff_onLine_below`, `nullPassage_horizontal`, `passage_energy_sign_dichotomy`, `sameHeight_amplitude_inverts_at_primes`, `primeGap_ge_two_of_two_lt`, `height_lower_bound_of_phase_quantum`, `quantum_pair_satisfiable_at_same_height` (modules Terminal.*, Direct.*, Grammar.ExpectedMinimum, Voyage.FiberSuccessor).

## 4. Points ouverts Oi / tensions Ti éclairés (section 4, l. 3324-3358)

- O5/O7/O22 : aucun terme RH inconditionnel ; deux lois exigées de tout zéro hors ligne (voir ci-dessus).
- O10 : caractérisation de la droite critique reste ⟺ RH (via `noNullPassage_iff_riemannHypothesis`).
- O6/O9/T9 (isolement d'un terme) : la base donne le terme isolé de chaque zéro comme objet propre, et la somme lissée ; « Aucun théorème du lot ne relie le terme d'une paire hors ligne à ψ(x) − x : le théorème d'isolement du maître reste absent » (l. 3342).
- O18 : relation taille position-zéro / grandeur des premiers : seule borne compilée = majorant grossier Backlund A·T^(3/2) ; RvM en prémisse.
- O13/V176 : seule la première couche mod 6 est compilée ; aucun motif/famille/méta-pattern.
- V151/V147 : « cellule peut contenir plusieurs premiers » compilé (`thm_foundPrimes_generallyPlural`, `thm_ratioFourInterval_containsTwoPrimes`, `thm_PCanonicalCellFoundCountOne_is_false`) alors que 14 théorèmes du lot ont T1 dans leur type : pas de contradiction, ils sont sous condition.
- V128-V131/O10 (grammaire par membres vs par hauteurs) : côté hauteurs même événement/même premier pour original et miroir ; côté membres, occurrences et ancres distinctes ; les deux grammaires diffèrent hors ligne (compilé).
- T13 : l'ordre « n'est jamais un argument scientifique » mais `thm_zeroMemberPrecedes_iff_height_radial_lex` entre dans des preuves du lot et de 14 théorèmes RHV6.
- T2/T3 : « collision » = égalité des premiers centraux de la paire miroir, pas la collision lecture/vérification du maître.

## 5. Vérités du maître touchées (section 1, l. 3160-3225) — repères utiles

60 Vi touchées. Statut le plus fort : CONFIRMÉE sauf V5 (IMPLIQUE RH SOUS PRÉMISSE ×8), V43/V183/V186 (CONFIRMÉE SOUS CONDITION), V188 (ÉQUIVALENTE À RH). V110 (« aucun zéro distinct ne peut exister hors de la droite critique… ») : 17 théorèmes dont 1 CONFIRMÉE, 7 sous condition, 9 IMPLIQUE RH SOUS PRÉMISSE : c'est la conclusion RH atteinte seulement sous prémisse. V54 (82 théorèmes, 50 CONFIRMÉE, 32 sous condition) = succession des occurrences sur passages consécutifs ; V56/V57 : la place avance de un sur tout passage ; V59 : grammaire par hauteurs = grammaire par membres ⟺ RH (un seul théorème compilé, `thm_heightGrammarEvent_is_exact_primePair`, qui ne porte que la correspondance exacte hauteur ↔ paire première). V121 : 57 théorèmes compilés de la formule explicite lissée. V124 : la formule explicite ne contraint que la somme, jamais un terme isolé. V129 : accord de ψ reconstruit aux membres de côté bas.

## 6. Ajouts proposés (section 2, l. 3229-3258) — 22 théorèmes AJOUT

A1 bandes de différence de la paire miroir ; A2 monotonie du compte trouvé ; A3 T1 seul ne force pas la succession ; A4 incompatibilités entre prémisses nommées et existence d'un zéro hors ligne ; A5 fenêtre doublante ; A6 une moyenne ne remplace pas le couple ; A7 sens RH ⟹ centralité. Tous CONFIRMÉE SOUS CONDITION tant que les prémisses ne sont pas déchargées (sauf A2, A5, A6, A7 inconditionnels).

## 7. Incidents rapportés par le fragment (section 5, l. 3360-3371)

- Noms qui promettent plus que le type : `thm_riemannHypothesis`, `thm_riemannHypothesis_of_sameReconstructedPrime_alone`, `thm_zeroRadialPosition_half_of_riemannHypothesis`.
- docstring ≠ type : (a) `thm_PCanonicalCellFoundCountOne_is_false` docstring « FAUSSE » sans condition, type conditionnel à 2π ≤ log(3/2)·T ; (b) `thm_sameHeight_zeroPairHeightGap_eq_zero` docstring « unconditional », antécédent = égalité des hauteurs ; (c) en-tête de `Certification/Challenge.lean` déclare familles C0-C4 couvertes et C5 non couverte, alors que le fichier contient C5, C6 (LEGACY_DIAGNOSTIC), C7, C8, ROUTE, TRUE_CONTACTS, S4, O8, L15, L16, M9A, Y ; `comparator_manifest.json` liste C0…C8, C7 (conditionnel) et Y.
- 7 lemmes auto-générés (congr_simp, ofNat_ctorIdx) comptés comme théorèmes, classés INFRA.
- Doublons de noms Challenge/Solution (dispositif Comparator, voulu) : 2064 noms distincts pour 2146 lignes.
- Redondances : `p3c3_perronRectangle_*` répètent `perronRectangle_*` ; `Complex.ne_neg_nat_of_re_pos` répète `ne_neg_nat_of_re_pos`.

---

# PERTINENT POUR LA DEMANDE

Contexte : demande = fréquence attendue (hauteur) du signal suivant croît strictement (`ExpectedFrequencyRises`). Le fragment C1 ne contient aucun énoncé qui va des écarts exacts entre premiers vers les points de passage obligés du signal suivant par le moyen de la dynamique réelle des zéros ; il fournit les briques de la lecture « écart premier ↔ hauteur » côté Tour, et des no-go sur ce qui ne suffit pas.

**(a) Domination du premier zéro ON / fréquences plus hautes vs le reste**
- Ordre des membres = hauteur d'abord, β ensuite (`thm_zeroMemberPrecedes_iff_height_radial_lex`, COMPILÉ, RIGIDITÉ) : le « suivant » est défini par la hauteur, le β ne départage qu'à même hauteur.
- Index zéro-source strictement croissant, injectif, +1 sur tout passage consécutif (`thm_zeroSourceIndex_strictMono`, `thm_zeroSourceIndex_injective`, `thm_zeroSourceIndex_succ_of_passage`), M^Z = ancre canonique sans hypothèse (`thm_memberMZOccurrence_eq_canonicalAnchor_unconditional`), occurrences M^Z des membres consécutifs = premiers successifs (`thm_consecutive_memberOccurrences_eq_successiveCanonicalPrimes`, sous consécutivité) : le zéro de rang n est relié au premier de rang n, le suivant au successeur premier. Ce sont toutes des relations sur l'INDEX, pas sur la hauteur.
- Domination d'un terme par module : le terme résiduel d'un zéro est borné par x·m(ρ)/|Im ρ|² (`norm_nontrivialZeroResidueTerm_le_weighted`, `norm_perron_f_nontrivial_le_imag_square`, V102), séries sommables (`nontrivial_zero_residue_series_summable`) : les zéros de plus haute fréquence ont des termes plus petits, seule domination compilée. Mais la formule explicite ne contraint que la SOMME, jamais un terme isolé (V124 : `thm_symmetricZeroSum_eq_labelled_sum`), et « le théorème d'isolement du maître reste absent » (l. 3342). Aucun énoncé « le premier zéro ON domine » n'est dans le fichier.
- Seul majorant de comptage inconditionnel : |N(T)| ≤ A·T^(3/2) (`Backlund.zetaCounting_crude_majorant`, INFRA) ; RvM en prémisse.

**(b) La lecture de l'écart donne la hauteur seule**
- `thm_primeGap_recovered_from_span` : l'écart premier g_n = p_n·(exp(π·D/T) − 1) se retrouve depuis la portée D d'UN membre, avec T dans la formule (COMPILÉ) : l'écart seul ne donne pas T, il donne la combinaison portée/hauteur.
- `thm_towerPrimeGapSpan_heightGap_formula`, `thm_towerPrimeGapSpan_eq_iff_height_eq`, `thm_towerPrimeGapSpan_gt_iff_height_gt` (V60/V158, COMPILÉS) : sur une MÊME place, portée égale ⟺ hauteur égale ; portée croissante ⟺ hauteur croissante ; l'écart de hauteur se retrouve exactement depuis l'écart de portée. C'est la rigidité la plus proche de « la lecture de l'écart donne la hauteur seule » : sur une place fixée, β n'entre pas (V158 : la hauteur gouverne rythme et échelle, β déplace la phase), mais la portée est T/π·log(1+g/p), donc l'identification de T exige de connaître la place.
- Inversion par contacts : T = m·π/(log C⁺ − log C⁻) (`thm_inversion_recovers_height`, `thm_carrierCell_heightInversion`), β depuis le contact d'entrée seulement (`thm_inversion_recovers_radialPosition`), rigidité contacts ↦ membre (`thm_sameContactData_sameMember`, `thm_same_true_contacts_same_member`). La hauteur se lit depuis des contacts RÉELS de l'axe algébrique, pas depuis des premiers (V53 : les contacts ne sont pas des premiers).
- `thm_beta_does_not_increment_primeEvent` et `thm_sameHeight_sameHeightEvent` / `thm_heightEventIndex_eq_of_sameHeight` (V131) : β n'avance pas l'événement premier ; l'événement ne dépend que de la hauteur. `thm_T2_heightGap_maps_to_exact_primeGap` / `thm_heightGap_primeGap_exact` : un écart de hauteur s'envoie exactement sur l'écart premier (index antérieur → successeur).
- NO-GO (V43) : `thm_count_not_determined_by_T_beta_alone(_v2)` : le compte de premiers n'est pas déterminé par (T, β) seul pour 2π ≤ log(3/2)·T ; `thm_PCanonicalCellFoundCountOne_is_false` : l'unicité du premier de la cellule canonique est fausse en grande hauteur. La lecture de l'écart par la cellule NE donne donc pas la hauteur seule en haute hauteur (T1 non général).
- NO-GO (A3) : T1 seul ne force pas la succession (contre-exemple 2 et 5, écart de comptage 2).

**(c) Identifiabilité d'un signal depuis les seuls écarts premiers (discrets)**
- Histoire première unique (`thm_primeHistory_unique`), écart ne dépendant que du rang (`thm_primeGap_depends_on_rank_alone`), énumération injective : l'écart discret g_n est identifié par le rang. Rigidité hauteur ↔ écart discret : succession canonique complète ⟺ écart de comptage 1 (`thm_isNextPrime_iff_countDiff_one`). Le signal « suivant » est donc discret (un rang de plus), pas un continuum de bornes, côté premiers.
- Reconstruction depuis les zéros : M9a/M9b compilées sans hypothèse (`thm_M9aChannelIdentityOnNaturals_proved`, `thm_M9a_M9b_components_unconditional`, `psiRecoveredFromZeros_eq_psi`) : les zéros redonnent exactement primalité, premier de rang, comptage et écarts. Sens zéros ⟹ premiers (formule explicite), pas premiers ⟹ zéros.
- Pas dans le fichier : aucune injectivité « écarts premiers ⟹ hauteur de zéro ». `thm_triple_mean_does_not_determine_pair` (A6) : une moyenne d'écarts ne détermine pas le couple (NO-GO local). L'identification depuis la cellule ne passe que sous T1+T2 (CONFIRMÉE SOUS CONDITION) : `thm_T1_T2_heightRecoveredAtSuccessorCell` (sous T1 et T2 la cellule de sortie porte le successeur canonique et son inversion redonne la hauteur du membre postérieur) — le plus proche d'un énoncé « écarts exacts entre premiers ⟹ point de passage du signal suivant », mais conditionné à T1 (non général) et T2 (OUVERT).

**(d) Passage ON/OFF (le OFF sert l'écart par β, pas par T)**
- Signature hors ligne complète (`thm_offTransition_signature`, V66/V162/V165, CONFIRMÉE SOUS CONDITION zéro hors ligne) : écart de hauteur nul, écart de largeur nul (`thm_offTransition_widthGap_zero`), écarts radial et de phase non nuls : le passage OFF avance par β (poussée horizontale), pas par T. Même événement/même premier côté hauteurs (`thm_offMirror_sameHeightEvent_samePrime`), mais ancres et occurrences M^Z distinctes côté membres (`thm_offMirror_canonicalAnchors_distinct`, `..._memberMZOccurrences_distinct`), donc deux grammaires distinctes hors ligne (l. 3351-3353).
- `thm_zeroPassage_null_iff_sameHeight`, `thm_offCriticalLine_existsNullPassage` (le suivant d'un OFF est son miroir, V66/V68), `thm_passage_height_strict_or_sameHeight_radial` (hauteur croît strictement, ou égale et β croît), `thm_offMirror_cannot_consume_primeGap` (le couple OFF ne peut former les extrémités d'un écart de hauteur), `thm_off_zeroSourceGap_and_strictPrimePlace_coexist` (écart source nul ET place première non nulle coexistent).
- Défaut critique : `thm_towerCriticalDefect_eq_zero_iff`, `thm_criticalDefectSum_eq_zero_iff` (ON ⟺ β = 1/2 ⟺ défaut nul, algébrique sans RH) ; `thm_mirrorLogGap_abs_lt_width` + `thm_mirrorLogGap_ne_zero` (capture presque réalisée en 1/T, sans l'être) ; entrelacement strict (`thm_crossContactMinus_lt_contactPlus_of_stage`).
- Critère de passage = ÉQUIVALENT-À-RH : `thm_existsZeroNullityToPrimeDiagonal_iff_noNullPassage` (V188). Ne doit pas servir d'entrée.
- Pas dans le fichier : aucun énoncé reliant le passage ON/OFF à la croissance de la fréquence attendue ; V183 corrige « β détruit l'entrelacement » (faux) en entrelacement strict hors ligne.

**(e) Croissance stricte de la fréquence attendue**
- Briques côté premier : premier de rang strictement croissant (`thm_primeAtRank_strictMono`), `thm_primeAtRank_lt_successor`, écart > 0, ancres canoniques strictement croissantes sur passage (`thm_memberCanonicalAnchors_strict_of_passage`), `thm_T2_order` (sous T2).
- Briques côté hauteur : écart de hauteur d'un passage ≥ 0 (`thm_zeroPassage_heightGap_nonnegative`), strictement positif ⟺ passage non nul (`thm_zeroPassage_nonNull_iff_gapPositive`) ; `TZeroHeightGap.height_lt` (hauteur antérieure strictement inférieure à la postérieure dans un écart de hauteur, V54) ; `thm_towerPrimeGapSpan_gt_iff_height_gt` (la portée croît ⟺ la hauteur croît sur une place) ; `thm_widthRight_lt_widthLeft_of_heightGap_pos` (si la hauteur croît, la cellule de sortie est strictement plus étroite).
- Pas dans le fichier : aucun énoncé de croissance STRICTE de la hauteur à chaque passage sans condition (c'est précisément ce que `ExpectedFrequencyRises` demande). La croissance stricte n'est compilée que comme ≥ 0 sur tout passage et = 0 ⟺ même fibre ; la stricte est équivalente à « passage non nul », donc, uniformément, à RH par `thm_existsZeroNullityToPrimeDiagonal_iff_noNullPassage`.

---

# CONTRADICTIONS / TROUS

1. **Nom promettant plus que le type** : `thm_riemannHypothesis` et `thm_riemannHypothesis_of_sameReconstructedPrime_alone` ne sont pas RH mais POffMirrorSameReconstructedPrime ⟹ RH (docstring « Exactly one scientific premise remains »). Cette prémisse (égalité M^Z du zéro et du miroir) est contredite par `thm_offMirror_memberMZOccurrences_distinct` pour tout zéro hors ligne : satisfaite seulement si aucun zéro hors ligne n'existe (équivalence non compilée, l. 3333-3335). `thm_zeroRadialPosition_half_of_riemannHypothesis` n'est que RH ⟹ centralité.
2. **Aucune RH inconditionnelle** : « Terme RH fermé : 0 » (l. 3363). `Challenge` n'a aucun énoncé RH sans hypothèse ; `comparator_manifest.json` : C7 SANS hypothèse en `families_not_covered`, 17 cibles NOT_REALISED.
3. **Circularité des prémisses** : `thm_riemannHypothesis_of_allUpperOnCriticalLine` a pour prémisse la conséquence de RH par `thm_zeroRadialPosition_half_of_riemannHypothesis` ; `thm_existsZeroNullityToPrimeDiagonal_iff_noNullPassage` est ÉQUIVALENTE À RH par composition : aucun des deux ne peut servir d'entrée.
4. **T1 contre V151** : 14 théorèmes ont T1 dans leur type alors que V151 et `thm_PCanonicalCellFoundCountOne_is_false` disent que T1 est faux en grande hauteur (2π ≤ log(3/2)·T) ; `thm_count_not_determined_by_T_beta_alone` aussi. Le fragment conclut « pas de contradiction » (sous condition). Conséquence : les chaînes T1 ⟹ T2 ⟹ hauteur au successeur (`thm_T1_T2_heightRecoveredAtSuccessorCell`) ne portent pas sur le régime de grande hauteur. Et T1 seul ne force pas T2 (A3).
5. **docstring ≠ type** : `thm_PCanonicalCellFoundCountOne_is_false` (docstring sans condition), `thm_sameHeight_zeroPairHeightGap_eq_zero` (docstring « unconditional »), en-tête de `Certification/Challenge.lean` (déclare C5 non couverte alors qu'elle y est ; C6 marqué LEGACY_DIAGNOSTIC) ; version corrigée `..._v2` de `thm_count_not_determined_by_T_beta_alone` (empan 1 fixé) : la version antérieure est donc à considérer comme corrigée.
6. **Correction V183** : « β détruit l'entrelacement » est FAUX ; hors ligne le miroir s'entrelace strictement dans chaque cellule de la Tour de z. Seul compilé sous PMirrorSameStageLogGap (CONFIRMÉE SOUS CONDITION) : la prémisse « même étage » n'est pas déchargée.
7. **Trou : isolement d'un terme** : aucun théorème ne relie le terme d'une paire hors ligne à ψ(x) − x (l. 3342) ; la formule explicite ne donne que la somme (V124).
8. **Trou : ON/OFF → croissance de la fréquence** : aucun énoncé du lot ne relie directement le passage ON/OFF ni l'écart premier à la croissance stricte de la hauteur attendue ; la seule croissance compilée est « écart ≥ 0 ; > 0 ⟺ passage non nul », équivalente à RH. Aucun énoncé « écarts premiers ⟹ hauteur du zéro suivant » sans T1+T2.
9. **Trou : V59** (grammaire par hauteurs = grammaire par membres ⟺ RH) : un seul théorème (`thm_heightGrammarEvent_is_exact_primePair`) qui ne compile que la correspondance exacte hauteur ↔ paire première, pas l'équivalence avec RH ; V131 : la grammaire par hauteurs « tolère » un zéro hors ligne.
10. **Trou : comptage des zéros** : seul majorant inconditionnel |N(T)| ≤ A·T^(3/2) ; tout RvM est en prémisse (Source/estimation). Pas de formule de comptage forte, donc pas de borne sur l'espacement des hauteurs.
11. **Trou : T2** reste prémisse : PCanonicalSuccession, PT2CountingSuccession, PT2AppliesToOffTransition ne sont jamais déchargées ; PM9aChannelIdentityOnDomain n'est pas prouvée alors que le cas aux entiers l'est (`thm_M9aChannelIdentityOnNaturals_proved`, V121).
12. **Statut de la certification** : 19 énoncés gelés sur 82 ne sont pas cibles de Comparator ; 18 n'ont pas de `#print axioms` (l. 3370) ; le contrôle « 0 sorry / 0 axiome non standard » vient des champs du jsonl, pas d'une exécution de ma part.
13. **Limites du fragment lui-même** : il ne contient pas de conclusion générale (réservée à Fable) ; les 1371 théorèmes INFRA ne touchent aucune Vi ; les noms Challenge/Solution sont dupliqués (2146 lignes, 2064 noms). Pas de résultats d'expériences, pas de réfutation d'expérience : fichier purement d'audit de théorèmes compilés (une seule RÉFUTATION COMPILÉE : `thm_PCanonicalCellFoundCountOne_is_false`).

FICHIERS_LUS: 1/1
