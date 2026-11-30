# Inventaire terminal_7 — 26 fichiers de RHV6Fresh/Terminal (lecture intégrale, lecture seule)

Racine : /opt/zeta24-lean/formalization/RHV6Fresh/RHV6Fresh/Terminal/
Conventions : statut = COMPILÉ / DÉMONTRÉ-DOC / EXPÉRIMENTAL / RÉFUTÉ / OUVERT / ÉQUIVALENT-À-RH (face de la clé, pas une entrée).
Remarque générale sur AXIOME/SORRY : dans les 26 fichiers, un grep sur le code ne trouve aucun `sorry`, `admit` ni `axiom` (les seules occurrences sont des phrases de prose « Aucun sorry »). Ce grep ne prouve rien ; seul le compilateur compte. Je n'ai lancé ni build ni `#print axioms` (lecture seule). Les fichiers qui n'ont AUCUN `#print axioms` : ZetaBoxGeneric, ExactSignalArchitecture, GapSynchronization (signalé fichier par fichier). Statut COMPILÉ ci-dessous = « énoncé écrit sans sorry/axiome dans le code, et annoncé compilé par l'en-tête » (non revérifié).

Ordre : ordre de la liste.

---------------------------------------------------------------------------------------------------
## 1. ZetaBoxGeneric.lean (724 lignes) — namespace RHV6Fresh.ZB
Rôle : boîte à outils générique, sans valeur numérique, pour certifier Re(v·ζ(s)) > 0 sur un segment à partir de deux valeurs ponctuelles de la partie principale d'Euler–Maclaurin ; sert aux certificats de rectangles (comptage de zéros).
Pas de `#print axioms` (génériques). En-tête : « Aucun sorry, aucun axiome ajouté ».
- LEMMES (COMPILÉ) :
  - `main_eq_ez` : la partie principale d'Euler–Maclaurin se réécrit avec e^{−s log n}.
  - `ez_term_rem`, `tail_term_rem`, `main_expand` : développement d'ordre un de la partie principale le long d'une direction unitaire, reste borné par B·δ² (constante `mainRemConst`).
  - `mainRemConst_mono` : la constante de reste est monotone en la partie réelle.
  - `main_interp` : la dérivée s'élimine entre les deux extrémités d'un segment (interpolation, erreur ≤ B α β (α+β)).
  - `re_zeta_pos_of_endpoints` : positivité de Re(vζ) sur tout le segment si min(q_a,q_b) dépasse B·L²/4 + erreur d'Euler–Maclaurin.
  - `efine_le` (borne uniforme de l'erreur EM sur un segment), `norm_le_of_sq_le`, `le_norm_of_sq_le`.
  - `vertical_piece`, `horizontal_piece` : positivité de Re(vζ) sur un morceau de côté vertical/horizontal à partir de deux valeurs aux extrémités.
  - Demi-plans et logarithmes : `log_mul_of_re_pos`, `mul_mem_slitPlane_of_re_pos`, `log_negI_mul`, `log_I_mul` (raccords d'un quart de tour), `I_zpow_eq`, `log_zpow_junction`, `point_junction` (raccord générique entre étiquettes voisines à un quart de tour), `log_split_point`, `slit_point`.
  - `zetaFactor` = (1−s)ζ(s) ; `zetaFactor_differentiableOn`.
  - `vertical_side`, `horizontal_side` : intégrale de la dérivée logarithmique de (1−s)ζ sur un côté découpé = différence de logarithmes aux extrémités, corrigée des raccords (principe de l'argument discrétisé).
- Aucune rigidité, aucune équivalence RH, aucun résultat d'expérience.
- Pertinence pour la demande : indirecte (outil de certification du comptage N(T) ; alimente `low_member_above_15` via les certificats ZB.Cert, voir fichier 21).

---------------------------------------------------------------------------------------------------
## 2. GrammarKinematics.lean (706 lignes)
Rôle : compose la progression grammaticale obligatoire des premiers (EV+1, p_n, écart, classe mod 6, alternance 2,4) avec la cinématique exacte des Tours (T, φ, contacts, pas π/T) sur une chaîne de passages ; montre ce que cette composition laisse à β. (31 `#print axioms`.)
- THÉORÈMES (COMPILÉ, tous inconditionnels, valables pour toute position radiale) :
  - `occurrencePosition_eq`, `phase_eq_line_add_radial`, `occurrencePosition_decomposed` : la position du premier d'occurrence dans sa Tour se découpe en part déterminée par la hauteur (T·log Occ − phase de ligne) et part radiale (T·log r).
  - RIGIDITÉ `phaseIncrement_eq_height_mul_ratio` : la progression continue d'un événement premier p_n→p_{n+1} vaut T·log(p_{n+1}/p_n) : la grammaire seule, portée par la hauteur seule (la hauteur seule multiplie l'écart premier).
  - `raccordShift_eq` (cinématique du raccord = ΔT·log M − Δφ), `heightShift`, `raccordShift_decomposed` (part hauteur + part radiale T_e log r_e − T_l log r_l).
  - `passage_ledger` : sur tout passage (Occ l = p_min e), déplacement de la position de l'occurrence = déplacement au raccord + progression grammaticale. `deltaT_from_ledger` : ΔT·log M se lit exactement sur ce registre (équation, pas une borne : le passage de même hauteur la satisfait). `passage_ledger_radial`.
  - Chaîne : structure `ZeroChain`, `ZeroChain.ofPassages`, `ZeroChain.sourceIndex` (rang +1 à chaque pas), `ZeroChain.occurrence_eq` (l'occurrence parcourt la suite des premiers), `ZeroChain.gapClass6_alternates` (alternance 2,4 des classes d'écart mod 6, premiers > 3).
  - `chain_ledger` (registre cumulé), `chain_grammar_sum`.
  - `grammar_kinematics_abel` : Σ T_j·log(p_{j+1}/p_j) + Σ (T_{j+1}−T_j)·log p_{j+1} = T_m log p_m − T_0 log p_0 : la composition hauteur × progression première télescope, β n'y entre pas.
  - `chain_raccordShift_eq` : les termes radiaux télescopent ; seules les deux extrémités portent la position radiale.
  - §4 : `goodMod6_two_step_ge_six`, `primeAtRank_two_step_ge_six` (p_{n+2} ≥ p_n+6 si p_n>3), `primeGapLogRatio_two_step_ge` (log(p_{n+2}/p_n) ≥ log(1+6/p_n)), `chain_two_step_floor` (deux progressions consécutives, hauteur non reculée : ≥ T_j·log(1+6/p_j), trois fois le plancher d'un pas).
  - §5 : `diagonal_radial_from_ledger`, `arrival_onLine_iff_ledger_height_determined` : sur un pas parti de la ligne, T_l·log r_l = écart entre déplacement réalisé de la position de l'occurrence et la part hauteur+grammaire ; arrivée en ligne ⟺ cet écart est nul (équivalence, aucun côté dérivé).
  - `required_eq_realised` : déplacement requis = déplacement réalisé, sur tout passage et toute position radiale (identité qui ne sépare pas les β).
  - §6 : `grammar_step_regime_blind` (l'événement imposé Occ l = p_min e est le même pour passage vertical ou horizontal : la grammaire est aveugle au régime). `sameHeight_phase_lt` (à même hauteur, β plus grand ⟹ phase plus petite). `horizontal_heightShift_zero`, `horizontal_raccordShift` (passage de même hauteur : le raccord est une pure rotation de phase φ_e − φ_l, translation rigide de la grille), `horizontal_ledger`, `horizontal_ledger_exceeds_grammar` (paire de même hauteur avec β_e<β_l : la position de l'occurrence avance strictement plus que T·log(p_{n+1}/p_n)), `onLine_pair_ledger`, `off_pair_vs_onLine_pair`, `horizontal_two_step_single_height` (autour d'un pas de même hauteur, les deux événements premiers sont pesés à une seule hauteur T_j ; plancher T_j·log(1+6/p_j) conservé).
  - §7 : `transitionExcess` ; `transitionExcess_eq` (excès = part hauteur + part radiale) ; `transitionExcess_onLine` (en ligne→en ligne : excès = part de hauteur H) ; `transitionExcess_diagonal_lt` (départ en ligne, arrivée β<1/2 : excès < H, du déficit T_l log r_l) ; `transitionExcess_horizontal` (même hauteur : H=0, excès = chute de phase > 0) ; `transition_kinematics_by_configuration` (une même transition grammaticale donne trois cinématiques selon la configuration) ; `chain_transitionExcess_sum` (positions radiales intérieures disparaissent) ; `first_off_configuration_two_transitions` (départ ON, diagonale vers β_1<1/2, puis même hauteur : somme des deux excès = H(0,1) − T_2 log r_2, et > H(0,1) si β_2>1/2 : la seconde transition rembourse le déficit de la première) ; `first_off_configuration_alternation_floor` (déplacement total > H(0,1)+T_0 log(1+6/p_n) si arrivée au-dessus de la ligne, hauteurs non reculées, p_n>3) ; `chain_from_line_radial_content` (sur toute chaîne partie de la ligne, Σ excès − Σ H = −T_m log r_m, quelle que soit la longueur).
- NO-GO / bornes (DÉMONTRÉ-DOC dans l'en-tête) : la composition est une identité vraie pour toute position radiale ; elle ne donne AUCUNE borne inférieure sur ΔT (le passage de même hauteur la satisfait) ; elle ne fixe β qu'à travers la position de l'occurrence dans sa Tour, que rien dans les bases ne fixe. Tient mot pour mot dans le monde témoin.
- Pertinence : (b) fortement, (d) fortement.

---------------------------------------------------------------------------------------------------
## 3. SpectralUniqueness.lean (546 lignes)
Rôle : la décomposition spectrale exacte du reste arithmétique est unique : la somme infinie détermine chaque (β, T, multiplicité). (15 `#print axioms`.)
- THÉORÈMES (COMPILÉ) :
  - `isClosed_range_of_locallyFinite`.
  - `mellin_vanish` : si Σ a_i x^{s_i}=0 pour tout x>1, alors Σ a_i/(z−s_i)=0 pour Re z>1 (Mellin terme à terme).
  - RIGIDITÉ `cpow_series_fibre_sum_zero` : pour exposants complexes s_i (localement finis, Re ≤ 1) et coefficients absolument sommables, si Σ a_i x^{s_i}=0 pour TOUT x>1, alors en chaque point p la somme des coefficients portés par p est nulle (prolongement analytique + lecture du pôle).
  - RIGIDITÉ `cpow_series_unique` : exposants distincts ⟹ tous les coefficients nuls.
  - RIGIDITÉ `spectral_weights_unique` : des poids sur les zéros non triviaux de contribution nulle pour tout x>1 sont nuls ; aucune modification finie ou infinie des multiplicités ne conserve la somme.
  - `explicitIndex_locallyFinite`, `explicitIndex_re_le_one`, `multiplicity_weight_summable`, `summable_profiles`.
  - `channel_eq_arithmetic` : le canal des zéros = fonction du seul côté arithmétique (somme lissée de von Mangoldt moins fond).
  - `SpectralRepresentation` (structure) et `trueRepresentation`. Dans toute représentation : `fibre_balance`, `contains_member` (tout zéro figure avec sa multiplicité), `no_intruder` (un point non zéro porte le poids 0), `recovers_member` (β, T, multiplicité de chaque membre retrouvés), `off_identity_not_erased` (l'identité d'un hors-ligne n'est pas effacée), `riemannHypothesis_of_onLine`.
  - ÉQUIVALENT-À-RH `riemannHypothesis_iff_onLine_representation` : RH ⟺ le canal admet une représentation dont tous les exposants de poids non nul sont en ligne (caractérisation, pas prémisse).
- Bornes (DÉMONTRÉ-DOC) : l'unicité retrouve les zéros tels qu'ils sont, pour toute famille d'exposants ; elle ne dit pas que les parties réelles valent 1/2.
- ATTENTION (c) : l'unicité utilise l'identité sur le CONTINUUM x>1 (transformée de Mellin) ; elle n'est pas un énoncé sur des écarts discrets entre premiers.
- Pertinence : (c) en tant que borne de ce qu'on a (continuum), pas de ce qui manque (discret).

---------------------------------------------------------------------------------------------------
## 4. ExactSignalArchitecture.lean (486 lignes)
Rôle : architecture du signal exact x^ρ/ρ (audit radial total) ; trois représentations de types distincts (exact E, rééchelonné R, mode unité U) et leurs conversions ; forme polaire, courant exact, interférences. Aucun `#print axioms` dans ce fichier.
- COMPILÉ (annoncé, axiomes standard) :
  - `exact_eq_unit`, `rescaled_eq_unit`, `unit_eq_coeff_mul_rescaled`, `rescaled_eq_exact`, `unitMode_eval_eq_complexMode`, `zeroTerm_eq_exactSignal` (le terme x^ρ/ρ de la formule explicite est le signal exact en t=log x).
  - `zeroCoeff_polar`, `exactSignal_polar` (E(t) = e^{βt}/‖ρ‖ · e^{i(Tt − arctan(T/β))}), `exactSignal_norm`, `exactSignal_re/im`.
  - `exactCurrent_eq` (J = T e^{2βt}/(β²+T²)), `exactCurrent_eq_scaled_reduced` (multiple réel positif du courant unitaire).
  - RIGIDITÉ `exactCurrentRatio_two_points_iff` : rapport des courants exacts égal en deux abscisses distinctes ⟺ même β.
  - `exact_current_transport_iff_radialFactor` : départ ON ; rapport des courants exacts arrivée/départ égal en deux abscisses ⟺ radialFactor l = 1 (arrivée ON).
  - `conj_mul_exactSignal`, `exactCross_eq`, `exactCross_symm_eq`, `exact_interference_normSq` (interférence exacte de deux Tours), `exactCollectiveCurrent_eq_sum`, `exactCross_eq_rotated_unit` (passage exact→unitaire = rotation complexe par arg ρ_1, pas un facteur réel).
  - Paire miroir : `exact_mirror_cross_eq` (W₁₂ = T e^t/‖ρ₁‖² pour β₁+β₂=1, même hauteur), `exact_mirror_cross_symm_eq`, `exactCurrent_onLine`, `exact_mirror_cross_lt_double` (partie croisée symétrique exacte STRICTEMENT inférieure à celle du double ON dès d≠0 et T²>3/4 ; écart d'ordre d², « détecteur, pas contrainte »).
  - RIGIDITÉ `exact_contacts_determine_parameters` : deux vrais zéros de mêmes contacts consécutifs C_k, C_{k+1} ont même (β, T) (inversion T=π/log(C_{k+1}/C_k)).
  - `unitMode_im_zero_at` (les annulations de Im U sont en kπ/T, indépendantes de β : le mode unité perd la phase θ=arctan(T/β) que porte 1/ρ).
  - `exactSignal_eval_zero`, `unitMode_eval_zero`, `exactSignal_ne_unitMode_at_zero`, `zeroTerm_ne_unitMode` (régression : suppression silencieuse de 1/ρ détectée sur tout vrai zéro).
- CORRECTION (DÉMONTRÉ-DOC) : l'énoncé unitaire `mirror_cross_current_blind` (partie croisée 2T pour toute d) est vrai pour modes unitaires, mais son interprétation « la partie croisée ne lit pas d » est FAUSSE pour le signal exact.
- Aucune identité n'impose β=1/2 : détecteurs/caractérisations.
- Pertinence : (d) (détecteurs ON/OFF par courant/contacts), (c) (contacts discrets C_k, C_{k+1} déterminent (β,T) : identifiabilité depuis DEUX contacts, pas depuis des écarts premiers).

---------------------------------------------------------------------------------------------------
## 5. ChangePredictor.lean (449 lignes) — E141 à E145
Rôle : le résidu de changement D = X_réel − X_ligne = −T·log r comme détecteur unique de la rupture de régime, et ce qu'un « prédicteur » arithmétique exact devrait satisfaire. (19 `#print axioms`.) Aucun énoncé ne pose de membre hors ligne ni `PNoRegimeChange`.
- COMPILÉ :
  - `changeResidueAt`, `changeResidue`, `changeResidueAt_eq_zero_iff`/`_neg_iff`/`_pos_iff` (D=0 ⟺ β=1/2 ; D<0 ⟺ β<1/2 ; D>0 ⟺ β>1/2).
  - `changeResidueAt_window` : −1/(2T) < D < 1/T dans la bande (une prédiction ne sélectionne que si plus fine).
  - `changeResidue_eq_position_sub` (le terme premier disparaît : D ne dépend pas de q), `changeResidue_eq_radial` (D = −T log r).
  - `change_detector` : toutes les représentations du changement (position radiale, phase, facteur radial, contacts, position de l'occurrence) ⟺ D=0 ; le signe de D donne le côté.
  - `changeResidue_ledger`, `engaged_changeResidue_from_ledger` (D_l−D_e = ΔΠ − H − T_e log(p_{n+1}/p_n)).
  - `passage_change_detector` : sur un passage vertical parti de la ligne D ≤ 0, et D=0 ⟺ aucun passage horizontal ne part de l'arrivée.
  - `predictor_exists` : il existe un prédicteur exact (fonction de la hauteur de départ et du rang) : « la signature ne fait pas une prédiction, il faut une formule ».
  - `predictor_closes`, `engaged_persists_of_predictor` : exactitude + valeur nulle dans l'état engagé ⟹ seule la hauteur évolue, puis persistance à l'infini (les deux propriétés sont HYPOTHÈSES).
  - ÉQUIVALENCE `predictor_pair_iff_heightOnly` : ∃ prédicteur exact et nul dans l'état engagé ⟺ loi « seule la hauteur évolue sur un passage vertical parti de la ligne » (réinjecte la cible).
  - `changeResidue_enclosed_by_remainder_growth` : une borne C·x^θ du reste (θ<1) encadre D sans lire aucun zéro.
  - `changeResidue_zero_of_remainder_sqrt_growth` ; ÉQUIVALENT-À-RH `changeResidue_vanishes_iff_remainder_sqrt_growth` (D=0 sur tout membre ⟺ reste ≤ C√x).
  - Contrôles : `engagedBreakWorld_change_detected`, `regimeWitness_change_detected` (le détecteur se déclenche sur les mondes témoins).
  - §4 « bit de changement » : `lineValue_zero_of_onLine`, `change_bit_iff_race` (sur un passage vertical, D=0 ⟺ aucun membre hors ligne n'est atteint avant que la fonction réelle sur la ligne ne s'annule), `arrival_before_sign_change` (un changement de signe de la fonction réelle entre t_1<t_2 au-dessus du départ force l'arrivée avant t_2).
- Statuts : prémisses ouvertes = l'évaluation à zéro du prédicteur (non dérivée) ; §4 « avis de l'auteur (2026-10-01) : cette démarche n'est pas confirmée ; le verrou est dans la flèche entre deux événements (Terminal/CanonicalTransition.lean) » : OUVERT.
- Pertinence : (d) (D détecte OFF), (e) (D ≤ 0 sur vertical ; D=0 ⟺ plus de horizontal), `arrival_before_sign_change` = borne d'échéance de l'arrivée par la fonction réelle sur la ligne sans lire l'arrivée.

---------------------------------------------------------------------------------------------------
## 6. EngagedNoTranslation.lean (376 lignes)
Rôle : réalignement de l'auteur (2026-10-04) : un membre n'a que β et T ; sur un pas parti de l'état engagé la hauteur avance (enroulement), un β différent est une translation rigide de toute la grille d'arrivée par un facteur λ. Flèche à certifier : enroulement + captivité au raccord + succession EV+1 ⟹ λ=1. (17 `#print axioms`.)
- COMPILÉ :
  - `grid_translation_readings` : facteur radial = 1 ⟺ ON ⟺ tout réel est à sa position de ligne ⟺ tout contact est celui de la Tour de ligne à même hauteur.
  - `lineContact_strictAnti_height` : à indice k ≥ 1 fixé, les contacts de ligne décroissent strictement avec la hauteur.
  - `WindingNested e l` (définition : contacts de l d'indice k≥1 strictement en deçà de ceux de e). `windingNested_iff_translation_bound` (départ ON : emboîtement ⟺ borne de translation indice par indice : l'emboîtement n'est pas indépendant de la translation, il la borne). `windingNested_of_onLine` (deux ON emboîtés dès que la hauteur avance). `translation_of_not_nested`. `windingNested_index_of_depth`.
  - `engaged_step_combined` : pas parti de la ligne, hauteur avance, T_l ≥ 2 : ensemble succession (rang+1, premier de référence plus grand), hauteur qui avance STRICTEMENT, β_l ≤ 1/2, pas contracté, captivité énergétique au raccord (LocalCaptivity), λ ≥ 1, contact = contact de ligne × λ, position = ligne + résidu constant, contacts = annulations de Im zeroTerm.
  - `engaged_nested_translation_window` : 1 ≤ λ et λ·C_k^{ligne}(T_l) < C_k^{ligne}(T_e) (l'emboîtement enferme la translation, ne l'annule pas).
  - ÉQUIVALENCE `conservation_iff_nested_and_noTranslation` : la loi locale de conservation (départ ON, T_l ≥ 2 ⟹ arrivée ON) ⟺ (a) emboîtement sur tout pas engagé ∧ (b) succession + captivité + emboîtement ⟹ grille non translatée. (a) et (b) portent ensemble la loi.
  - §5 : `contact_gt_one` (plancher commun 1 de toutes les Tours), `windingNested_trans`, `tower_room_two_sided`, `translation_room_two_sided` (fenêtre de translation bornée des deux côtés, SOUS hypothèses d'emboîtements successifs), `no_translation_iff_next_winds` (le pas suivant est strictement contracté ⟺ la grille de l devient non translatée : équivalence dont aucun côté n'est dérivé), `next_winding_forces_no_translation` (deux contractions successives ⟹ grille non translatée), `sameHeight_successor_translates_inward` (une Tour de même hauteur prend sa place par translation, tous contacts en deçà, SANS enroulement : pas identique ; l'emboîtement des contacts seul ne porte pas l'obligation d'enroulement, c'est la contraction du pas).
  - ÉQUIVALENT-À-RH `winding_to_infinity_iff_riemannHypothesis` : « à tout pas de la moitié supérieure le pas de la Tour d'arrivée est strictement contracté » ⟺ RH.
- Statuts : l'enroulement de la Tour suivante est HYPOTHÈSE en §5 (jamais conclusion) ; flèche OUVERTE à démontrer : contraction acquise au pas n ⟹ contraction au pas n+1 (`experiments/contraction_transmission_probe/`, but ouvert, EXIT=1).
- Pertinence : (e) cœur : « croissance stricte de la hauteur à chaque passage » = pas contracté strictement = ÉQUIVALENT-À-RH sur tous les passages (`winding_to_infinity_iff_riemannHypothesis`) ; donc ne peut pas être une entrée ; (d) le OFF translate la grille (β), n'avance pas en T.

---------------------------------------------------------------------------------------------------
## 7. LocalGlobalGapMatrix.lean (358 lignes) — E336
Rôle : matrice locale–globale des écarts premiers, identité distributionnelle signée, transitions, identifiabilité par échantillonnage. Importé mais PAS composé dans la chaîne (dit l'en-tête). (10 `#print axioms`.)
- COMPILÉ :
  - §1 : `normalized_atom_signed` (poids atome Λ(n)/√n positif, facteur négatif : atome du signal normalisé = −½Λ(n)/√n), `normalized_atom_pairing`, `normalizationFactor_div_log`, `integral_log_transport` (jacobien e^u), `normalized_background_pairing` (fond : densité −½e^{u/2}), `normalized_mode_pairing` (chaque paire conjuguée = mode e^{(β−1/2)u}cos(Tu)), `normalized_modes_pairing` (somme finie linéaire).
  - §2 : `gap_matrix_identity` : sur un écart premier [p,q], D_n = S_{n,N} + R_{n,N} (D_n = 1+Σ internes−ΔF ; S = Σ colonnes d_{j,n} = intégrales des densités sur ce même écart ; R complément).
  - §3 : `cellModulation_add` (colonnes additives sur écarts consécutifs, toute position radiale), `window_telescope_correction/column/complement`, `transitions_no_constraint_beyond_telescoping` : les équations de transition sont conséquences linéaires des équations d'écart ; elles ne fixent rien de (β,T).
  - §4 RIGIDITÉ/NO-GO d'identifiabilité : `alias_mode_samples` : échantillonné sur une grille uniforme de pas h en u, le mode de fréquence T et celui de fréquence T+2πk/h ont les MÊMES échantillons à une phase constante près, pour toute amplitude e^{(β−1/2)u} (cause de l'échec de la poursuite directe sur les D_n, E334-C v1). `resolution_of_gap_bound`, `halfTurns_lt_one_of_gap_bound` : T < π p/(q−p) ⟹ T·log(q/p) < π (moins d'un demi-tour sur l'écart, aucun repliement) ; π p/(q−p) = T_req d'E334.
  - §5 : `smoothedPrimitive_hasDerivAt` (lissé→brut), `raw_to_counting_density` (brut→J), `smoothedPrimitive_eq_normalizedSmoothed`.
- OUVERT / NOMMÉ NON DÉMONTRÉ : `CountingExplicitFormula` (formule explicite du canal J) ; le transport de la SOMME entière d'un canal à l'autre n'est pas écrit (convergence lissée ne se dérive pas terme à terme) ; le complément n'est jamais supposé petit.
- Portée : aucune contrainte sur β ; « les mêmes modes sans réajustement reproduisent chaque écart et chaque transition » est vrai par construction pour tout mode à paramètres fixés ; la contrainte ne porte que sur le complément.
- Pertinence : (c) FORTE : indique explicitement la condition sans repliement T < π p/(q−p) pour lire un mode sur un écart premier et le repliement T→T+2πk/h qui empêche l'identifiabilité par échantillons discrets. (b) : colonne = intégrale de densité sur l'écart.

---------------------------------------------------------------------------------------------------
## 8. GrammarDwellDecomposition.lean (331 lignes)
Rôle : décomposition combinatoire des séjours internes de la grammaire mod 6 (états 1/5) : modèle abstrait s : ℕ → Bool. Archétype B. (17 `#print axioms`.) Importe seulement Mathlib.
- COMPILÉ (identités de comptage, aucune hypothèse) :
  - `orientation_telescopes` : N15−N51 = 1[s0=1]−1[s_n=1], `orientation_abs_le_one` (|N15−N51| ≤ 1).
  - `occ1_eq`, `occ5_eq` (N1• = N11+N15 ; N5• = N55+N51), `n11_eq`, `n55_eq`, `dwell_decomposition`.
  - `dwell_balance_eq_occupancy_minus_orientation` : N11−N55 = (N1•−N5•) − (N15−N51). `dwell_balance_iff_occupancy` : |D−(N1•−N5•)| ≤ 1. `dwell_abs_le_of_occupancy`, `occupancy_abs_le_of_dwell`.
  - Canaux pondérés (poids w quelconques) : `weighted_occ1_eq`, `weighted_occ5_eq`, `weighted_dwell_balance`, `weighted_character_channel`, `weighted_orientation_eq_abel` (forme d'Abel du canal orienté), `G4.weighted_orientation_identity`, `G4.weighted_orientation_variation_bound`, `weighted_orientation_abs_le` (|G15−G51| ≤ (|w0|+|w_{n−1}|+Σ|Δw|)/2 : variation totale des poids).
- Portée : quasi-compensation des séjours internes ⟺ (à 1 près) quasi-égalité des occupations des deux états, c.-à-d. sur les premiers équirépartition mod 6 classes 1 et 5. L'équirépartition ASYMPTOTIQUE (Dirichlet) n'est PAS démontrée ici ; une borne uniforme sur N1•−N5• est fausse en général (biais de Chebyshev). Identité de comptage, pas une loi sur les zéros.
- Pertinence : faible ; (b)/(c) seulement comme outil combinatoire de lecture de la grammaire mod 6 sur des écarts discrets.

---------------------------------------------------------------------------------------------------
## 9. OscillationResultant.lean (295 lignes) — E330, E331
Rôle : résultante oscillatoire d'une famille finie de zéros Q_s(u) = Σ e^{(β−1/2)u}e^{iTu} (pondérée) ou Σ e^{iTu} (unité, zéros en ligne) et canal de comptage. (5 `#print axioms`.) `hF` = primitives locales de e^w/w prises comme hypothèse explicite (Ei absent de Mathlib).
- COMPILÉ :
  - `unitResultant`, `weightedResultant`, `…_re`, `resultant_amplitude_phase`, `…_insert` (passage de N à N+1 oscillations), `weightedResultant_eq_unit` (sur la ligne pondérée = unité : caractérisation, pas loi), `norm_unitResultant_le` (≤ card s), `norm_weightedResultant_le`, `unitResultant_hasDerivAt`.
  - §2 `counting_density_sum_eq` (Σ densités de modulation du canal de comptage = −2/(√x log x)·Re Q_s(log x), toute position radiale), `counting_density_sum_eq_unit`.
  - §3 `countingSum_hasDerivAt`, `countingSum_eq_resultant_integral` (égalité centrale E330 : S(b)=S(a)+∫ −2/(√t log t)·Re Q_s(log t) dt), `countingSum_eq_unit_resultant_integral`.
  - §4 `countingSum_insert`, `complement_insert` (ajouter un zéro retire exactement sa contribution du complément ; aucune borne : l'ajout peut augmenter localement le complément).
  - §5 `normSq_unitResultant`, `normSq_unitResultant_split` (‖Q‖² = card + Σ_{i≠j} cos((T_i−T_j)u), tout ensemble de fréquences), `norm_weightedResultant_singleton`, `mode_weight_nondecreasing_iff` (poids d'un mode non décroissant entre deux fenêtres ⟺ β ≥ 1/2 : caractérisation, aucune loi).
- RÉTRACTÉ (correction 2026-10-18, E332–E333, CountingFieldArchitecture) : les lectures d'E330/E331 qui plaçaient des contacts du canal π par zéro (seuils 2^m de Möbius) sont retirées ; le canal π n'est exact que par Möbius sur la SOMME ; les contributions individuelles se lisent dans le canal J, sur les mêmes écarts premiers que la somme (E332). Niveaux : résultante unité = niveau 1, pondérée = niveau 2, densité de comptage = niveau 3 (facteur −2/(√x log x)) ; aucun n'est l'amplitude d'un autre. Fréquences T_j intrinsèques en u=log x ; en x la fréquence locale est T/(2πx).
- OUVERT : aucun énoncé ne relie la somme sur TOUS les zéros au comptage des premiers (`CountingExplicitFormula` démontrée nulle part) ni ne borne le complément.
- Pertinence : (e)/(a) marginale : les fréquences T_j sont des paramètres propres ; (b) : poids e^{(β−1/2)u} est la SEULE place où β entre dans la résultante.

---------------------------------------------------------------------------------------------------
## 10. RemainderExponent.lean (277 lignes) — E153
Rôle : encadrer l'exposant de croissance θ* du reste lissé ψ-fond depuis les seuls premiers ; correction de portée d'E152 (route Λ → reste lissé → θ → β → D ; Li n'y figure pas). (16 `#print axioms`.)
- COMPILÉ :
  - `smoothedVonMangoldtSum_norm_le_psi` (Λ ≥ 0), `trivialZeroResidueTerm_norm_le`, `summable_one_div_succ_sq`, `trivialZeroSum_norm_le`.
  - `smoothedRemainder_linear_growth` : ‖A(x)‖ ≤ C·x (exposant 1, Chebyshev + Λ≥0 + fond).
  - `radial_strip_from_primes` (bande fermée 0 ≤ β ≤ 1), `radial_transport_le_one_from_primes` (|β_l−β_e| ≤ 1).
  - `remainderExponents`, `remainderExponent` (θ* = inf des exposants admissibles), `remainderExponent_mem_bracket` (1/2 ≤ θ* ≤ 1 sans condition), `remainderExponents_mono`.
  - ÉQUIVALENT-À-RH `riemannHypothesis_iff_remainderExponent_eq_half` : RH ⟺ θ*=1/2.
  - Anti-compensation : `mirror_pair_exponent_le`, `mirror_pair_exponent_le_remainderExponent` (sous borne d'exposant θ, max(β,1−β) ≤ θ ; raison : lecture du pôle Mellin exposant par exposant, `cpow_series_growth_fibre_zero` ; l'inégalité du paquet nu x^β+x^{1−β} ≥ 2√x n'est PAS l'argument d'anti-compensation).
  - Audit de la positivité : `shiftedWorld_weight_ge` (poids du monde témoin Λ(n)(n^δ+n^{−δ}) ≥ 2Λ(n)), `shiftedWorld_weight_eq_iff` (égal à 2Λ(n) ⟺ δ=0) : la positivité est vraie dans tout monde témoin, donc ne peut pas porter θ*=1/2 ; seule la taille exacte du poids sépare.
- Bornes : l'extrémité obtenue (β ∈ [0,1]) est plus faible que la bande ouverte connue ; Λ≥0 ne donne que l'exposant 1 ; θ*<1 NON dérivé (OUVERT).
- Pertinence : (b)/(c) : le reste est défini par les seuls premiers ; mais borne de croissance = continuum.

---------------------------------------------------------------------------------------------------
## 11. TranslationVsProgression.lean (256 lignes)
Rôle : translation de phase (β) contre progression de Tour à T fixé ; plan TDD 2026-09-28. (3 `#print axioms`.)
- RÉFUTÉ : la prémisse (B) de l'auteur « un événement grammatical est une progression de Tour (≥1 anneau), jamais une translation » est RÉFUTÉE par E111 §B (expérimental, 300 zéros ON d'Odlyzko : l'événement Occ(z)→p_min(z) tombe dans le MÊME anneau de la Tour propre — Prog=0 — dans 88/300 cas). Ce fichier ne la pose pas.
- COMPILÉ :
  - `mirror_phase_gap_eq_arctan` (φ_z−φ_{z*} = arctan(T(1−2β)/(β(1−β)+T²))), `mirror_phase_gap_lt` (sous β<1/2 : 0 < gap < (1−2β)/T), `mirror_translation_lt` (écart de position entre membre miroir et z, à toute référence q, strictement entre 0 et (1−2β)/(πT) anneau), `mirror_translation_lt_inv_pi_height`.
  - `progression` (nombre de frontières d'anneau franchies par l'arête Occ→p_min sur la grille propre), `pivotCoordinate_mono`, `progression_nonneg`, `secondTower_reads_iff_progression_pos`.
  - `mirror_pivot_decomposition_of_consecutive` (sous consécutivité stricte : pas de coordonnée = progression + δk, δk∈{0,1}, porté entièrement par la grille commune à même hauteur, jamais par β), `mirror_pivot_mono_of_consecutive`.
  - `off_consecutive_translation_signature` (signature (D) : sous consécutivité stricte et β<1/2 : rang +1, hauteur identique, horloge des hauteurs identique, portée première identique, accroissement de phase identique sur tout intervalle, translation < (1−2β)/(πT), coordonnée de pivot du miroir ≥ celle de z).
- NO-GO (DÉMONTRÉ-DOC §5) : (2) une prémisse interdisant la « translation sous un anneau » interdit T_E=T_L (car T_E=T_L ⟹ translation <1/(πT) est un théorème) : elle EST `PHeightProgression` (ReverseEngineeredClosure.lean), ÉQUIVALENT-À-RH. (3) tout observable de la géométrie des anneaux à T fixé coïncide sur la paire miroir ; les seuls objets β-visibles restants sont β, l'étiquette n, et l'amplitude ‖zeroTerm‖ = q^β/‖ρ‖. `RH_FOUND=FALSE`.
- Pertinence : (d) FORTE : à T fixé la paire OFF (miroir) ne diffère des ON que par β/translation sous 1/(πT) anneau ; le OFF sert l'écart par β et non par T.

---------------------------------------------------------------------------------------------------
## 12. RayCapture.lean (250 lignes)
Rôle : capture des rayons : superposition (miroir posé sur le rayon du zéro) contre entrelacement ; profondeur d'insertion D(z) = (φ−φ*)/π. (9 `#print axioms`.)
- COMPILÉ :
  - `insertionDepth`, `insertionDepth_eq`, `contactMinusAt_eq_exp`.
  - R1 : `mirror_contact_eq_depth` (C_k(z*) = C_k(z)·exp(−πD/T) pour tout k), `mirror_relative_position` (position relative du rayon miroir dans la cellule [C_{k−1}(z),C_k(z)] en échelle log = 1−D).
  - R2 : `insertionDepth_pos_iff` (D>0 ⟺ β<1/2), `insertionDepth_eq_zero_iff` (D=0 ⟺ β=1/2), `abs_insertionDepth_lt_half` (|D|<1/2 toujours).
  - R3 : `RaySuperposed`, `RayStrictlyInterlaced`, `rayStrictlyInterlaced_iff` (⟺ D≠0), `raySuperposed_iff` (⟺ D=0), `superposed_xor_strictlyInterlaced` (dichotomie exclusive, rayon par rayon), `strictlyInterlaced_uniform`.
  - R4 `insertionDepth_le` : côté inférieur (β ≤ 1/2) : 0 ≤ D ≤ (1−2β)/(πT) : presque-capture, le défaut décroît comme 1/T mais ne s'annule jamais hors ligne (E123 : positions 0,98–0,9999, EXPÉRIMENTAL).
  - R5 `capture_of_onLine` : la capture vaut sans condition pour tout zéro de la ligne.
- Annonce (en-tête) non présente comme théorème dans ce fichier : « R5 : l'échelle des prémisses — PNoNullPassage, exclusion horizontale, superposition, absence d'entrelacement strict, profondeur nulle — toutes équivalentes à RH (TFAE) ; la capture entraîne la verticalité pure ». Seul `capture_of_onLine` figure ici (voir CONTRADICTIONS/TROUS).
- Verdict honnête (DÉMONTRÉ-DOC) : la capture est la bonne loi d'exclusion ET elle est, zéro par zéro, β=1/2 ; universelle, elle est RH ; aucune partie n'en est déchargée par la géométrie des Tours. (ÉQUIVALENT-À-RH.)
- Pertinence : (d) : D>0 ⟺ OFF bas, taille <1/2, ≤ (1−2β)/(πT).

---------------------------------------------------------------------------------------------------
## 13. GrammarTailBound.lean (233 lignes)
Rôle : borne du complément infini (zéros au-dessus de l'arrivée) sous l'opérateur grammatical 𝓛_G. Inventaire : AUCUNE borne uniforme en la translation du signal des zéros au-dessus d'une hauteur H n'est démontrée. (3 `#print axioms`.)
- COMPILÉ :
  - `tailSignal`, `headSignal`, `signal_eq_head_add_tail` (découpage exact tête/queue, tout H, tout u>0).
  - `tailSignal_norm_le_linear` : ‖queue(u)‖ ≤ budget(H)·e^{u/2} (exposant 1, toute position radiale).
  - `tailSignal_norm_le_of_following_onLine`, ÉQUIVALENT-À-RH-local `tailSignal_bounded_iff` : queue bornée uniformément en u ⟺ tout zéro au-dessus de H est en ligne (aucun côté dérivé).
  - `headSignal_norm_le_of_onLine` (tête bornée dès que tout zéro de hauteur ≤ H est ON).
  - `filter_norm_eq_one`, `windowProjection_norm_le_of_bound`, `tail_projection_norm_le`, `tail_projection_uniform_of_following_onLine`, `classWeightedCurvatureC_norm_le_of_translates`.
  - `grammarTail`, `grammarTail_norm_le_linear` (borne exposant 1, croissance e^{a/2} avec la translation), `grammarTail_uniform_of_following_onLine` (uniforme sous la seule hypothèse « tout zéro au-dessus de H en ligne »), `grammarTail_linear_envelope_unbounded` (l'enveloppe d'exposant 1 n'est bornée par aucune constante).
- Portée (DÉMONTRÉ-DOC) : la borne démontrée du complément infini a l'exposant 1 = la croissance maximale que la paire de l'arrivée elle-même peut avoir (e^{(1/2−β)a} ≤ e^{a/2}) ; elle ne sépare rien. La borne uniforme qui fermerait `grammar_operator_two_lemma_closes` équivaut au niveau du signal à « tout zéro au-dessus de la hauteur de coupure est en ligne » : OUVERT.
- Pertinence : (a) : sous ON de tout ce qui est ≤ H (historique ON), la tête est bornée ; la queue au-dessus n'est contrôlée qu'à l'exposant 1 ; (e) : lien avec le blocage.

---------------------------------------------------------------------------------------------------
## 14. InverseReading.lean (215 lignes)
Rôle : la lecture inverse : le résidu arithmétique R_arith comme objet autonome (zéros → ψ lu dans l'autre sens). (10 `#print axioms`.) Inconditionnel.
- COMPILÉ :
  - `exactRemainder_arithmetic_only` : R_arith(N) = ψ(N) − fond ; aucun zéro non trivial, aucune position radiale.
  - `psi_floor`, `exactRemainder_floor`.
  - `zeroChannelPrimitive`, `spectralRemainder`, `smoothedZeroPrimitive_eq_background_add_zeros`, PONT `arithmetic_eq_spectral` (R_arith = R_spectral pour N ≥ 2), `arithmetic_eq_spectral_real`, `zeroChannelPrimitive_split`, `spectralRemainder_eq_packet_add_complement`.
  - `remainderBetween` ΔR(a,b) entre deux événements arithmétiques : `psi_sub_eq_sum_vonMangoldt`, `remainderBetween_arithmetic` (ΔR = Σ_{a<n≤b}Λ(n) − avance du fond ; aucune position radiale), `remainderBetween_eq_spectral` (= Z(b)−Z(a)), `remainderBetween_chain`.
  - `remainderBetween_eq_packet_add_complement` (ΔR = L_P + C_{¬P}, toute partie P), `complementBetween_forced` (C_{¬P} = ΔR − L_P).
  - `off_inverse_reading` : pour un zéro hors ligne z, il existe un passage p à sa hauteur (même hauteur aux deux bouts), un raccord grammatical G, deux premiers consécutifs (occurrence de la Tour de sortie < M = premier partagé), et ΔR(a,M) lu côté arithmétique, côté spectral, puis découpé en paquet de hauteur (contenant z et son miroir DISTINCT) et complément.
- Pertinence : (b)/(c) FORTE : c'est le seul énoncé compilé ici qui relie DEUX premiers consécutifs (écart discret) à l'identité du paquet de hauteur (z et son miroir) : ΔR(a,b) = paquet de hauteur + complément ; mais le complément n'est pas borné (voir GrammarTailBound) ; (d) : le paquet de hauteur contient z et son miroir distinct dans la fibre de même hauteur.

---------------------------------------------------------------------------------------------------
## 15. ClosureRoutes.lean (209 lignes) — E152
Rôle : routes de fermeture : transport vertical W (hauteurs, phases), transport radial D (positions radiales), pont arithmétique du reste lissé vers D. (12 `#print axioms`.) Aucune prémisse.
- COMPILÉ :
  - `vertical_transport_eq` (la position d'un même q passe de la Tour e à la Tour l de ((T_l−T_e)log q − (φ_l−φ_e))/π : hauteurs et phases seules). `radial_transport_log_slope` (le log du rapport d'amplitude avance de (β_l−β_e)(log y − log x)).
  - Pont : `radial_strip_of_remainder_growth` (borne C·x^θ du reste ⟹ tout membre dans 1−θ ≤ β ≤ θ), `remainder_exponent_ge_half` (θ ≥ 1/2 sans condition), `radial_transport_le_of_remainder_growth` (|β_l−β_e| ≤ 2θ−1), `all_transports_flat_of_remainder_sqrt_growth` (θ=1/2 ⟹ tous transports plats).
  - ÉQUIVALENT-À-RH : `riemannHypothesis_iff_remainder_growth_all_eps` (RH ⟺ ∀ε>0, ‖A(x)‖ ≤ C_ε x^{1/2+ε}) ; `riemannHypothesis_iff_mirror_transport_flat` (RH ⟺ tous les transports miroirs plats) ; `riemannHypothesis_iff_all_transports_flat` (RH ⟺ β_l=β_e pour tous e,l).
  - `mirror_radial_transport` (β(z*)−β(z) = 1−2β), `pair_amplitude_ge_critical` (x^β+x^{1−β} ≥ 2√x), `pair_amplitude_eq_critical_iff` (égalité, x≠1 ⟺ β=1/2) : « un membre hors ligne ne peut qu'élever l'exposant lu à sa fréquence ».
- Borne (DÉMONTRÉ-DOC) : aucune équivalence ne dérive la borne du reste ; toutes les routes se ramènent à θ, exposant de croissance du reste lissé, défini par les premiers seuls.
- Pertinence : (b)/(d) : séparation exacte « transport vertical = hauteurs+phases ; transport radial = β seuls » : ce sont deux observables orthogonaux.

---------------------------------------------------------------------------------------------------
## 16. FirstZeroDominance.lean (198 lignes)
Rôle : dominance du premier zéro et étages de captivité (directive de l'auteur 2026-10-10 : une fois l'ancre ON prouvée, le premier zéro est le plus puissant, symétrie de la Tour, contacts emboîtés, intervalles réduits, fréquence et vitesse de rotation accrues, rayons diminués). (4 `#print axioms`.)
- Définition `DominanceStage z w` (structure Prop) : symétrie de la Tour de w ; hauteur T_w ≥ T_z ; pas π/T_w ≤ π/T_z ; rayon normalisé de w ≤ celui de z sur tout l'axe >0 ; contacts de w à l'intérieur de ceux de z à tout k≥1 si hauteur avance (WindingNested).
- COMPILÉ :
  - `onLine_of_dominanceStage` : l'étage FORCE la ligne (symétrie ⟺ β=1/2) : il caractérise l'arrivée ON, il ne la produit pas.
  - `dominanceStage_of_onLine` : entre deux zéros ON l'étage est un THÉORÈME ; `dominanceStage_iff_onLine`.
  - `DominanceStage.amplitude`, `.insideField` (captivité), `.nestedAtInfinity`, `.strict` (renforcement strict dès que la hauteur avance sous z ON : pas strictement réduit, rayon et amplitude strictement diminués sur tout l'axe), `dominanceStage_trans` (les étages se composent), `dominanceStage_lower`.
  - `firstZero_height_le`, `firstZero_dominates` (SOUS L'ANCRE : le premier zéro ON ⟹ tout zéro ON est à un étage sous lui), `firstZero_dominates_iff`, `canonical_stages` (si tous les membres jusqu'au rang m+1 sont ON, étages consécutifs et sous le premier), `firstZero_amplitude_ratio` (le rapport des amplitudes ON au premier est ‖ρ_1‖/‖ρ_w‖ ≤ 1, constant sur tout l'axe).
  - `passage_stage_kinematics` (SANS hypothèse radiale) : sur un pas vertical (VerticalPassage p), la partie cinématique de l'étage est acquise pour toute position radiale : hauteur d'arrivée STRICTEMENT plus grande, pas strictement contracté, emboîtement à l'infini, et au-dessus du premier (T_l ≥ T_1, pas ≤ pas du premier).
  - `low_arrival_breaks_stage` : une arrivée basse (β_l<1/2) depuis un ON viole l'étage : Tour non symétrique, rayon dépassant celui du départ près de l'origine (0<x<1), miroir (haut, même hauteur) hors du champ du premier.
  - `stage_closes_passage` : depuis ON, si β_l ≤ 1/2 : (étage sous e ⟹ ON) ∧ (étage sous le premier ⟹ ON) ∧ (miroir de l'arrivée captif dans le champ du premier ⟹ ON).
- Portée / OUVERT : l'étage de l'arrivée n'est PAS dérivé ; l'ancre « premier zéro ON » est HYPOTHÈSE de `firstZero_dominates` (h₁).
- Pertinence : (a) FORTE ; (e) : hauteur strictement croissante et pas contracté sur tout pas vertical = acquis (`passage_stage_kinematics`) ; mais il suppose que le pas EST vertical (hauteur avance), ce qui n'est pas dérivé.

---------------------------------------------------------------------------------------------------
## 17. GapSynchronization.lean (189 lignes) — E243
Rôle : synchronisation des Tours sur chaque écart premier : des oscillations d'amplitude commune, fréquences et phases distinctes, qui produisent COLLECTIVEMENT la correction arithmétique requise pour chaque écart [p_n,p_{n+1}], rien n'est normalisé. Aucun `#print axioms` dans ce fichier.
- COMPILÉ (annoncé) :
  - `gapTerm ρ a b` = ∫_a^b e^{ρt}dt ; `gapTerm_eq`, `gapTerm_sinh` (forme fermée 2h e^{ρm} sinh(ρh)/(ρh)), `unitGapTerm_sinc` (oscillateur unité : 2h·sinc(Th)·e^{iTm}), `gapTerm_onLine`, `gapTerm_eq_cpow` (= (b^ρ−a^ρ)/ρ).
  - `density_norm`, `common_amplitude_iff` (deux densités ont même amplitude en x≠1 ⟺ même partie réelle), `common_amplitude_mirror_iff` (un membre et son miroir ont même amplitude ⟺ β=1/2) : l'amplitude commune de la structure imposée est, pour les densités exactes, la CONCLUSION (même partie réelle), pas une donnée.
  - `residueTerm_gap_eq`, `smoothed_gap_synchronization` (loi de synchronisation par écart, canal lissé : pour 1<a,1<b, R(b)−R(a) = Σ_ρ (−m_ρ/(ρ+1))·gapTerm ρ (log a)(log b), somme absolument convergente sur TOUS les vrais zéros), `prime_gap_synchronization` (instance sur deux premiers consécutifs).
  - `gap_sum_linear` (contribution d'une famille finie à un écart = intégrale de sa superposition ; les battements n'apparaissent que dans l'intensité, jamais dans la correction), `gapTerm_shift` (déplacement radial δ = repondération e^{δt} de la densité).
- Portée (DÉMONTRÉ-DOC) : la loi par écart est la formule explicite intégrée sur l'écart ; elle ne fixe pas, à elle seule, la partie réelle d'un membre (E243, T6, T7).
- Pertinence : (b)/(c) FORTE : chaque Tour contribue à CHAQUE écart par son intégrale exacte (filtre de largeur 2h, sinc(Th)) ; sinc(Th) montre que la contribution d'un zéro de hauteur T à un écart de demi-largeur h est atténuée dès Th ≳ 1 : c'est le mécanisme de lecture de la hauteur T par un écart donné.

---------------------------------------------------------------------------------------------------
## 18. GeometricEnergyRaccord.lean (182 lignes)
Rôle : correction de P6/E116 (objection de l'auteur 2026-09-28) : la prémisse `PEnergyBalanceAtRaccords` comparait ‖zeroTerm e q‖ et ‖zeroTerm l q‖ directement AU premier q, alors que le premier n'est en général pas un rayon (contact) mais STRICTEMENT à l'intérieur de la cellule (C⁻,C⁺]. (6 `#print axioms`.)
- COMPILÉ :
  - `prime_raccord_has_unique_tower_cell` : tout premier q est encadré par les deux contacts de sa cellule unique, pour tout zéro.
  - `pivotCell_entry_zeroTerm_real`, `pivotCell_lastRay_zeroTerm_real` (aux contacts propres le terme est réel).
  - `pivotCell_amplitude_brackets` : ‖zeroTerm‖ au premier est strictement encadré par ses amplitudes aux deux contacts propres.
  - `horizontalRaccords_amplitude_brackets` : quatre inégalités authentiques aux deux raccords (occurrence l, p_min l) pour les deux Tours du couple (e,l).
  - `sameHeight_pivotCoordinate_dichotomy` : à même hauteur, la coordonnée du pivot ne diffère que de 0 ou ±1 cran (jamais plus). `sameCell_four_contacts_bracket`. `horizontal_cell_dichotomy_at_raccords`.
- Portée : ne REFERME PAS `PEnergyBalanceAtRaccords` (`Terminal/HorizontalExclusion.lean`, ↔ RH, inchangé) ; aucune des deux branches (même cellule / décalage d'un cran) n'est exclue : question ouverte formalisée sans fermeture.
- Pertinence : (d) : à même hauteur le OFF ne déplace le pivot que de 0 ou 1 cran.

---------------------------------------------------------------------------------------------------
## 19. LocalWindowTransmission.lean (168 lignes)
Rôle : transmission locale sur une fenêtre finie de contacts acquis (directive 2026-10-11) : événements premiers exacts, retrait signé de l'historique ON, complément collectif conservé avec marge admissible, contradiction locale avec le signal du groupe d'arrivée. (11 `#print axioms`.)
- COMPILÉ :
  - `contactWindow`, `contactWindow_gt_one`.
  - `historyRemoved` (retrait signé Σλ_r(R−P_H)(x_r)), `groupSignal`, `windowMargin`. `historyRemoved_prime_events` (écrit avec les seuls événements premiers Σ_{n<x}Λ(n)(1−n/x), fond, historique fini). `historyRemoved_le_local` (majoration locale sous historique ON, aucune borne globale).
  - `window_profile_le`, `window_exact_split` (retrait signé = signal du groupe + complément, identité exacte), `window_complement_margin` (marge admissible DÉMONTRÉE ‖Σλ Q_{H'}(x_r)‖ ≤ budget(H')Σ|λ|x_r), `windowMargin_nonneg`, `window_group_within_margin`.
  - `local_transmission_closes` : minoration S du signal du groupe d'arrivée, majoration A du retrait signé, avec A + marge < S ⟹ contradiction.
  - `window_transmission` : sur un passage qui monte depuis un membre ON, si l'arrivée basse impose sur une fenêtre de contacts acquis un tel écart de séparation, alors β_l = β_e (conservation radiale). HYPOTHÈSE `hSep` fournie par l'appelant.
  - `window_separation_not_exact` : avec les valeurs EXACTES, ‖groupSignal‖ ≤ ‖historyRemoved‖ + marge toujours : la séparation n'a jamais lieu.
- OUVERT (en-tête) : la séparation (minoration du signal de rupture au-delà de la compensation admissible) n'est PAS démontrée ; une fermeture ne peut venir que d'une minoration du signal tirée de l'arrivée basse elle-même ; « les identités posent la comparaison ; elles ne la prouvent pas ». Le « premier zéro certifié » demandé n'a pas de théorème dédié ici.
- Pertinence : (a) : historique ON ⟹ retrait majoré localement ; (d)/(e) : la minoration du signal d'arrivée est exactement le trou.

---------------------------------------------------------------------------------------------------
## 20. EscapeFinancing.lean (166 lignes)
Rôle : financement de l'évasion d'une Tour par le reste exact : comparer l'excès radial nécessaire à l'évasion d'une Tour à ce que le reste exact peut financer, sans supposer de borne critique. (9 `#print axioms`.)
- COMPILÉ :
  - `escape_exceeds_any_multiple` (Tour d'exposant plus grand dépasse tout multiple du champ de z₁).
  - `tower_captive_of_remainder_wall` (toute borne C·x^θ du reste est un mur pour chaque Tour), `escape_must_be_financed` (une Tour d'exposant β oblige le reste à dépasser tout C·x^θ, θ<β).
  - `financing_ledger` : positivité + Chebyshev ⟹ mur x¹ ; le disponible démontré couvre le besoin de toute Tour : la comparaison ne ferme pas.
  - `RemainderCaptive z` (définition : le reste exact est captif de la Tour de z et de son miroir : ‖A‖ ≤ C‖zeroTerm z‖ et ≤ C‖zeroTerm z*‖). `captive_one_side_summit` (captif d'un côté : la Tour est au sommet et β ≥ 1/2), `remainderCaptive_onLine` (captif des deux côtés : Tour en ligne), `riemannHypothesis_of_remainderCaptive`.
  - ÉQUIVALENT-À-RH `remainderCaptive_iff_riemannHypothesis` (∃ z RemainderCaptive ⟺ RH), `prison_of_remainderCaptive`.
- Pertinence : (a)/(d) : règle minimale de captivité = RH (ne peut pas être entrée).

---------------------------------------------------------------------------------------------------
## 21. OnRegimeStabilityPackage.lean (147 lignes)
Rôle : module de CONSOLIDATION : stabilité du régime ON engagé et profil obligé d'une première rupture ; composition pure sauf trois théorèmes nouveaux sur la fibre de hauteur d'un membre bas. (6 `#print axioms`.) Le module n'importe PAS `DemonstrationChain` (« non compilable en l'état »).
- COMPILÉ :
  - `low_member_above_15` : tout membre bas (β<1/2) a T>15 (certificat de la première bande N(15)=1 par rectangles de ζ, ZB.Cert.zeta_box_certificate ; seule la première bande est dans le build par défaut depuis 2026-10-27 ; bandes 22 et 28 dans la cible optionnelle RHV6FreshCertificates).
  - `engaged_on_regime_stability` : deux passages joints o puis p, o vertical, départ de p en ligne : (i) p monte ; (ii) l'arrivée n'est pas au-dessus de la ligne ; (iii) miroir du départ = départ ; (iv) tout passage q quittant l'arrivée monte ⟺ l'arrivée est en ligne (caractérisation, pas dérivation) ; (v) décalages d'entrelacement de p strictement décroissants à tout indice.
  - `fiber_top_member_high` (le dernier de la fibre d'un membre bas a β>1/2), `fiber_exit_from_high` (un passage montant dont le départ est à la hauteur d'un membre bas part d'un membre β>1/2).
  - `off_disturbance_profile` : profil DÉMONTRÉ de toute première rupture : 15<T_l ; miroir distinct, même hauteur, β>1/2, l précède son miroir ; fibre de hauteur finie contenant l et son miroir ; passage sortant horizontal depuis l aux décalages d'entrelacement constants ; déficit de comptage à T_l ≥ 2 ; tout passage montant depuis la hauteur T_l part d'un membre β>1/2. « Aucune de ces lignes n'est une contradiction, elles tiennent dans le monde témoin. »
  - `cascade_resumes_after_fiber` : seul mode de reprise après la fibre : q quitte T_l en montant depuis un membre β>1/2 et arrive à β ≤ 1/2, strictement plus haut.
- Portée : ces énoncés CARACTÉRISENT le régime engagé et la forme d'une rupture ; ils ne dérivent pas la conservation du régime.
- Pertinence : (d) FORTE : le OFF se présente comme une paire de même hauteur (fibre) : l'écart correspondant est servi à hauteur constante T_l (pas de progression en T), par β ; (e) : le passage de la fibre se termine par un passage vertical strictement plus haut depuis β>1/2.

---------------------------------------------------------------------------------------------------
## 22. MirrorAntisymmetry.lean (131 lignes) — E163
Rôle : la symétrie fonctionnelle fournit-elle deux expressions arithmétiques du même objet dont la différence isole le canal antisymétrique d'une paire miroir ? (11 `#print axioms`, hors namespace en pied de fichier.)
- COMPILÉ :
  - `pairAntisym` (Tour du membre moins Tour du miroir), `pairAntisym_onLine` (nul en ligne), `pairAntisym_swap` (change de signe), `pairAntisym_zero`, `pairAntisym_ne_zero_of_offLine` (non nul hors ligne).
  - `mirror_sum_reindex`, `mirror_antisym_collective_zero` : sur toute famille stable par réflexion, expression originale et expression miroir sont égales pour tout poids ; leur différence est nulle identiquement.
  - `zetaReflect_onLine`, `mirror_odd_weight_zero_on_line` (poids impair par réflexion s'annule sur la ligne), `mirror_odd_entire_weight_zero` (poids holomorphe sur tout le plan impair ⟹ nul), `loop_difference_onLine_ne_zero`.
  - `antisym_channel_not_forced` : toute paire hors ligne forme une famille stable dont le canal collectif est nul pour tout poids, alors que son canal de Tour n'est pas nul.
- NO-GO (DÉMONTRÉ-DOC) : le côté arithmétique n'a qu'un canal symétrique (démontré) ; la conclusion « donc une paire miroir véritable est fusionnée » n'est PAS démontrée et est fausse dans tout monde qui a le miroir. Absence n'est pas annulation.
- Pertinence : (d) : le canal antisymétrique du OFF n'est pas lisible depuis un côté arithmétique symétrique ; donc un écart premier (côté arithmétique) ne peut pas porter la signature antisymétrique d'une paire miroir.

---------------------------------------------------------------------------------------------------
## 23. PointedPrimeComparison.lean (126 lignes) — protocole E147
Rôle : premiers pointés par les contacts : 300 ON contre 150 paires OFF aux mêmes hauteurs ; écrire la lecture d'une Tour comme fonction de (β,T) (`pointedPosition`) et la grammaire sur les membres réels comme fonction du rang seul. (9 `#print axioms`.)
- COMPILÉ :
  - RIGIDITÉ `pointed_primes_rank_only` : deux membres de même rang pointent la même occurrence et le même minimum attendu, quelles que soient hauteurs et positions radiales. `pointed_gapClass6_rank_only` (transition mod 6 fonction du rang seul).
  - `pointedPosition β T q = (T log q − arctan(T/β))/π` ; `pointedPosition_half` (en ligne = position de ligne) ; `towerPosition_eq_pointedPosition`.
  - RIGIDITÉS (3 comparaisons exactes) : `pointedPosition_step` (même Tour, deux premiers : écart T·log(q'/q)/π, hauteur seule) ; `pointedPosition_sameHeight_shift` (même hauteur, deux β : translation Δφ/π indépendante du premier) ; `pointedPosition_samePrime` (même premier, deux Tours : part de hauteur ΔT·log q/π + part de phase).
  - `pair_step_position` : dans la paire (β,T)→(1−β,T), le pas grammatical p→p' avance de T·log(p'/p)/π plus la rotation de phase, SANS part de hauteur ; `line_step_position` : entre deux membres en ligne s'ajoute ΔT·log p'/π. « Les deux pas portent le même événement premier. »
- Borne : tout est lecture ; la séparation observée dans E147 (EXPÉRIMENTAL, non chiffré ici) vient du poids et du comptage, qui ne figurent pas dans ce pointage.
- Pertinence : (b) FORTE : la lecture d'un écart premier dans une Tour donne la HAUTEUR seule (T log(q'/q)/π) ; (d) FORTE : la paire OFF sert le même événement sans part de hauteur (la part de hauteur ΔT·log p' est ce que le pas ON ajoute), l'écart est servi par β (rotation de phase), pas par T.

---------------------------------------------------------------------------------------------------
## 24. OneZeroOnePrime.lean (105 lignes)
Rôle : « un zéro = un premier » est une étiquette de rang, pas une géométrie de la Tour (auteur 2026-10-01). (6 `#print axioms`.)
- COMPILÉ :
  - `occurrence_is_rank_label` : le premier attaché à un membre est le premier de rang « nombre de membres de la moitié supérieure strictement en dessous » ; l'étiquette est injective (`expectedMinimumPrime_injective`, cité). Comptage, pas lecture de la Tour.
  - `every_prime_in_every_tower` : tout premier a une cellule dans la Tour de tout membre ; la Tour ne sélectionne aucun premier.
  - `tower_offset_rigid` : l'écart entre la position d'un réel dans la Tour et dans la Tour de ligne à même hauteur est le même pour tout réel (RIGIDITÉ : le mouvement radial est une translation de toute la grille).
  - `onLine_iff_entry_at_point`, `onLine_iff_no_grid_translation` : nul en un point ⟺ nul partout ⟺ membre en ligne.
  - `entry_arrow_point_irrelevant` : la flèche de EntryPositionArrow ne dépend pas du premier partagé ; même loi en n'importe quel point : « la Tour d'arrivée n'est pas translatée ».
- Borne : réécriture exacte ; le verrou est inchangé (absence de translation à l'arrivée non dérivée) ; aucune prémisse.
- Pertinence : (c)/(b) : la correspondance zéro↔premier est un étiquetage par le rang : l'identifiabilité d'un signal depuis les écarts premiers ne peut pas passer par « le zéro n pointe le premier p_n » comme géométrie ; (d) : translation de grille rigide.

---------------------------------------------------------------------------------------------------
## 25. LocalReading.lean (63 lignes) — RETIRÉ
Rôle : lecture énergétique orientée au raccord partagé M = p_min(e) = Occ(l) : prémisse « la lecture de M par la Tour LATER n'excède pas celle par EARLIER » (q^{β_l}/‖ρ_l‖ ≤ q^{β_e}/‖ρ_e‖ en q=M). (2 `#print axioms`.)
- COMPILÉ : `localReading_modeA` (L1 : mode A, ΔT>0, Δβ=0 : la prémisse est un THÉORÈME), `localReading_fails_modeC` (L2 : mode C, même hauteur, β_e<β_l, T≥2 : prémisse FAUSSE ; la Tour LATER lit strictement plus au raccord).
- Annoncés dans l'en-tête, NON présents dans ce fichier : L3 (mode B mixte : but résiduel (β_l−β_e)log M ≤ log‖ρ_l‖−log‖ρ_e‖, non orienté), L4 (RH ⟹ prémisse, `localReading_of_riemannHypothesis`), L5 (prémisse ⟹ RH à la seule condition 2 ≤ T pour un zéro hors ligne, `riemannHypothesis_of_localReading`).
- RETIRÉ (décision de l'auteur 2026-09-30) : la prémisse locale était, à la condition 2 ≤ T près, exactement RH ; elle est retirée avec sa condition annexe ; la prémisse unique est `PNoRegimeChange` (Terminal/NoRegimeChange.lean), sans condition de hauteur.
- Pertinence : (d) : en mode C (même hauteur, passage nul), la lecture au raccord favorise la Tour de β plus grand : OFF ≠ monotone.

---------------------------------------------------------------------------------------------------
## 26. RiemannHypothesisDefinition.lean (37 lignes)
Rôle : la définition de Mathlib de `RiemannHypothesis` coïncide avec la définition classique. (1 `#print axioms`.)
- COMPILÉ `riemannHypothesis_iff_strip` : RH (Mathlib) ⟺ tout zéro de ζ de la bande ouverte 0<Re<1 a Re=1/2 (via `thm_inOpenStrip_of_mathlibHypotheses` de rhv3_lean).
- Aucune nouvelle définition ni hypothèse.
- Pertinence : cadre : aucune.

===================================================================================================
## PERTINENT POUR LA DEMANDE

Rappel : ExpectedFrequencyRises (Terminal/DemonstrationChain.lean) n'est dans aucun de ces 26 fichiers. Chaînon manquant : énoncé compilé des écarts premiers exacts vers les points de passage obligés du signal suivant. Aucun des 26 fichiers ne le fournit ; le plus proche est signalé en (c) et en fin de section.

### (a) Domination du premier zéro ON / fréquences plus hautes vs reste
- FirstZeroDominance : `DominanceStage`, `dominanceStage_of_onLine`, `firstZero_dominates` (COMPILÉ, SOUS L'ANCRE `h₁ : β(premier zéro)=1/2`), `firstZero_amplitude_ratio` (‖ρ₁‖/‖ρ_w‖ ≤ 1, constant), `canonical_stages`, `DominanceStage.strict`. Le rayon normalisé de w est ≤ celui du premier sur tout l'axe, hauteur ≥, pas π/T ≤ : le premier zéro a la plus grande amplitude ET la plus basse fréquence ; les fréquences plus hautes ont strictement moindre amplitude (`strict`).
- FirstZeroDominance `passage_stage_kinematics` : la dominance cinématique (hauteur↑ strict, pas↓ strict, emboîtement à l'infini, au-dessus du premier) est acquise SANS hypothèse radiale sur tout pas vertical (hauteur qui avance).
- FirstZeroDominance `onLine_of_dominanceStage`, `stage_closes_passage`, `low_arrival_breaks_stage` : l'étage ⟺ ON ; une arrivée basse le viole ; l'étage CARACTÉRISE ON, ne le produit pas (ne peut pas être entrée de la preuve sans circularité).
- GrammarTailBound : `signal_eq_head_add_tail`, `headSignal_norm_le_of_onLine` (historique ON ⟹ tête bornée par precedingBudget), `tailSignal_norm_le_linear` (queue au-dessus de H : exposant 1 seulement), `tailSignal_bounded_iff` (queue bornée ⟺ tout zéro au-dessus de H en ligne, ÉQUIVALENT-À-RH-local), `grammarTail_linear_envelope_unbounded`.
- LocalWindowTransmission : `historyRemoved_le_local`, `window_exact_split`, `window_complement_margin`, `local_transmission_closes`, `window_separation_not_exact` : mécanisme de domination locale (historique ON retiré, complément marge admissible) ; la minoration du signal du groupe d'arrivée reste OUVERTE.
- EscapeFinancing `financing_ledger`, `remainderCaptive_iff_riemannHypothesis` ; RemainderExponent `smoothedRemainder_linear_growth` (θ ≤ 1 acquis, θ<1 non).
- OscillationResultant `mode_weight_nondecreasing_iff` : poids e^{(β−1/2)u} non décroissant ⟺ β ≥ 1/2.
- OnRegimeStabilityPackage `low_member_above_15` : un membre bas a T>15 (seule la première bande certifiée est dans le build par défaut) : borne basse du premier zéro bas, utile pour le « premier zéro ON » puisque N(15)=1 (premier zéro à T≈14,13).

### (b) La lecture de l'écart donne la hauteur seule
- PointedPrimeComparison : `pointedPosition_step` (même Tour, deux premiers : écart T·log(q'/q)/π — la HAUTEUR seule), `pointedPosition_sameHeight_shift` (β : translation indépendante du premier), `pointedPosition_samePrime`, `pair_step_position`, `line_step_position`.
- GrammarKinematics : `phaseIncrement_eq_height_mul_ratio` (progression d'un événement = T·log(p_{n+1}/p_n)), `grammar_kinematics_abel` (la composition hauteur × progression première télescope, β n'y entre pas), `chain_raccordShift_eq`, `required_eq_realised`, `grammar_step_regime_blind`, `transitionExcess_eq`, `chain_from_line_radial_content`.
- ClosureRoutes `vertical_transport_eq` (transport vertical = hauteurs+phases) vs `radial_transport_log_slope` (transport radial = β seul) : deux observables orthogonaux.
- GapSynchronization `smoothed_gap_synchronization`, `prime_gap_synchronization`, `gapTerm_sinh`, `unitGapTerm_sinc` : la contribution d'un zéro à un écart [p_n,p_{n+1}] est (b^ρ−a^ρ)/ρ ; pour un oscillateur unité 2h·sinc(Th)·e^{iTm} : lecture de T par l'écart.
- InverseReading `remainderBetween_arithmetic`, `remainderBetween_eq_spectral`, `remainderBetween_eq_packet_add_complement`, `complementBetween_forced`, `off_inverse_reading` : ΔR entre deux premiers consécutifs = paquet de hauteur + complément.
- OneZeroOnePrime `occurrence_is_rank_label`, `every_prime_in_every_tower` ; PointedPrimeComparison `pointed_primes_rank_only` : les premiers pointés sont fonction du rang seul.

### (c) Identifiabilité d'un signal depuis les seuls écarts premiers (discrets)
- NO-GO / limite compilée : LocalGlobalGapMatrix `alias_mode_samples` (sur grille uniforme de pas h, T et T+2πk/h ne se distinguent pas, pour toute amplitude) ; `resolution_of_gap_bound`/`halfTurns_lt_one_of_gap_bound` (condition sans repliement T < π p/(q−p), fréquence requise T_req d'E334) ; `transitions_no_constraint_beyond_telescoping` (les transitions ne fixent rien de (β,T)) ; `gap_matrix_identity` (D_n = S_{n,N} + R_{n,N}).
- Identifiabilité compilée mais sur le CONTINUUM : SpectralUniqueness `cpow_series_fibre_sum_zero`, `cpow_series_unique`, `spectral_weights_unique`, `recovers_member`, `contains_member`, `no_intruder`, `off_identity_not_erased` : la fonction x ↦ reste (tout x>1) détermine chaque (β,T,m) ; ce n'est PAS discret (pas un échantillonnage aux seuls p_n).
- Identifiabilité depuis deux contacts : ExactSignalArchitecture `exact_contacts_determine_parameters` ; `unitMode_im_zero_at` (le mode unité perd la phase θ).
- GapSynchronization `common_amplitude_iff`, `gap_sum_linear` : l'amplitude commune est la conclusion ; la correction est lue sur la superposition linéaire.
- RemainderExponent `shiftedWorld_weight_eq_iff` : la positivité des poids est partagée par le monde témoin (poids Λ(n)(n^δ+n^{−δ})) ; seul le poids exact sépare : une identification par signe/positivité des écarts ne suffit pas.
- OscillationResultant `normSq_unitResultant_split` : interférences ‖Q‖² = card + Σ cos((T_i−T_j)u) pour tout ensemble de fréquences.
- Statut : AUCUN énoncé compilé d'identifiabilité à partir de la seule suite discrète (p_n) ; le plus proche est l'alias (obstacle) et la résolution T < π p/(q−p) (condition sous laquelle un seul écart n'est pas replié).

### (d) Passage ON/OFF (le OFF sert l'écart par β, pas par T)
- PointedPrimeComparison `pair_step_position` (paire (β,T)→(1−β,T) : pas grammatical sans part de hauteur, avec rotation de phase), `pointedPosition_sameHeight_shift`, `line_step_position`.
- GrammarKinematics `horizontal_heightShift_zero`, `horizontal_raccordShift` (pure rotation de phase), `horizontal_ledger_exceeds_grammar`, `transitionExcess_horizontal`, `off_pair_vs_onLine_pair`, `transition_kinematics_by_configuration`, `horizontal_two_step_single_height` (deux événements pesés à une seule hauteur ; plancher T_j·log(1+6/p_j) conservé), `first_off_configuration_two_transitions`, `first_off_configuration_alternation_floor`.
- TranslationVsProgression `mirror_translation_lt` (translation miroir < (1−2β)/(πT) anneau), `off_consecutive_translation_signature` ; note (B) RÉFUTÉE (88/300) et équivalence de l'interdiction de translation à `PHeightProgression` ↔ RH.
- RayCapture `insertionDepth_pos_iff`, `insertionDepth_le`, `superposed_xor_strictlyInterlaced`.
- EngagedNoTranslation `grid_translation_readings`, `sameHeight_successor_translates_inward` (Tour de même hauteur : translation, pas enroulement), `engaged_nested_translation_window`.
- OneZeroOnePrime `tower_offset_rigid`, `onLine_iff_no_grid_translation`.
- OnRegimeStabilityPackage `off_disturbance_profile`, `fiber_top_member_high`, `fiber_exit_from_high`, `cascade_resumes_after_fiber`, `engaged_on_regime_stability`.
- ChangePredictor `change_detector`, `change_bit_iff_race`, `passage_change_detector`.
- MirrorAntisymmetry `antisym_channel_not_forced` : le canal antisymétrique OFF n'est pas lisible depuis le côté arithmétique (symétrique).
- ExactSignalArchitecture `exact_mirror_cross_lt_double`, `exact_current_transport_iff_radialFactor` : détecteurs de OFF par courant croisé/courant exact.
- LocalReading `localReading_fails_modeC` (retiré comme prémisse) : à même hauteur la Tour de β plus grand lit plus au raccord.

### (e) Croissance stricte de la fréquence attendue
- Acquis (COMPILÉ, hypothèse « le passage est vertical ») : FirstZeroDominance `passage_stage_kinematics` (T_e<T_l strict, pas strictement contracté) ; EngagedNoTranslation `engaged_step_combined` (hauteur qui avance strictement, pas contracté, rang+1, premier de référence strictement plus grand, β_l ≤ 1/2) ; `lineContact_strictAnti_height` ; FirstZeroDominance `DominanceStage.strict`.
- ÉQUIVALENT-À-RH (ne peut PAS être entrée) : EngagedNoTranslation `winding_to_infinity_iff_riemannHypothesis` (pas strictement contracté à tout pas ⟺ RH) ; `no_translation_iff_next_winds` ; `next_winding_forces_no_translation` ; `conservation_iff_nested_and_noTranslation`.
- Dérivé sous hypothèses : ChangePredictor `engaged_persists_of_predictor`, `predictor_pair_iff_heightOnly` ; `arrival_before_sign_change` (échéance de l'arrivée par la fonction réelle sur la ligne, sans lire l'arrivée) ; OnRegimeStabilityPackage `engaged_on_regime_stability` (i) : p monte quand o vertical et départ de p ON.
- Trou signalé : « contraction acquise au pas n ⟹ contraction au pas n+1 » (EngagedNoTranslation, but OUVERT, EXIT=1).

Remarque sur le chaînon manquant : les identités qui relient un écart premier [p_n,p_{n+1}] à la hauteur sont COMPILÉES (b) ; l'unicité spectrale est COMPILÉE sur le continuum (c) ; l'alias d'échantillonnage et la condition T<πp/(q−p) bornent ce qui peut être lu sur un écart ; mais aucun fichier ne compile une flèche des écarts exacts vers les points de passage obligés (contacts) du signal suivant avec une borne sur le complément. Les deux obstacles nommés dans ces fichiers sont (1) la minoration du signal d'arrivée au-delà de la marge (LocalWindowTransmission, `window_separation_not_exact`) et (2) la borne uniforme de la queue ⟺ tous les zéros au-dessus de H en ligne (GrammarTailBound).

===================================================================================================
## CONTRADICTIONS / TROUS

1. LocalReading.lean : l'en-tête annonce L3, L4 (`localReading_of_riemannHypothesis`) et L5 (`riemannHypothesis_of_localReading`) ; le fichier ne contient que L1 (`localReading_modeA`) et L2 (`localReading_fails_modeC`) (les autres ont dû être retirés avec la prémisse). Prémisse RETIRÉE (≈ RH à 2 ≤ T près) ; remplacée par `PNoRegimeChange`. Remarque : L5 disait que « 2 ≤ T pour un zéro hors ligne » était absent de la base ; `low_member_above_15` (OnRegimeStabilityPackage) donne maintenant 15<T pour tout membre bas via certificat ; cette condition annexe pourrait donc être obsolète. Non vérifié par compilation.
2. RayCapture.lean : l'en-tête (R5) annonce un TFAE de prémisses (PNoNullPassage, exclusion horizontale, superposition, absence d'entrelacement strict, profondeur nulle toutes ⟺ RH, capture ⟹ verticalité pure) ; seul `capture_of_onLine` figure dans le fichier. Soit l'échelle TFAE est ailleurs, soit elle a été retirée : non vérifié ici.
3. TranslationVsProgression.lean : la prémisse (B) (événement ⟹ progression ≥ 1 anneau) est RÉFUTÉE par l'expérience E111 (88/300 ON à Prog=0) ; l'interdire exclurait des zéros ON. Toute prémisse qui interdirait la translation sous un anneau est `PHeightProgression` ↔ RH. À rapprocher de RayCapture (« la capture est la bonne loi ET elle est RH ») : tous deux disent que la bonne loi d'exclusion est équivalente à RH.
4. OscillationResultant.lean : lectures E330/E331 (contacts du canal π par zéro, seuils 2^m de Möbius) RETIRÉES (correction 2026-10-18, E332–E333) ; la formule explicite du canal J (`CountingExplicitFormula`) n'est démontrée nulle part (aussi LocalGlobalGapMatrix : « reste NOMMÉE et non démontrée ») ; transport de la somme entière d'un canal à l'autre non écrit. Trou direct pour (c) : il n'existe pas d'énoncé « somme infinie sur les zéros = comptage des premiers » dans le canal J.
5. LocalGlobalGapMatrix.lean : module « importé et pas composé dans la chaîne » ; il établit l'alias et la condition T<πp/(q−p) mais aucune contrainte sur β (« satisfaite par construction par tout mode à paramètres fixés »). SpectralUniqueness est au contraire une identifiabilité pleine mais sur le continuum : les deux niveaux (continuum vs grille discrète des p_n) ne sont reliés par aucun énoncé.
6. ExactSignalArchitecture.lean : correction de `mirror_cross_current_blind` (vrai pour modes unitaires, interprétation « la partie croisée ne lit pas d » fausse pour le signal exact). Le fichier n'a pas de `#print axioms` (vérification de statut non disponible dans le fichier).
7. GapSynchronization.lean et ZetaBoxGeneric.lean : aucun `#print axioms`.
8. EngagedNoTranslation.lean : l'en-tête dit « aucune prémisse def P… : Prop » et en même temps que l'enroulement de la Tour suivante est SUPPOSÉ en §5 ; la flèche « contraction acquise au pas n ⟹ pas n+1 » est un but OUVERT (probe EXIT=1). `P_b < P_l ⟺ λ_l = 1` est une équivalence dont aucun côté n'est démontré. `winding_to_infinity_iff_riemannHypothesis` confirme que l'obligation d'enroulement à tous les pas est ÉQUIVALENTE à RH.
9. FirstZeroDominance.lean : `firstZero_dominates` et `firstZero_dominates_iff` ont comme HYPOTHÈSE l'ancre « premier zéro ON » (`h₁`) ; `DominanceStage` implique ON (`onLine_of_dominanceStage`) donc l'étage ne peut pas démontrer l'arrivée ON ; l'étage de l'arrivée « n'est pas dérivé ». Les hypothèses « premier zéro certifié » citées dans LocalWindowTransmission (directive) n'ont pas de théorème dédié dans ces fichiers.
10. LocalWindowTransmission.lean : `window_transmission` prend `hSep` en hypothèse ; `window_separation_not_exact` montre que la séparation n'arrive jamais avec les valeurs exactes ; seule une minoration issue de l'arrivée basse elle-même pourrait fermer ; non démontrée.
11. GrammarTailBound.lean : « aucune borne UNIFORME en la translation du signal des zéros au-dessus de H n'est démontrée » ; la borne exposant 1 est la croissance maximale possible de la paire d'arrivée elle-même, elle ne sépare rien ; `grammar_operator_two_lemma_closes` (citée, fichier ailleurs) n'est pas fermé.
12. EscapeFinancing.lean / RemainderExponent.lean : le disponible démontré (exposant 1, Chebyshev) couvre le besoin de toute Tour : la comparaison ne ferme pas ; θ*<1 non dérivé ; extrémité β ∈ [0,1] plus faible que la bande ouverte connue.
13. ChangePredictor.lean : l'évaluation à zéro du prédicteur (E144) est équivalente à la borne en √x (RH) ; §4 (bit de changement/course) : « cette démarche n'est pas confirmée » (avis auteur 2026-10-01), le verrou est dans la flèche entre deux événements (`Terminal/CanonicalTransition.lean`, hors liste).
14. GeometricEnergyRaccord.lean : corrige la prémisse mal posée P6/E116 (comparaison au premier plutôt qu'aux contacts) ; `PEnergyBalanceAtRaccords` (HorizontalExclusion, ↔ RH) INCHANGÉ ; la dichotomie même cellule/un cran n'exclut aucune branche.
15. OnRegimeStabilityPackage.lean : « Le module n'importe pas `DemonstrationChain` (non compilable en l'état) » : donc `ExpectedFrequencyRises` et la chaîne terminale ne sont pas, à ce jour, compilables ensemble avec ce paquet ; la minoration 15<T est redémontrée localement. Seule la première bande de certificats est dans le build par défaut (bandes 22, 28 dans RHV6FreshCertificates).
16. MirrorAntisymmetry.lean : « absence n'est pas annulation » : la conclusion « une paire miroir véritable est fusionnée » est fausse dans tout monde qui a le miroir ; ne donne aucune contrainte sur β.
17. GrammarDwellDecomposition.lean : l'équirépartition mod 6 (Dirichlet) n'est pas démontrée ici et une borne uniforme sur N1•−N5• est fausse en général (biais de Chebyshev) : la quasi-compensation des séjours internes reste équivalente à une quasi-égalité d'occupations non acquise.
18. Cohérence entre fichiers : (i) PointedPrimeComparison/GrammarKinematics disent que l'écart premier se lit par la hauteur seule (T log(p'/p)) et que β n'y entre pas à l'intérieur d'une chaîne (télescopage radial) ; (ii) EngagedNoTranslation/ClosureRoutes disent que toute position radiale différente est une translation rigide de la grille ; (iii) SpectralUniqueness dit que β est retrouvé par le continuum. Ces trois énoncés sont compatibles (le continuum lit β ; l'écart discret lit T) mais aucun fichier ne dit explicitement qu'un écart discret NE peut PAS lire β (seul `alias_mode_samples` va dans ce sens pour T, et `required_eq_realised` pour l'indépendance de β dans la composition).
19. Aucune contradiction frontale entre statuts trouvée entre ces 26 fichiers ; les retraits sont signalés dans les en-têtes (LocalReading, OscillationResultant E330/E331).

FICHIERS_LUS: 26/26
