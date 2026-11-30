# Inventaire terminal_1 — Terminal/*.lean (RHV6Fresh), 22 fichiers

Chemin de base : /opt/zeta24-lean/formalization/RHV6Fresh/RHV6Fresh/Terminal/
Légende : COMPILÉ = énoncé Lean dans le fichier (le fichier se déclare sans sorry/admit/axiome ; seul le compilateur compte, les `#print axioms` sont listés en fin de fichier mais je n'ai pas exécuté lake) ; ÉQUIVALENT-À-RH = face de la clé, ne doit pas servir d'entrée.
Abréviations : β = position radiale (rZeroRadialPosition), T = hauteur (rZeroHeight), passage = TZeroPassage entre deux zéros consécutifs (earlier -> later).

Ordre des entrées : l'ordre de la liste. Les fichiers sont lus intégralement.

======================================================================
## 1. EulerMaclaurinTenCertificate.lean  (2355 lignes)
Rôle : certificat numérique (vérification « V1 », version fine) que, pour 1/2 ≤ σ < 1 et s = σ+15i (hauteur T=15), le terme principal d'Euler-Maclaurin à N=10 domine strictement la borne de reste : ‖s‖‖s+1‖/12·(10^{-σ-2}+10^{-σ-1}/(σ+1)) < ‖eulerMaclaurinMain 10 s‖. Fichier GÉNÉRÉ par experiments/e191_em10_certificate_generator.py (constantes rationnelles vérifiées par Lean). Aucune preuve admise, aucun axiome ajouté (déclaré en en-tête ; grep sans `sorry`/`admit`/`axiom` de code ; `#print axioms RHV6Fresh.em10_fifteen_certificate` en fin de fichier).
Structure (COMPILÉ) : taylor_split / exp_taylor (Taylor d'ordre 12 de exp(iu), |u|≤1, erreur ≤3e-9) ; cis4 (cos/sin(15 log n) par puissance quatrième, erreur ≤1e-7) ; exp_neg_log_approx ; EM_ten (forme explicite de eulerMaclaurinMain 10 en σ+15i avec facteurs Eθ n = exp(−15 i log n)) ; rot_bounds / re_EM / mul_lb / tail_bound / g_bound / lhs_bound (inégalités d'intervalle) ; log2_bd, log3_bd, log5_bd, log7_bd (logarithmes encadrés à ~1e-9 via log_two_gt_d9 et abs_log_sub_add_sum_range_le) ; trig_2..trig_10 (valeur de Eθ n à 2e-7) ; 288 lemmes de tableau xlo_n_k / xhi_n_k (n=2..10, k=16..32 : encadrement de n^{-σ} par x^32 sur les 16 sous-intervalles [k/32,(k+1)/32]) ; seize lemmes sub_0..sub_15 (un par sous-intervalle de σ, chacun avec sa rotation rationnelle r1+r2 i), de structure strictement identique (vérifié par normalisation des constantes numériques : les 16 blocs ont la même forme).
THÉORÈME FINAL : em10_fifteen_certificate (COMPILÉ) : pour tout σ∈[1/2,1), la minoration ci-dessus tient (disjonction sur les 16 sous-intervalles).
Statut : COMPILÉ, EXPÉRIMENTAL au sens générateur Python + vérification Lean. Ne contient AUCUN énoncé sur les écarts premiers, les hauteurs successives, ON/OFF ou la croissance de fréquence.
Rôle présumé (inférence de ma part, le fichier ne le dit pas) : donnée numérique pour la certification de l'ancre (hauteur 15 : bande unique contenant le premier zéro ; cf. AnchorStructure.lean, obligation 1 de DemonstrationChain, E185/E191). Le fichier ne relie lui-même pas ce certificat à `anchor_of_count_one`.
Pas de AXIOME/SORRY.

======================================================================
## 2. RegimeTrigger.lean  (450 lignes)
Rôle : caractérise et certifie le changement de régime (vertical/horizontal/diagonal) lu par la hauteur ; la fibre (zéros de même hauteur) comme certificat ; détecteur réel en T seul sur la ligne. Ne produit ni le membre suivant ni la cause du déplacement radial (portée dite explicitement dans l'en-tête, correction auteur 2026-09-30). En-tête : « Aucun sorry, aucun admit, aucun axiome nouveau, aucune prémisse ».

RIGIDITÉS (COMPILÉ)
- fibre_onLine_unique : à une hauteur donnée, au plus un membre en ligne (deux zéros en ligne de même T sont égaux).
- fibre_multiple_iff_off : une fibre (même T) contient plusieurs zéros ⟺ elle contient un hors-ligne (le miroir est le second membre).
- vertical_pure_iff_onLine : sur un passage vertical, Δβ = 0 ⟺ les deux membres sont en ligne.
- diagonal_iff_off : un passage vertical est diagonal (ΔT>0, Δβ<0) ⟺ l'un de ses membres est hors ligne.
- vertical_arrival_characterizes : la position d'arrivée d'un passage vertical classe le passage suivant (donné) : vertical ⟺ β_l = 1/2 ; horizontal ⟺ β_l < 1/2. Classe, ne construit pas.
- vertical_arrival_onLine_iff_fibre_singleton / vertical_departure_onLine_iff_fibre_singleton : à l'arrivée (resp. au départ) d'un passage vertical, membre en ligne ⟺ la fibre de sa hauteur est réduite à lui. (La fibre multiple = certificat d'un hors-ligne déjà présent, pas sa cause.)
- engaged_regime_kept : un membre en ligne atteint par un passage vertical est quitté par un passage vertical, jamais horizontal.
CONTRAINTES (COMPILÉ)
- vertical_radial_step : sur un passage vertical, β ne peut que reculer (β_l ≤ β_e).
- regime_entry_diagonal : toute entrée en régime horizontal est précédée d'un passage diagonal (β_l<1/2 ≤ β_e).
- regime_entry_from_line : après deux passages verticaux, le passage diagonal part de la ligne (β_e=1/2, T avance, β_l<1/2).
THÉORÈMES clés détecteur en T seul (COMPILÉ)
- completedZeta_mirror : Λ(1 − s̄) = conj Λ(s) ; completedZeta_real_onLine : sur la ligne Λ est réelle (miroir = identité, ligne = lieu fixe de β ↦ 1−β).
- onLine_zero_iff_lineValue : sur la ligne, un zéro est UNE équation réelle en T seul (lineValue t = Re Λ(1/2+it) = 0).
- fibre_has_onLine_member_iff : la fibre de T contient un membre en ligne ⟺ lineValue T = 0.
- continuous_lineValue ; onLine_zero_of_sign_change / onLine_member_of_sign_change : changement de signe de lineValue entre deux hauteurs ⟹ existence d'un zéro en ligne entre (valeurs intermédiaires). Existence seule : ni la hauteur, ni l'unicité, ni la consécutivité, ni l'exhaustivité.
- lineValue_ne_zero_fibre_off : où lineValue ≠ 0, tout membre à cette hauteur est hors ligne (le détecteur n'interdit pas une fibre multiple là où il ne s'annule pas).
ÉQUIVALENT-À-RH (COMPILÉ comme équivalence, ne pas utiliser comme entrée)
- riemannHypothesis_iff_fibres_singleton : RH ⟺ toute fibre est réduite à un membre.
- riemannHypothesis_iff_no_diagonal : RH ⟺ aucun passage diagonal ET le plus bas membre ne porte pas de passage horizontal.
OUVERT (nommé dans l'en-tête) : impossibilité du passage vertical (T,1/2) → (T', β'<1/2) : NON démontrée.
Pas de AXIOME/SORRY (déclaré absent ; 20 `#print axioms` en fin).

======================================================================
## 3. GapDemandStability.lean  (412 lignes)  [E351, auteur 2026-10-21]
Rôle : écrit côté écarts premiers la « quantité d'évolution logarithmique » (budget) offerte à un signal sur une fenêtre d'écarts, et les trois formes de stabilité qui caractérisent β = 1/2 ; compile les fermetures qui PRENNENT la stabilité comme hypothèse et les équivalences qui montrent que chaque forme vaut exactement RH. Intention auteur : « les écarts premiers réclament la stabilité de la ligne critique et rien d'autre » (changement de forme : ne plus prouver qu'un OFF est incompatible).
IDENTITÉS (COMPILÉ)
- drift_step : sur un écart, log(A(p_{r+1})/A(p_r)) = (β − 1/2)·log(p_{r+1}/p_r) (amplitude p^{β−1/2}).
- window_drift_telescopes / windowDrift_eq : sur une fenêtre de m écarts à partir du rang a, la dérive = (β − 1/2)·gapBudget a m, budget = log(p_{a+m}/p_a) (télescopage). Les écarts fixent la QUANTITÉ ; le SIGNE vient de β−1/2 seul.
- gapBudget_eq_sum ; gapBudget_pos (strictement >0 dès m ≥ 1).
- window_drift_depends_on_budget_only : deux fenêtres de même budget log ont la même dérive, quelle que soit leur longueur (accumulation selon log(p_m/p_0), pas selon le nombre d'écarts).
- mirror_pair_drift_sum : dérive d'un zéro + dérive de son miroir = 0 sur toute fenêtre (raison pour laquelle une lecture PAIRE en d ne voit pas la position).
- mirror_debt_is_telescoping : mirror_word_energy_debt est une identité télescopique pour toute suite positive.
- drift_channel_independent ; common_channel_split ; differential_channel_recovers_classes : découpage combinatoire mod 3 (canal commun / différentiel χ₃) ; identité, pas contrainte ; le canal différentiel porte L(χ₃), aucun théorème ne relie sa position à celle d'un zéro de ζ.
RIGIDITÉS (COMPILÉ)
- window_drift_zero_iff : dérive nulle sur une fenêtre à extrémités distinctes ⟺ β = 1/2 (RIGIDITÉ : lire la dérive d'une fenêtre donne β).
- window_drift_neg_of_low / window_drift_pos_of_high : β<1/2 ⟹ dérive strictement négative ; β>1/2 ⟹ strictement positive.
- windowStable_iff_onLine ; windowStable_iff_constantNeed ; demandTransported_iff (demande transportée ⟺ même β au départ et à l'arrivée) ; demandTransported_iff_of_onLine ; imposedScaleStable_iff_onLine ; stability_forms_agree : les trois formes de stabilité (WindowStable, DemandTransported, ImposedScaleStable) coïncident toutes avec « en ligne ».
- gapDemand_eq_sum : la demande de chaque écart (incrément du reste des premiers entre ses bornes, `localArithmeticTarget`) = somme des contributions locales de TOUS les vrais zéros (C126, via localSynchronization). (Lien discret écarts → zéros, mais en somme, pas identification d'un signal.)
- arrival_drift_nonpos : sur un passage vertical, la dérive de l'arrivée est ≤ 0 sur toute fenêtre ; arrival_onLine_iff_drift_nonneg : l'arrivée est en ligne ⟺ sa dérive n'est pas négative sur UNE fenêtre non vide.
- coherent_peak_any_radial : la projection d'un mode isolé sur sa propre fréquence est non nulle pour TOUTE β ; l'existence d'un pic ne prouve pas la stabilité.
- translated_ratio_one_iff : le rapport de projections de deux fenêtres translatées vaut 1 pour toute translation ⟺ β = 1/2 ; cohérence et comparaison MESURENT l'exposant, ne le forcent pas.
- projection_ratio_eq_window_drift : sur une translation H = gapBudget a m, log du rapport de projections = windowDrift (même nombre lu de deux façons).
FERMETURES (COMPILÉ, hypothèse = la stabilité réclamée, jamais un OFF)
- regime_stable_of_window / regime_stable_of_transport / regime_stable_of_imposed_scale : départ ON, passage vertical, arrivée à dérive nulle (une fenêtre non vide) / demande transportée / échelle imposée stable sur un écart ⟹ arrivée ON et le pas sortant est vertical.
ÉQUIVALENT-À-RH (COMPILÉ, sous ancre rZeroRadialPosition(canonicalZero 1)=1/2 pour les trois)
- window_stability_law_iff_conservation (⟺ loi de conservation du régime, sans ancre) ; window_stability_law_iff_riemannHypothesis ; transport_law_iff_riemannHypothesis ; imposed_scale_law_iff_riemannHypothesis : chaque loi de stabilité quantifiée sur tous les passages montants depuis un ON ⟺ RH. « aucune n'est plus faible que le but, aucune n'est dérivée ici ».
PRÉMISSES OUVERTES : la stabilité réclamée (dérive ≥ 0 sur une fenêtre d'écarts d'arrivée) n'est dérivée d'aucun fait ; hAnchor (premier zéro canonique en ligne) = hypothèse dans les trois équivalences.
Pas de AXIOME/SORRY (en-tête non explicite sur sorry ; `#print axioms` listés pour 10 théorèmes).

======================================================================
## 4. RegimeChange.lean  (364 lignes)  [auteur 2026-09-30]
Rôle : deux régimes de passage (vertical = hauteur avance ; horizontal = même hauteur), signatures, lois de jonction, caractérisation de RH par l'absence d'entrée vertical→horizontal. Énoncé auteur : un hors-ligne EXIGE un changement de régime ; l'alignement vertical sur la ligne est un autre régime. En-tête : aucun sorry/admit/axiome/prémisse.
THÉORÈMES/RIGIDITÉS (COMPILÉ)
- passage_regime_dichotomy : vertical et horizontal sont exclusifs et exhaustifs.
- vertical_regime : signature verticale : β_l ≤ 1/2 ≤ β_e, raccord orienté (si T_l ≥ 2), passage séparé par une fenêtre symétrique, membre d'entrée hors du paquet de hauteur du membre de sortie.
- horizontal_regime : signature horizontale : β_e < β_l, un extrême hors ligne, raccord renversé, aucun préfixe séparateur, les deux membres dans le même paquet de hauteur.
- junction_vertical_vertical : vertical puis vertical ⟹ membre de jonction en ligne (β=1/2).
- junction_vertical_horizontal : vertical puis horizontal ⟹ β_m < 1/2 strictement. junction_horizontal_vertical : horizontal puis vertical ⟹ β_m > 1/2.
- regimeChange_offLine / onLine_keeps_regime : tout changement de régime se produit sur un hors-ligne ; un membre en ligne garde le régime (vertical ⟺ vertical).
- exists_consecutive_predecessor ; lowerSide_enters_horizontal / off_forces_regime_entry : un hors-ligne exige, à sa hauteur, un membre β<1/2 d'où part un passage horizontal, lui-même soit le plus bas de tous soit atteint par un passage vertical (jonction V→H).
- no_horizontal_of_riemannHypothesis.
- passage_split_by_regime : sur tout passage, ΔR (reste entre les deux premiers consécutifs du raccord) = paquet + complément ; le membre d'entrée est dans le paquet ⟺ horizontal, dans le complément ⟺ vertical ; l'identité ne dépend pas du régime.
ÉQUIVALENT-À-RH (COMPILÉ)
- allVertical_iff_riemannHypothesis (monde aligné : tout passage vertical ⟺ RH) ; not_riemannHypothesis_iff_horizontal (RH fausse ⟺ un passage horizontal existe) ; riemannHypothesis_iff_no_regimeEntry (RH ⟺ aucune entrée V→H et le plus bas membre ne porte pas de passage horizontal).
Borne explicite : l'impossibilité de l'entrée horizontale EST RH ; compilée comme équivalence, pas comme théorème.
Pas de AXIOME/SORRY.

======================================================================
## 5. EngagedAllConstraints.lean  (334 lignes)  [auteur 2026-10-04]
Rôle : réunit sur un même pas engagé (départ en ligne, T avance) toutes les contraintes d'auteur sur les Tours : symétrie, hauteur qui avance, intervalles réduits, emboîtement à l'infini, écarts lus par la hauteur seule, translation de la grille d'arrivée ; symétrie écrite au niveau du zéro.
RIGIDITÉS (COMPILÉ)
- towerSymmetric_iff_onLine : la Tour d'un zéro est symétrique par rapport à son centre ⟺ zéro en ligne. towerSymmetric_iff_no_translation : Tour symétrique ⟺ grille non translatée (radialFactor = 1).
- engaged_step_closes_of_symmetric_arrival : depuis un ON, si la Tour du zéro d'arrivée est symétrique, l'arrivée est en ligne.
- engaged_step_mirror_annulled_iff : pour l'arrivée, « son miroir est annulé » ⟺ « en ligne » ; le miroir du départ ON est annulé.
- zero_at_center_iff_onLine ; mirror_pair_center : le milieu d'un zéro et de son miroir est sur l'axe 1/2 à la hauteur du zéro, pour toute β ; le zéro est au centre ⟺ en ligne. tower_topBottom_symmetric (symétrie haut/bas vraie pour toute Tour) ; tower_two_symmetries.
THÉORÈME clé : engaged_step_all_constraints : départ en ligne, T avance, T_l ≥ 2 ⟹ Tour de départ symétrique ; T avance ; β_l ≤ 1/2 ; pas de Tour (towerPitch) d'arrivée strictement réduit ; radialFactor d'arrivée ≥ 1 ; contacts d'arrivée = contacts de ligne × facteur radial unique ; Tour d'arrivée emboîtée à l'infini (WindingNestedAtInfinity) ; TOUS ses écarts lus par la hauteur seule (gap_reading_height_only : écart de position = T·(log q' − log q)/π) ; symétrie ⟺ absence de translation.
CONTRAINTE « prison à l'infini » : PrisonAtInfinity z₁ w (Tour de w sous celle de z₁ à l'infini à multiple fixe près) ; prisonAtInfinity_exponent_le (borne β_w ≤ β_{z₁}) ; prisonAtInfinity_of_onLine ; prisonAtInfinity_of_le_half : tout zéro avec β ≤ 1/2 est prisonnier à l'infini de la Tour d'un zéro en ligne ; onLine_of_prisonAtInfinity_pair : premier zéro en ligne, si w ET son miroir sont prisonniers ⟹ w en ligne (la symétrie miroir ferme au centre). Auteur : aucun énoncé sur la Tour d'un miroir DISTINCT (faux sauf sur la ligne, « à ne pas implémenter »).
ÉQUIVALENT-À-RH (COMPILÉ, non dérivé) : towerSymmetric_all_iff_riemannHypothesis ; prisonAtInfinity_iff_riemannHypothesis (pour le premier zéro, ON, plus bas) ; underLineScale_iff_riemannHypothesis (toute Tour sous x^{1/2} à l'infini ⟺ RH).
sameHeight_passage_profile : passage de même hauteur : arrivée strictement à droite ; un extrême hors ligne ; Tour d'arrivée dépasse celle de départ en des premiers arbitrairement grands et n'est pas prisonnière ; contacts emboîtés ; pas inchangé ; le départ n'est jamais un zéro engagé (si atteint verticalement il est <1/2) — « l'unique configuration restante ».
Pas de AXIOME/SORRY (non déclaré explicitement ; #print axioms pour 6 théorèmes).

======================================================================
## 6. SpontaneousRegimeBreak.lean  (299 lignes)  [E140, auteur 2026-10-01]
Rôle : test de rupture spontanée du régime engagé : « en ligne engagé ⟹ en ligne » (ne plus chercher « hors ligne ⟹ contradiction »). Localise le premier changement éventuel (T0,1/2)→(T1,β1<1/2)→(T1,1−β1). Aucune prémisse ajoutée ; aucune `def` de prémisse.
CONTRAINTES / RIGIDITÉS (COMPILÉ)
- engaged_departure_radial_zero : pour un ON, toutes les transformations définies sur le membre seul ont composante radiale nulle (miroir = membre, poussée horizontale nulle, log du facteur radial nul, contacts = Tour de ligne, phase = phase de ligne, memberStep = 1, lineValue(T)=0).
- grammar_event_reads_no_radial : l'événement suivant est fonction du RANG seul (rang +1 ; événement premier du raccord = primalEventAt(rang+1) ; premier partagé = expectedMinimumPrime du départ). Aucune β n'y figure. [a,d : événement premier = fonction du rang, indépendante de β]
- arrival_radial_readings : sur un passage parti de la ligne, contacts d'arrivée = contacts de ligne × facteur radial ; excès de transition − poussée de hauteur = −T'·log(facteur radial) ; facteur radial = 1, memberStep=1, excès neutre, puissance radiale du premier partagé (occurrence^{β−1/2}) = 1 : tous ⟺ arrivée en ligne.
- engaged_successor_function : il existe G : ℝ → ℝ×ℝ donnant (T_arrivée, β_arrivée) depuis T_départ seul pour tout passage parti de la ligne (fonction écrite par zêta ; existence, pas calcul).
- radial_generator_test : « seule la hauteur évolue sur un passage vertical parti de la ligne » ⟺ composante radiale de G = 1/2 à chaque hauteur engagée.
- engaged_persists_of_generator_fixes_line ; line_invariant_of_radial_preserving_law : SI une loi F(T,β,événement) donne β d'arrivée et préserve β=1/2, ALORS tout membre au-dessus d'un membre engagé est en ligne, atteint et quitté verticalement (hypothèses du théorème : prémisses de l'implication, non démontrées).
- radial_preserving_law_of_riemannHypothesis : borne : une telle loi est nécessaire (existe sous RH) ; la poser réinjecte la cible : elle doit être calculée, pas posée.
- engagedBreakWorld_line_then_twins : monde de contrôle ζ(s)·ζ(s∓δ−iτ)·ζ(s∓δ+iτ) : mêmes premiers (negLogDeriv_zeta_complex_shift ; complex_shift_weight_ne_zero_iff : support arithmétique = celui de Λ pour tout décalage complexe), garde chaque zéro en ligne de ζ, porte deux jumeaux hors ligne (1/2±δ) à la hauteur T+τ > T. Donc « ON puis jumeaux OFF plus haut » est compatible avec les premiers (monde contrôle) — le test « en ligne ⟹ en ligne » n'est pas trivial. (Le monde ζ(s−δ)ζ(s+δ) n'a aucun membre en ligne, ne teste donc pas.)
OUVERT : « la fonction G de §4 fixe la ligne » = la loi « seule la hauteur évolue » : nécessaire, NON dérivée. Aucun mécanisme §1–§3 ne calcule G (§1 préserve le zéro radial mais ne sort pas du départ ; §2 ne lit pas β ; §3 lit β sur l'arrivée).
Pas de AXIOME/SORRY.

======================================================================
## 7. DiagonalPassage.lean  (289 lignes)  [auteur 2026-09-30]
Rôle : traite le passage vertical diagonal (T,1/2)→(T',β'<1/2), T'>T ; pose toutes les quantités du passage sur les mêmes deux membres ; question : existe-t-il une quantité déterminée par ΔT que Δβ≠0 modifierait ? Correction auteur de RegimeTrigger/ConstraintPacket (qui caractérisent, ne produisent pas de cause).
RIGIDITÉS (COMPILÉ)
- contact_eq_line_mul_radial : tout contact de tout membre = contact de la Tour de LIGNE à sa hauteur (lineContact T k, fonction de T seul) × facteur radial UNIQUE pour toute la Tour (radialFactor).
- radialFactor_eq_one_iff / radialFactor_gt_one_iff / radialFactor_lt_one_iff : facteur = 1 ⟺ en ligne ; >1 sous la ligne ; <1 au-dessus. linePhase_lt_phase_iff, phase_lt_linePhase_iff (phase au-dessus de la phase de ligne ⟺ sous la ligne).
- contacts_height_determined_iff_onLine ; vertical_exhausts_iff_arrival_onLine : les contacts d'un membre sont ceux que la hauteur seule détermine ⟺ le membre est en ligne ; sur un passage vertical : contacts d'arrivée « déterminés par la hauteur seule » ⟺ arrivée en ligne. [(b) lecture de l'écart donne la hauteur seule ⟺ ON]
GARDE : height_determined_radial_blind / radial_sensitive_not_height_determined : tautologie fonctionnelle (une fonction de T seul ne voit pas un déplacement radial) ; n'exclut AUCUNE loi couplée Q(T,β) ; ne réfute pas la recherche d'une loi de transition conservant r=1.
Détecteur pendant le passage : lineValue_ne_zero_between ; lineValue_sign_constant_between : strictement entre les deux hauteurs d'un passage, lineValue ne s'annule pas et garde un signe constant (car sinon zéro en ligne intermédiaire contredirait la consécutivité).
diagonal_from_line_ledger : registre complet d'un passage diagonal parti de la ligne : ΔT>0, Δβ<0 ; pas de l'arrivée = π/T' strictement contracté (déterminé par T seul) ; contacts du départ = Tour de ligne ; contacts d'arrivée = Tour de ligne(T') × facteur>1, miroir ×<1 ; phase d'arrivée > phase de ligne ; poids x^{β'}/‖ρ'‖ avec x^{β'}<x^{1/2} (x>1) ; lineValue s'annule au départ et nulle part strictement entre ; raccord grammatical existe, événement = celui que les zéros reconstruisent, l'histoire première gagne exactement cet événement ; reste arithmétique = reste spectral (exactRemainder = spectralRemainder pour N ≥ 2) ; écart au tout-en-ligne non nul. regime_entry_diagonal_ledger : sur V,V,H, le passage médian porte ce registre.
OUVERT (borne compilée) : « contacts d'arrivée déterminés par T seul » ⟺ arrivée en ligne ; aucune loi des bases ne fournit le membre gauche : il manque une loi de transition indépendante qui conserve r=1 de T à T'.
Pas de AXIOME/SORRY.

======================================================================
## 8. RegimeTower.lean  (263 lignes)  [auteur 2026-09-30]
Rôle : lit le régime (vertical/horizontal) sur le déplacement de la Tour (pas π/T, translation de grille) ; sur la ligne, la poussée horizontale est nulle donc la poussée est verticale. En-tête : aucun sorry/admit/axiome/prémisse. Borne dite : lire le régime sur la Tour ne l'interdit pas (valable hors ligne aussi) ; l'impossibilité de l'entrée horizontale reste `riemannHypothesis_iff_no_regimeEntry`.
RIGIDITÉS (COMPILÉ)
- towerPitch_eq_contacts / towerPitch_radial_blind : le pas de la Tour (π/T) = écart logarithmique entre deux contacts consécutifs ; β n'entre PAS dans le pas (même T ⟹ même pas). [(b) la lecture de l'écart donne la hauteur seule]
- towerPitch_lt_iff : pas strictement contracté ⟺ hauteur avance strictement ; towerPitch_eq_iff : pas conservé ⟺ même hauteur.
- rigid_translation_of_sameHeight_radial_lt : à même T, un déplacement radial β_z<β_w translate rigidement tous les contacts par un facteur unique 0<c<1.
- no_rigid_translation_of_height_ne : à hauteurs différentes, AUCUNE translation rigide ne relie les deux grilles (le rapport dépend du rang).
- horizontal_iff_pitch_kept ; vertical_iff_pitch_contracts ; horizontal_tower_translation ; horizontal_iff_tower_translation ; vertical_iff_no_tower_translation : sur tout passage : horizontal ⟺ pas conservé ⟺ grille d'entrée = translatée rigide de la grille de sortie ; vertical ⟺ pas contracté ⟺ pas de translation rigide. Le régime se lit sur les contacts seuls.
- regime_entry_read_on_towers : à une jonction V→H sur m : pas contracté en arrivant, puis conservé, contacts translatés par c∈]0,1[, β_m<1/2.
- onLine_horizontal_push_zero : sur la ligne, miroir = membre, Δβ=0, Δφ=0, contacts identiques, terme explicite identique, action énergétique horizontale nulle pour tout q.
- onLine_passage_vertical : tout passage entre deux membres en ligne est vertical ; onLine_passage_vertical_signature : signature complète (pas contracté, pas de translation rigide, raccord orienté dès T≥2, passage séparé par un préfixe) ; onLine_exit : sortie d'un en-ligne = verticale, ou horizontale vers β>1/2 ; onLine_entry : arrivée sur un en-ligne = verticale, ou horizontale depuis β<1/2.
Pas de AXIOME/SORRY.

======================================================================
## 9. AnchorStructure.lean  (253 lignes)  [auteur 2026-10-08, directive six points, point 1]
Rôle : déduction structurelle de l'ANCRE ON (β du premier zéro canonique = 1/2) SOUS une hypothèse d'unicité nommée ; sépare la déduction compilée de la certification analytique de l'hypothèse (E185, Arb, hors Lean ; obligation 1 de Terminal/DemonstrationChain.lean).
RIGIDITÉS (COMPILÉ, sous hypothèse hU)
- Hypothèse nommée : hU : ∃! w : TrueZero, T_w ≤ 15 (un seul membre de la moitié supérieure à hauteur ≤ 15). OUVERT / certifié hors Lean (E185). La valeur `upperCountWithMultiplicity 15 = 1` n'est PAS démontrée dans Lean.
- mirror_mem_band : le miroir garde la hauteur donc reste dans la bande ; mirror_eq_self_of_unique_band : l'unicité impose miroir = membre ; onLine_of_mirror_eq_self (miroir = soi ⟹ β = 1/2) ; onLine_of_unique_band ; no_predecessor_of_unique_band ; unique_band_eq_canonical_one (le membre unique est canonicalZero 1) ; anchor_of_unique_band (hU ⟹ β(canonicalZero 1)=1/2) ; anchor_of_unique_band_any (toute hauteur T, le seuil 15 n'y joue aucun rôle) ; canonical_one_of_unique_band.
- Comptage avec multiplicité : upperWindow, upperCountWithMultiplicity ; mem_upperWindow_iff (points comptés ↔ TrueZero) ; unique_band_of_count_one (comptage = 1 ⟹ existence/unicité) ; simple_of_count_one (le membre est simple) ; anchor_of_count_one (comptage(15)=1 ⟹ ancre) ; upperCount_open_le_closed ; upperCount_closed_eq_open_of_no_boundary ; upperCount_mono (conventions de frontières).
Pertinence : l'ancre est la première pierre de la chaîne ON (hAnchor de GapDemandStability) : un ZÉRO unique dans une bande = son propre miroir = ON (rigidité miroir/unicité). Ne donne que le premier membre.
Pas de AXIOME/SORRY (en-tête : aucun sorry/admit/axiome nouveau ; #print axioms pour 10 théorèmes).

======================================================================
## 10. VerticalEnergyPush.lean  (239 lignes)  [2026-09-28]
Rôle : « poussée verticale » comme SIGNE de l'énergie ‖zeroTerm z q‖ = q^β/‖ρ‖ le long de la chaîne. Thèse auteur : les zéros en ligne n'ont aucune force horizontale ; leur Tour émet une énergie qui « repousse » le zéro suivant plus haut. Verdict honnête de l'en-tête : AUCUNE contradiction inconditionnelle ; décider que le signe ne s'inverse jamais est exactement RH.
THÉORÈMES (COMPILÉ)
- zeroPoint_norm_sq (‖ρ‖² = β² + T²) ; zeroPoint_norm_lt_of_height_lt ; zeroPoint_norm_eq_of_eq.
- V1 amplitude_lt_of_height_lt / onLine_amplitude_lt_of_height_lt : à même β, la Tour la plus HAUTE porte strictement MOINS d'énergie en tout q>0 : l'énergie DÉCROÎT le long de la chaîne verticale ON (strict).
- V2 amplitude_inverts_of_radial_lt : si β_e<β_l (quelle que soit la hauteur), il existe q₀≥1 tel que pour q>q₀ la Tour LATER porte strictement PLUS d'énergie ; inconditionnel.
- V3 sameHeight_amplitude_inverts_at_primes / _at_raccords : à même T≥2 et β_e<β_l, LATER domine EARLIER en tout q≥2, donc aux deux raccords Occ(l), p_min(l). Hypothèse numérique 2≤T (« aucun zéro non trivial n'a T<14 », fait NON compilé dans la base), explicite, jamais une prémisse RH.
- V4 passage_energy_sign_dichotomy : sur tout passage : ou bien T progresse, ou bien (même T) l'énergie s'inverse au-delà d'un seuil. Inconditionnel (ordre lexicographique de la base).
ÉQUIVALENT-À-RH : V5 `PVerticalEnergyPush` (« sur tout passage, en tout q≥1, l'énergie ne croît pas ») annoncé « ↔ RH, reformulation étiquetée jamais réduction » ; remplace le résidu `PEnergyBalanceAtRaccords` (deux égalités d'amplitude aux raccords) par un signe strict. ATTENTION : la section V5 de CE fichier est vide (aucun énoncé, juste le commentaire) : ni la définition ni l'équivalence ne figurent ici (voir CONTRADICTIONS/TROUS). Rappel via grep : `PVerticalEnergyPush ↔ RH` est cité par SuccessionInvariants.lean (ligne 8), `PEnergyBalanceAtRaccords ↔ RH` dans HorizontalExclusion.lean (cité par GeometricEnergyRaccord.lean:25).
Pertinence pour (e) : l'énergie des Tours ON décroît strictement (pas une croissance de fréquence) ; la « fréquence » T croît via l'ordre lexicographique (passage vertical) mais c'est le SIGNE de l'énergie qui est établi, pas la croissance stricte de T.
Pas de AXIOME/SORRY.

======================================================================
## 11. TwoGapWindow.lean  (221 lignes)  [E231–E238, 2026-10-13]
Rôle : identités exactes sur la fenêtre canonique a→e→l→b (paire miroir centrale 1/2±d+iT, trois premiers consécutifs p<q<r, deux écarts) : déformation de paire, charge, déterminant, battements, Gram eulérien. « Toutes valent pour toute profondeur d ; aucune n'exclut la paire. » Aucun sorry/admit/axiome/hypothèse de ligne.
THÉORÈMES (COMPILÉ) — chacun dit ce qu'une lecture voit/ne voit pas
- pair_integrand_re : intégrande du canal de Chebyshev de la paire = −4 x^{−1/2} cos(T log x) cosh(d log x).
- gapPairDeformation_eq_sub (D_d = G_d − G_0) ; gapPairDeformation_even (paire en d : la déformation ne voit que |d|) ; gapPairDeformation_zero.
- gapPairDeformation_nonpos_of_cos_nonneg / _nonneg_of_cos_nonpos / _neg_of_cos_pos : le SIGNE de la déformation est opposé à celui de cos(T log x) sur tout intervalle entre deux annulations ; fixé par la PHASE (hauteur), jamais par l'arithmétique de l'écart (strict pour d≠0, 1≤a<b).
- windowChargeLog_ne_zero : log(q²/(pr)) ≠ 0 pour trois premiers distincts (factorisation unique, via fibre_charge_eq_one_iff) ; windowCharge_log_eq_zero_iff : d·log(q²/(pr)) = 0 ⟺ d = 0. RIGIDITÉ : la charge est une LECTURE de d (profondeur β−1/2) — mais « aucune identité de la base ne la fixe » (ne dit pas que l'on peut la lire depuis les écarts seuls).
- twoGapDet_self (det = 0 pour s=t) ; twoGapDet_swap (antisymétrique par échange des membres) ; twoGap_reading_swap_blind : la lecture arithmétique d'une fibre (formule explicite, somme des colonnes) est invariante par l'échange des deux membres miroirs alors que le déterminant change de signe : la lecture arithmétique ne voit pas le signe. NO-GO (pour une orientation d ↦ −d).
- mirror_beat_modulus : ‖x^ρ‖·‖x^{1−ρ̄}‖ = x pour toute profondeur (battement aveugle à d) ; pair_modulus_sum : somme des modules = 2√x cosh(d log x), paire en d.
- weighted_gram_nonneg : Σ w_n‖f_n‖² ≥ 0 pour poids ≥0 ; vraie pour Λ et pour les poids du monde témoin Λ(n)(n^δ+n^{−δ}) (shiftedWorld_weight_ge) : la positivité eulérienne ne sépare pas.
Statut global : aucune prémisse ouverte ; tout est identité ou no-go de lecture. Pas de AXIOME/SORRY.

======================================================================
## 12. WindowProgression.lean  (212 lignes)  [E175, 2026-10-05]
Rôle : fenêtre de m transitions = m+1 membres = m+1 occurrences p_n..p_{n+m} (indexée p_0=2) : (1) progression première minimale, (2) phase, (3) hauteur. Portée : bornes premières et identités ; aucun énoncé ne borne le nombre de passages de même hauteur d'une fenêtre. Aucun sorry/admit/axiome.
THÉORÈMES (COMPILÉ)
- goodMod6_step_ge_two ; primeAtRank_gap_pair_ge_six : deux écarts consécutifs entre premiers >3 font au moins 6 (g_n+g_{n+1} ≥ 6, sans alternance stricte supposée) ; primeAtRank_even_window_ge ; primeAtRank_window_ge_three_mul (m pair : p_{n+m}−p_n ≥ 3m) ; primeAtRank_window_odd_ge (m impair : ≥ 3m−1). [(c) bornes discrètes sur les écarts premiers : plancher]
- gapClass6_residue_transition : classe d'écart mod 6 = transition de résidus (2 ⟺ 5→1 ; 4 ⟺ 1→5 ; 0 ⟺ même résidu).
- primeGapLogRatio_window_sum : somme des progressions logarithmiques d'une fenêtre télescope (= log p_{n+m} − log p_n) ; primeWindow_log_ge / primeWindow_ratio_sum_ge : plancher log(p_{n+m}/p_n) ≥ log(1+3m/p_n) (m pair).
- phaseIncrement_pos : T·log(p_{k+1}/p_k) > 0 ; sameHeight_phase_progress : sur un passage de même hauteur la phase avance strictement alors que la hauteur n'avance pas (progression de PHASE, pas de hauteur) ; chain_phase_window_floor : somme des progressions de phase d'une chaîne paire ≥ c·log(1+3m/p_0) pour toute hauteur minimale c.
- window_height_split ; window_passage_count ; window_abel_any_heights : identité d'Abel pour TOUTE suite de hauteurs (constante comprise) ; window_abel_all_sameHeight : la suite constante la vérifie : « la progression première minimale ne fixe aucune progression de hauteur minimale ».
NO-GO (explicite) : les premiers n'exigent AUCUNE progression de hauteur (pertinent contre (e)).
Pas de AXIOME/SORRY.

======================================================================
## 13. EventHeightProgression.lean  (200 lignes)  [auteur 2026-09-25]
Rôle : déplie ce que le code dit de « EV = EV+1 » (index zéro-source nZeroSourceIndex, +1 sur tout passage) et de la progression de la hauteur T ; compare la grammaire des MEMBRES (rang lexicographique hauteur puis β) et la grammaire des HAUTEURS (une hauteur = un événement ; deux membres de même hauteur portent même événement et même premier).
THÉORÈMES (COMPILÉ)
- passage_event_increment : sur tout passage, index +1 ; occurrence de sortie = premier minimal attendu de l'entrée ; occurrence strictement croissante (que la hauteur avance ou non).
- passage_height_lt_of_onLine : deux membres consécutifs en ligne ont des hauteurs STRICTEMENT croissantes. [(e) sur la ligne, l'événement force la progression de T] ; passage_height_lt_of_riemannHypothesis (sous RH tout passage fait progresser T) ; nullPassage_offLine : un passage de même hauteur a une extrémité hors ligne.
- off_event_increment_without_height : un hors-ligne produit un passage réel avec index+1, occurrence qui avance, hauteur qui N'avance PAS.
- heightEventIndex_le_sourceIndex ; sourceIndex_eq_heightEventIndex_of_riemannHypothesis (sous RH les deux index coïncident : la hauteur détermine le membre) ; off_heightEventIndex_lt_sourceIndex ; off_mirror_two_grammars (miroir d'un hors-ligne : même événement de hauteur et même premier par hauteurs, mais occurrence par membres distincte).
ÉQUIVALENT-À-RH (annoncés en prose, NON présents dans ce fichier) : grammarsAgree_iff_riemannHypothesis, occurrences_agree_iff_riemannHypothesis, heightProgression_iff_riemannHypothesis (exiger la progression de T sur tout passage ⟺ RH), offPassages_heightProgression_iff_riemannHypothesis. Le grep (lecture seule) ne les trouve que cités en prose (GrammarForcesStop.lean:15, TwoClocks.lean) : leur définition n'est pas dans ce fichier (voir TROUS).
Pas de AXIOME/SORRY.

======================================================================
## 14. PairInteraction.lean  (194 lignes)  [E160, auteur 2026-10-03]
Rôle : les deux continuations de la configuration dégénérée (double en ligne de hauteur T) : radiale (paire 1/2±d+iT) et verticale (paire 1/2+i(T±h)), courbures de signes opposés (E159) ; question : le changement d'INTERACTION avec les Tours déjà engagées porte-t-il une orientation que la contribution propre perd ? Réponse : NON. Aucun sorry/axiome/prémisse.
THÉORÈMES (COMPILÉ)
- towerInteraction (terme croisé Re(u v̄)) ; interaction_change_radial / _vertical / _family : le changement d'interaction d'une continuation avec TOUTE Tour (ou famille finie) = courbure de la continuation × interaction du double avec la Tour.
- pairOverDouble_even ; interaction_change_even : la continuation radiale est un ensemble symétrique : toute lecture propre ou croisée est paire en la profondeur d ; aucune orientation d↦−d à lire. NO-GO d'orientation.
- interaction_changes_opposite : les deux continuations changent l'interaction avec une même Tour en sens opposés ou pas du tout.
- referenceCross_eq : interaction double↔Tour engagée (T',d') = q^{1+d'}·cos((T−T')log q) ; referenceCross_sign_changes : pour T≠T', le signe change arbitrairement loin : fixé par une phase relative, pas par la continuation.
- self_energy_order : seul terme de signe fixe : le terme propre : ‖continuation radiale‖ ≥ ‖double‖ ≥ ‖continuation verticale‖ (paquet de hauteur).
- lineSplitCurvature_ge_neg_four (courbure verticale ∈ [−4,0] à tout horizon) ; radialCurvature_unbounded (courbure radiale non bornée pour d≠0) : asymétrie de croissance ; en faire une loi « revient à borner le reste (anti-circularité) ».
Borne : identités algébriques valables pour toute famille de Tours, sans donnée arithmétique, donc vraies dans tout monde témoin ; l'interaction ne sélectionne aucune continuation. 
Pas de AXIOME/SORRY.

======================================================================
## 15. MirrorGroupNonCompensation.lean  (183 lignes)  [auteur 2026-10-11 ; §6 « voie H5 » 2026-10-19]
Rôle : « la disqualification du zéro OFF β<1/2 passe par son miroir » : sur un groupe FINI de zéros suivants ]H,H''], la contribution du miroir n'est compensée par aucun autre membre ; canal lissé (seule représentation démontrée). « Tout est démontré (axiomes standard). La borne d'exposant < 1−β_l de R−Q_{H''} n'est PAS démontrée. »
THÉORÈMES (COMPILÉ)
- group_finite : les points de hauteur absolue ≤ H'' sont en nombre fini. consumed_residual_split : R − P_H = G_{H,H''} + Q_{H''} (identité ; P_H = historique ON consommé).
- mirror_group_not_compensated : si H<T_z≤H'' et β_z<1/2, aucune borne C·x^θ avec θ<1−β_z ne tient pour la somme du groupe ]H,H''] : le miroir (β*=1−β_z, même hauteur) n'est compensé par aucun autre membre (positions, multiplicités et phases quelconques) ; lecture du pôle.
- group_noncompensation_closes : sous historique ON jusqu'à H, membre bas z de hauteur >H, si R−Q_{H''} est borné par C·x^θ (θ<1−β_z, H''≥T_z) ⟹ contradiction (False).
- group_residual_linear : borne DÉMONTRÉE de R−Q_{H''} : exposant 1 seulement (1−β_l<1 : insuffisant). OUVERT : exposant <1−β_l non démontré.
- remainder_sub_tail_eq_preceding : R − Q_{H''} = P_{H''} (somme finie des membres de hauteur ≤H'', contient le miroir) : le but « R−Q sous C x^θ » n'est pas une majoration indépendante. mirror_closes_of_remainder_growth (forme indépendante, premiers seuls : une borne C x^θ du reste lissé avec θ<1−β_z est impossible, via radial_le_of_remainder_growth appliqué au miroir).
- Voie H5 (« triple (H'',θ,C) ») : h5_triple_below_arrival (SOUS la hauteur d'arrivée H''=T_e, historique ON, le triple existe à θ=1/2, C=budget) ; h5_triple_below_arrival_exponent ; h5_triple_impossible_above_arrival (H''≥T_l : le triple n'existe JAMAIS sous β_l<1/2) ; h5_gap_is_mirror_fiber (ce qui sépare est exactement la fibre ]T_e,H''] qui contient l et l*). RÉFUTATION/NO-GO : la voie H5 n'est pas une voie de fermeture : son hypothèse est fausse là où elle fermerait, vraie là où elle ne ferme pas.
Pertinence (a)(d) : le miroir (l*) d'un OFF est lu par le groupe fini suivant ; seul le reste discret des premiers (R) est en jeu.
Pas de AXIOME/SORRY (axiomes standard déclarés).

======================================================================
## 16. EngagedProgression.lean  (173 lignes)  [auteur 2026-09-30]
Rôle : « inversion » : partir uniquement de l'état engagé (β=1/2), appliquer uniquement les lois de progression disponibles jusqu'à la hauteur suivante, et voir si elles possèdent un terme capable de créer Δβ≠0. Aucune hypothèse ne pose un hors-ligne ; aucun sorry/admit/axiome/prémisse.
RIGIDITÉS (COMPILÉ)
- EngagedState (structure) / engagedState_iff_onLine : en ligne, miroir=membre, poussée horizontale nulle, contacts = Tour de ligne (déterminés par T seul), facteur radial 1, lineValue(T)=0 ⟺ en ligne.
- passage_successor_unique : le membre suivant est UNIQUE (deux passages de même départ ont la même arrivée). engaged_successor_determined_by_height : depuis un membre en ligne, le membre suivant est une fonction de la HAUTEUR de départ seule. [(b)]
- one_le_radialFactor_of_le_half.
THÉORÈME clé engaged_progression (neuf points simultanés) : depuis un membre ON atteint verticalement : (1) le passage sortant est vertical jamais horizontal ; (2) rang +1 ; (3) pas contracté = π/T' ; (4) contacts d'arrivée = Tour de ligne(T') × facteur radial ; (5) lineValue ne s'annule nulle part strictement entre les deux hauteurs ; (6) événement premier reproduit au raccord ; (7) raccord orienté dès T≥2 ; (8) sur β : une seule inégalité β' ≤ 1/2, facteur radial ≥ 1 ; (9) β' = 1/2 ⟺ facteur radial 1 ⟺ la fibre de T' est réduite à l'arrivée ⟺ tout passage sortant est vertical.
- engaged_propagates : pas de propagation : depuis l'état engagé, si la fibre de la hauteur suivante est réduite à un membre, le suivant est engagé, atteint verticalement, et son passage sortant est vertical. PRÉMISSE (hFibre) = fibre singleton (⟺ ON à l'arrivée) : non dérivée.
Borne compilée : « les lois de progression disponibles donnent Δβ ≤ 0 ; aucune ne donne Δβ ≥ 0 » : aucun terme créateur de Δβ≠0 n'est trouvé, mais aucun terme qui le PROHIBE non plus ; Δβ=0 ⟺ fibre suivante réduite à un membre.
Pas de AXIOME/SORRY.

======================================================================
## 17. OccupiedFrequency.lean  (166 lignes)  [auteur 2026-10-16]
Rôle : « la fréquence est déjà occupée : le signal ON prend la place ». Citation de l'auteur : raisonner dans le sens premiers/écarts exacts ⟶ fréquences engendrées ⟶ point de rencontre de chacune ⟶ position du zéro ; la fréquence (hauteur) attendue est DÉJÀ PRISE par les zéros ON ; on ne peut définir un OFF qu'en dessous (β<1/2), car β>1/2 est exclu par le miroir. Sens unique : rien ne part d'un zéro supposé vers ses effets. Dépend de CoupleLock (verrou du couple).
DÉFINITIONS : FrequencyOccupied T (un signal ON existe à la hauteur T) ; OneSignalPerFrequency (à fréquence égale, deux signaux partagent leur point de rencontre d'indice 0 : « les écarts des premiers imposent, à chaque fréquence, les points de passage obligés ») ; FrequencyTaken w.
RIGIDITÉS (COMPILÉ)
- occupied_signal_meeting_points : le signal ON d'une fréquence occupée a ses rencontres exactement aux positions de la ligne (contactMinusAt z k = lineContact T k).
- onLine_of_occupied (sous OneSignalPerFrequency + verrou du couple radial_of_meeting_point : une rencontre commune à fréquence égale fixe β) ; no_off_at_occupied_frequency ; off_frequency_unoccupied : la fréquence d'un OFF n'est pas occupée.
- upper_has_lower_at_same_frequency ; only_low_candidate : le côté haut est exclu par son miroir ; le seul candidat OFF est β<1/2. [(d)]
- onLine_of_frequencyTaken ; frequencyTaken_iff_onLine (fréquence prise ⟺ en ligne) ; frequencyTaken_closes (signal d'amplitude strictement décroissante exclu dès que sa fréquence est prise par un ON dont il partage le point de rencontre).
ÉQUIVALENT-À-RH (COMPILÉ, non dérivé) : oneSignalPerFrequency_iff_riemannHypothesis ; frequencyTaken_law_iff_riemannHypothesis ; riemannHypothesis_of_occupied_and_one_signal (toutes les fréquences occupées ∧ un seul signal par fréquence ⟹ RH).
OUVERT (cité en fin d'en-tête, ce qui reste à écrire « du côté des premiers ») : que les signaux des écarts exacts n'engendrent AUCUNE fréquence dont le point de rencontre serait en dessous d'1/2, c.-à-d. que la fréquence du zéro suivant est prise par le signal ON de la courbe des premiers (but de la chaîne : `off_signal_amplitude_incompatible`). C'est exactement le chaînon manquant (c) : identifiabilité d'un signal depuis les seuls écarts premiers.
Pas de AXIOME/SORRY.

======================================================================
## 18. FrequencyCascadeStability.lean  (154 lignes)  [auteur 2026-10-19]
Rôle : demande de l'auteur « le zéro suivant est strictement supérieur en fréquence au précédent, et le suivant idem, à l'infini ; les hauteurs augmentent sur la ligne » ; les zéros forment un ensemble cohérent et stable ; « toute intrusion ou miroir détruit la stabilité ». Compilé sur les vrais zéros seulement (énumération canonique canonicalZero). C'EST LE FICHIER QUI EXPRIME `ExpectedFrequencyRises` sous forme de cascade.
THÉORÈMES (COMPILÉ)
- frequency_never_decreases : la fréquence (hauteur) ne recule jamais le long de la suite canonique (toute β) [non-décroissance, inconditionnel].
- canonicalStep ; passage_is_canonicalStep (tout passage dont le départ est un vrai zéro est un pas canonique).
- frequency_cascade_continues_from_engaged : si le zéro de rang n+1 est ON et atteint en montant, le pas suivant monte encore (via engaged_regime_kept).
- strict_frequency_step_onLine ; strict_frequency_cascade_onLine : sur des zéros ON à tout rang, la fréquence du zéro suivant est strictement supérieure, à l'infini. [(e) croissance stricte SOUS hypothèse hOn : tout zéro ON]
- zero_linked_to_both_neighbours : prédécesseur et successeur uniques ; la hauteur du précédent se lit depuis la sienne via cascadeIncrement (π/T_e = π/T_l − incrément) et celle du suivant par π/T_s = π/T_l + incrément (identités de lecture, next_zero_reads_previous).
- mirror_breaks_frequency_cascade : un seul zéro hors ligne force deux rangs consécutifs à la même hauteur ; mirror_placed_unequally ; mirror_creates_instability (insertTwo_not_reconstruct, déjà compilé).
ÉQUIVALENT-À-RH : strict_frequency_cascade_iff_riemannHypothesis : « pour tout n≥1 : T(canonicalZero n) < T(canonicalZero (n+1)) » ⟺ RH. => ExpectedFrequencyRises, vue ici comme face de la clé : elle ne peut pas servir d'entrée de la preuve.
OUVERT (portée dite) : la cascade stricte à tout rang n'est pas démontrée : elle a la force de RH. Ce qui est démontré : non-décroissance, continuation depuis un engagé, liaison aux deux voisins, rupture par un miroir.
Pas de AXIOME/SORRY.

======================================================================
## 19. CompensationRigidity.lean  (137 lignes)  [E137bis, auteur 2026-10-03]
Rôle : flèche consolidée écart exact g = 6a + r → demande exacte de la marche (poids du premier atteint − avance du fond) → réponse collective de toutes les Tours → diagonale (énergies individuelles) et croisés → dette d'un OFF. Borne : la rigidité de compensation est l'unicité de la représentation spectrale ; un hors-ligne laisse une dette visible dans l'exposant du reste ; ne dit PAS que l'exposant du reste vaut 1/2 (riemannHypothesis_iff_remainderExponent_eq_half). Aucun sorry/axiome/prémisse.
THÉORÈMES (COMPILÉ)
- pure_step_weight_sum / pure_step_demand : entre deux premiers consécutifs p<q sans puissance de premier intercalée, la somme des poids Λ = log q ; la demande exacte de la marche = poids du premier atteint moins l'avance du fond ; pure_step_demand_magnitude : l'écart y entre par sa magnitude et sa classe (g = 6⌊g/6⌋ + g mod 6). [(c) lecture discrète de l'écart premier dans la demande]
- remainderBetween_eq_spectral, complementBetween_forced (mentionnés « déjà compilés ») : la réponse collective est forcée par la demande.
- stepDiagonal / stepCross : response_sq_eq_diagonal_add_cross ; stepCross_eq_offDiagonal ; stepCross_forced_by_demand (croisés = demande² − diagonale) ; stepCross_neg_iff (compensation nette ⟺ diagonale > demande²) ; stepCross_nonneg_of_aligned ; stepDiagonal_sign_invariant : la diagonale ne voit pas les compensations (signes).
- off_debt_visible_in_exponent : un membre hors ligne force remainderExponent θ* > 1/2 (via mirror_pair_exponent_le_remainderExponent) ; compensation_closure_verdict : pour toute représentation spectrale du reste exact, un OFF garde un poids non nul hors ligne (aucune réorganisation ne l'efface) ET θ*>1/2.
OUVERT : θ* = 1/2 ⟺ RH (riemannHypothesis_iff_remainderExponent_eq_half) n'est pas dans ce fichier : cité seulement.
Pas de AXIOME/SORRY.

======================================================================
## 20. CascadeContinuation.lean  (124 lignes)  [auteur 2026-10-19, vingt-troisième message]
Rôle : la rupture vue au pas suivant : une rupture horizontale (précédent ON, suivant OFF) affecterait toute la cascade ; chercher la contradiction globale ; identifier une propriété de cohérence prouvée pour l'ensemble authentique que violerait une première arrivée hors ligne. Sur passages réels.
THÉORÈMES (COMPILÉ)
- cascade_step_rises_iff : sur un pas q, les décalages d'entrelacement interlacingOffset décroissent strictement à un indice ⟺ le pas monte (vertical) ; lecture de la fréquence par l'entrelacement (interlacing_frequency_reading : π/T_e − π/T_l = décalage).
- engaged_cascade_continues : depuis un ON atteint en montant, la cascade continue à tout indice (par engaged_regime_kept).
- low_arrival_freezes_cascade : une première arrivée sous 1/2 GÈLE la cascade : tout passage sortant garde la hauteur, décalages constants, lecture de fréquence nulle ; low_arrival_outgoing_exists (par le successeur de fibre) : la fréquence NE continue PAS de progresser. [(d),(e)]
- cascade_continuation_closes : si un pas qui quitte l'arrivée continue la cascade à UN indice, la condition réduite (∃ k, radialShiftAt ≤ 0) est satisfaite ; cascade_continuation_iff : équivalence exacte sous un départ ON : condition réduite ⟺ tout pas sortant continue la cascade à tout indice.
Portée (dite) : réécriture exacte de la condition dans la langue de la cascade ; ni plus faible ni plus forte ; quantifiée, force de RH (utilise one_sided_iff_onLine d'un autre fichier).
Pas de AXIOME/SORRY.

======================================================================
## 21. ZeroFreeRegionBand.lean  (97 lignes)
Rôle : région sans zéro inconditionnelle (de la Vallée Poussin-type, port PNT+ de rhv3_lean `ZetaZeroFree`) appliquée aux vrais zéros ; rétrécit la bande admissible d'une première rupture de régime (membre bas et son miroir) sans fixer β=1/2. Vrai aussi dans le monde témoin ζ(s−δ)ζ(s+δ) (région sans zéro translatée) : ne sépare pas, ne ferme pas le but `:854`.
THÉORÈMES (COMPILÉ, inconditionnels)
- zeroFree_radial_upper : ∃A>0, A≤1/2, tout vrai zéro de hauteur >3 a β < 1 − A/(log T)^9 ; zeroFree_radial_lower (par le miroir) ; zeroFree_band (bande commune) ; low_member_band_of_height ; low_member_margin_pos ; tendsto_zeroFree_margin (la marge A/(log T)^9 → 0).
Hypothèse explicite : 3 < T (DemonstrationChain non importé : « module non compilé tant que ses buts sont ouverts »). Dépend de ZetaZeroFree (axiome ? non : « port PNT+ »; dépend de l'importation RHV3Lean.Objects.PerronPort.ZetaBounds ; je n'ai pas vérifié si ZetaZeroFree est prouvé ou posé comme axiome ; le fichier affirme « démontré depuis les bornes de ζ »).
Pas de AXIOME/SORRY (non déclaré explicitement dans l'en-tête ; #print axioms listés).

======================================================================
## 22. IncrementMatrix.lean  (84 lignes)  [auteur 2026-10-11 ; E199]
Rôle : matrice collective des incréments A_{i,r} = g_i(x_{r+1}) − g_i(x_r) sur une suite de coupures (événements premiers) et une famille finie de contributions (historique consommé, groupe, complément) ; deux télescopages. Aucune prémisse.
THÉORÈMES (COMPILÉ)
- incrementMatrix_row_sum (télescopage par ligne) ; incrementMatrix_col_sum ; incrementMatrix_total (composition des deux = incrément de la somme) ; incrementMatrix_col_eq_remainder (colonnes = incréments du reste dès que la famille reconstruit R aux coupures) ; incrementMatrix_compensation (indices de compensation = inégalités triangulaires) ; transmission_matrix (instance : R = P_H + fibre]H,H'] + Q_{H'}, total = R(x_K) − R(x_0)).
Note : inégalités triangulaires : mesurent la compensation, ne la bornent pas par en dessous.
Pas de AXIOME/SORRY.


======================================================================
# PERTINENT POUR LA DEMANDE

Rappel de la demande : ExpectedFrequencyRises = hauteur du zéro suivant croît STRICTEMENT à chaque passage. Éléments (a)-(e) :

(a) Domination du premier zéro ON / fréquences plus hautes
- EngagedAllConstraints.lean : prisonAtInfinity_of_le_half : tout zéro avec β ≤ 1/2 est prisonnier à l'infini de la Tour d'un zéro en ligne (COMPILÉ) ; onLine_of_prisonAtInfinity_pair : si w ET son miroir sont prisonniers du premier zéro ON, w est ON (COMPILÉ) ; prisonAtInfinity_iff_riemannHypothesis et underLineScale_iff_riemannHypothesis : « toute Tour prisonnière / sous x^{1/2} à l'infini » ⟺ RH (ÉQUIVALENT-À-RH, ne pas utiliser en entrée). engaged_step_all_constraints : tout ce qu'un pas engagé impose (symétrie du départ, T avance, β' ≤ 1/2, pas contracté, emboîtement à l'infini, écarts lus par T seule).
- VerticalEnergyPush.lean : amplitude_lt_of_height_lt / onLine_amplitude_lt_of_height_lt : à même β, la Tour la plus haute porte strictement moins d'énergie en tout q>0 ; l'énergie décroît strictement le long de la chaîne ON (COMPILÉ). amplitude_inverts_of_radial_lt et sameHeight_amplitude_inverts_at_raccords : dès que β progresse, LATER domine EARLIER à partir d'un seuil (aux raccords premiers si T≥2).
- AnchorStructure.lean : anchor_of_unique_band / anchor_of_count_one : sous hU (∃! zéro de hauteur ≤ 15), le premier zéro canonique est ON (COMPILÉ sous hypothèse ; hU certifié hors Lean). MirrorGroupNonCompensation.lean : mirror_group_not_compensated, group_noncompensation_closes (voie par le miroir sur un groupe fini ; borne d'exposant < 1−β_l du reste NON démontrée, seul l'exposant 1 l'est : group_residual_linear). FrequencyCascadeStability.lean : frequency_never_decreases (la hauteur ne recule jamais sur la suite canonique : COMPILÉ, inconditionnel).

(b) La lecture de l'écart donne la hauteur seule
- DiagonalPassage.lean : contact_eq_line_mul_radial ; radialFactor_eq_one_iff ; contacts_height_determined_iff_onLine ; vertical_exhausts_iff_arrival_onLine : les contacts d'un membre sont « déterminés par T seule » ⟺ le membre est ON. height_determined_radial_blind : une fonction de T seul ne voit pas β (tautologie, n'exclut pas une loi couplée Q(T,β)).
- RegimeTower.lean : towerPitch_radial_blind (le pas π/T ignore β) ; towerPitch_lt_iff / towerPitch_eq_iff (pas contracté ⟺ hauteur avance ; pas conservé ⟺ même hauteur) ; vertical_iff_pitch_contracts. EngagedAllConstraints.lean : gap_reading_height_only (position de Tour : écart = T(log q'−log q)/π) dans engaged_step_all_constraints. GapDemandStability.lean : window_drift_telescopes (dérive d'une fenêtre = (β−1/2)·log(p_{a+m}/p_a)) : les écarts fixent la QUANTITÉ log, le signe ne dépend que de β−1/2 ; window_drift_zero_iff ; window_drift_depends_on_budget_only. CompensationRigidity.lean : pure_step_demand_magnitude (demande exacte d'une marche : poids du premier atteint − avance du fond, écart en 6a+r). EngagedProgression.lean : engaged_successor_determined_by_height : depuis un ON, le membre suivant est fonction de la hauteur de départ seule.

(c) Identifiabilité d'un signal depuis les seuls écarts premiers (DISCRETS)
- OccupiedFrequency.lean : c'est l'énoncé le plus directement ciblé. OneSignalPerFrequency (« les écarts des premiers imposent à chaque fréquence les points de passage obligés ») + verrou du couple ⟹ onLine_of_occupied, no_off_at_occupied_frequency. MAIS OneSignalPerFrequency ⟺ RH (oneSignalPerFrequency_iff_riemannHypothesis) : c'est la face de la clé. Le CHAÎNON MANQUANT est cité en fin d'en-tête : « que les signaux des écarts exacts n'engendrent aucune fréquence dont le point de rencontre serait en dessous d'1/2 » (`off_signal_amplitude_incompatible`), NON compilé ici.
- GapDemandStability.lean : gapDemand_eq_sum (demande de chaque écart = somme des contributions locales de TOUS les vrais zéros, C126) ; WindowStable / DemandTransported / ImposedScaleStable ⟺ ON (les trois formes de stabilité) ; lois quantifiées ⟺ RH (sous hAnchor). windowDrift ne lit que β et un budget log : la lecture d'une fenêtre d'écarts DONNE β (rigidité), mais le fichier n'établit pas que les écarts (discrets) fixent cette lecture : la stabilité réclamée est une hypothèse (regime_stable_of_window etc.).
- WindowProgression.lean : bornes discrètes : primeAtRank_gap_pair_ge_six, primeAtRank_window_ge_three_mul, primeWindow_log_ge ; mais aussi window_abel_all_sameHeight : les premiers n'exigent AUCUNE progression de hauteur (NO-GO vis-à-vis de (e) par la seule arithmétique). IncrementMatrix.lean : incrementMatrix_compensation (télescopages, indices triangulaires ; ne bornent pas par en dessous). TwoGapWindow.lean : windowCharge_log_eq_zero_iff (charge = lecture de d) mais « aucune identité de la base ne la fixe » ; twoGap_reading_swap_blind (la lecture arithmétique est aveugle à l'orientation d↦−d) : NO-GO d'orientation. PairInteraction.lean : interaction_change_even : aucune orientation de profondeur dans l'interaction (même constat).

(d) Passage ON/OFF (le OFF sert l'écart par β, pas par T)
- DiagonalPassage.lean : diagonal_from_line_ledger : un passage vertical qui part de la ligne vers β'<1/2 garde TOUTES les quantités « par T » (pas π/T', lineValue sans zéro entre) et ne modifie que le facteur radial (>1). RegimeTower.lean : rigid_translation_of_sameHeight_radial_lt : à même T, un déplacement radial translate rigidement la grille de contacts (c∈]0,1[) ; no_rigid_translation_of_height_ne : à T différents, aucune translation rigide. => le OFF sert l'écart par β (translation), pas par T. horizontal_iff_tower_translation.
- RegimeTrigger.lean / RegimeChange.lean : lois de jonction junction_vertical_vertical (β=1/2), junction_vertical_horizontal (β<1/2), junction_horizontal_vertical (β>1/2) ; engaged_regime_kept (un ON atteint verticalement est quitté verticalement) ; regimeChange_offLine (tout changement de régime a lieu sur un hors-ligne) ; regime_entry_diagonal / regime_entry_from_line (une entrée horizontale est précédée d'un passage diagonal parti de la ligne) ; off_forces_regime_entry ; riemannHypothesis_iff_no_regimeEntry (ÉQUIVALENT-À-RH). fibre_multiple_iff_off, vertical_arrival_onLine_iff_fibre_singleton (fibre singleton ⟺ ON à l'arrivée).
- SpontaneousRegimeBreak.lean : engaged_departure_radial_zero ; arrival_radial_readings (facteur radial, memberStep, excès de transition, occurrence^{β−1/2} : tous neutres ⟺ arrivée ON) ; grammar_event_reads_no_radial (événement premier = fonction du RANG seul) ; engagedBreakWorld_line_then_twins (monde témoin : mêmes premiers, un ON puis deux jumeaux OFF plus haut à T+τ : compatible avec les premiers) ; radial_generator_test / line_invariant_of_radial_preserving_law (SI une loi préserve β=1/2 ALORS la ligne est invariante ; nécessaire sous RH, non dérivée).
- CascadeContinuation.lean : low_arrival_freezes_cascade : une arrivée sous 1/2 GÈLE la cascade au pas suivant (fréquence nulle) ; cascade_continuation_iff ; engaged_cascade_continues. OccupiedFrequency.lean : only_low_candidate / upper_has_lower_at_same_frequency (β>1/2 exclu par le miroir ; seul OFF possible : β<1/2). FrequencyCascadeStability.lean : mirror_breaks_frequency_cascade : un zéro OFF force deux rangs consécutifs à la même hauteur.

(e) Croissance stricte de la fréquence attendue
- FrequencyCascadeStability.lean (fichier le plus direct) : strict_frequency_step_onLine, strict_frequency_cascade_onLine (COMPILÉ, SOUS hypothèse « tout zéro ON ») ; strict_frequency_cascade_iff_riemannHypothesis (« T(n) < T(n+1) pour tout n≥1 » ⟺ RH : ÉQUIVALENT-À-RH, c'est ExpectedFrequencyRises vue comme face de la clé) ; frequency_never_decreases (T(n) ≤ T(n+1), COMPILÉ inconditionnel) ; frequency_cascade_continues_from_engaged (un pas de plus, depuis un ON atteint en montant).
- EventHeightProgression.lean : passage_height_lt_of_onLine (deux consécutifs ON ⟹ T strictement croissant, COMPILÉ) ; passage_height_lt_of_riemannHypothesis ; nullPassage_offLine ; off_event_increment_without_height (un OFF donne un passage « événement+1, T inchangé ») ; heightProgression_iff_riemannHypothesis (cité en prose, non présent dans ce fichier).
- RegimeChange.lean : allVertical_iff_riemannHypothesis (tout passage vertical ⟺ RH), no_horizontal_of_riemannHypothesis. EngagedProgression.lean : engaged_progression / engaged_propagates (le pas sortant d'un ON atteint verticalement est vertical ; propagation SI la fibre suivante est un singleton : prémisse non dérivée).

Synthèse structurelle : tout ce qui donne « T croît strictement » est (i) compilé SOUS une hypothèse ON (hOn, hFibre, hAnchor, stabilité de fenêtre), ou (ii) équivalent à RH. Sont compilés sans prémisse : non-décroissance de T ; contrainte « depuis ON, le suivant est β'≤1/2 et le passage est vertical » ; classification des régimes ; tout ce qui lit β par un écart ou une fenêtre (rigidités β=1/2 ⟺ dérive nulle / contacts T-déterminés / fibre singleton / facteur radial 1).

======================================================================
# CONTRADICTIONS / TROUS

1. Énoncés annoncés en prose mais ABSENTS du fichier (ni définition ni théorème, vérifié par lecture + grep read-only) :
   - VerticalEnergyPush.lean : la section « V5 » (`PVerticalEnergyPush` « ↔ RH ») est vide dans CE fichier ; l'en-tête annonce une équivalence qui n'y figure pas (elle est citée par SuccessionInvariants.lean:8 et EnergyIdentity.lean:17, fichiers hors de ma liste). De plus l'en-tête annonce `PEnergyBalanceAtRaccords` « ↔ RH » défini dans HorizontalExclusion.lean (hors liste).
   - EventHeightProgression.lean : l'en-tête cite grammarsAgree_iff_riemannHypothesis, occurrences_agree_iff_riemannHypothesis, heightProgression_iff_riemannHypothesis, offPassages_heightProgression_iff_riemannHypothesis : aucune n'est déclarée dans ce fichier (grep : seulement cités en prose dans GrammarForcesStop.lean, TwoClocks.lean et ce fichier). Soit déplacées dans un autre fichier, soit retirées : non vérifié.
   - CompensationRigidity.lean : cite `riemannHypothesis_iff_remainderExponent_eq_half`, `remainderBetween_eq_spectral`, `complementBetween_forced` (« déjà compilés ») : définis ailleurs (importés), non vérifiés ici.
2. Hypothèses explicites non prouvées dans Lean :
   - AnchorStructure.lean : hU / `upperCountWithMultiplicity 15 = 1` (certification externe E185 Arb ; le certificat EulerMaclaurinTenCertificate.lean semble relever de la même chaîne mais le fichier ne fait pas le lien).
   - ZeroFreeRegionBand.lean : hypothèse explicite 3 < T ; import de ZetaZeroFree (lemme dans rhv3_lean/…/PerronPort/ZetaBounds.lean:2324, sa preuve n'est pas lue ici) ; « DemonstrationChain non importé (module non compilé tant que ses buts sont ouverts) » : donc le module Terminal/DemonstrationChain.lean (qui porte ExpectedFrequencyRises) est déclaré NON COMPILÉ dans ce fichier.
   - VerticalEnergyPush.lean : hypothèse numérique 2 ≤ T pour V3 (« tout zéro non trivial a T>14 : fait non compilé dans la base ») : commentaire contradictoire interne : « aucun zéro n'a T<14 » (en-tête) vs « T>14 » (docstring) : même sens, formulations différentes ; surtout non compilé.
   - MirrorGroupNonCompensation.lean : borne d'exposant < 1−β_l de R−Q_{H''} NON démontrée (seulement exposant 1) ; la voie H5 est RÉFUTÉE comme voie de fermeture (h5_triple_impossible_above_arrival).
   - GapDemandStability.lean : les trois lois de stabilité sont équivalentes à RH (sous hAnchor) ; la stabilité réclamée n'est dérivée d'aucun fait des écarts (regime_stable_of_* prennent la stabilité en hypothèse).
   - OccupiedFrequency.lean : chaînon (c) explicitement OUVERT (`off_signal_amplitude_incompatible`, but de la chaîne) ; OneSignalPerFrequency ⟺ RH.
   - SpontaneousRegimeBreak.lean / RegimeTrigger.lean / DiagonalPassage.lean : impossibilité du passage vertical (T,1/2) → (T',β'<1/2) NON démontrée ; « il manque une loi de transition indépendante qui conserve r=1 de T à T' » ; engaged_successor_function donne l'existence de G mais non son calcul.
3. Désaccords / corrections d'auteur :
   - RegimeTrigger.lean mentionne `FixedLocusParity.lean` « retiré au ménage » (partie inconditionnelle conservée sans sa prémisse) : énoncé retiré.
   - DiagonalPassage.lean est la « correction demandée par l'auteur sur RegimeTrigger.lean et ConstraintPacket.lean » (ils caractérisent et certifient, ne produisent pas de cause) ; DiagonalPassage §2 garde explicitement que `height_determined_radial_blind` est une tautologie qui n'exclut pas une loi couplée.
   - EngagedAllConstraints.lean : l'auteur a écrit que tout énoncé sur la Tour d'un miroir DISTINCT est « faux sauf sur la ligne, à ne pas implémenter » (2026-10-04) ; compatible avec mirror_pair_center (le centre de la paire est sur l'axe, le zéro n'y est que s'il est ON). PrisonAtInfinity pour un miroir distinct n'est utilisée que comme hypothèse du couple (onLine_of_prisonAtInfinity_pair).
   - GapDemandStability.lean (E351) renverse la forme de la fermeture (« les écarts réclament la stabilité ») par rapport à SpontaneousRegimeBreak.lean (E140 : « on ne cherche plus hors-ligne ⟹ contradiction, mais en-ligne engagé ⟹ en-ligne ») : même cible, deux formulations ; toutes deux aboutissent à une loi ⟺ RH.
   - TwoGapWindow / PairInteraction / VerticalEnergyPush : trois fichiers établissent des no-go « aucune orientation d↦−d », « signe fixé par la phase, pas par l'arithmétique » ; ils n'excluent aucune paire OFF (« aucune n'exclut la paire »). Cohérent entre eux, mais défavorable à toute lecture du signe β−1/2 depuis les écarts par ces voies.
4. Trou global relié au chaînon manquant brief : aucun fichier de ma liste ne compile un énoncé allant des écarts exacts entre premiers vers les points de passage obligés du signal suivant. Les seuls candidats : OccupiedFrequency (OneSignalPerFrequency, ⟺ RH, but OUVERT), GapDemandStability (gapDemand_eq_sum, somme sur tous les zéros), CompensationRigidity (pure_step_demand), SpontaneousRegimeBreak (grammar_event_reads_no_radial : l'événement est fonction du rang, mais il ne lit pas β).
5. Vérification d'axiomes : je n'ai exécuté ni lake ni #print axioms ; grep read-only : aucun `sorry`/`admit`/`axiom` de code dans les 22 fichiers (les occurrences sont des phrases « Aucun sorry… »). Seul le compilateur compte.

FICHIERS_LUS: 22/22
