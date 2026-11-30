# Inventaire terminal_6 (26 fichiers, /opt/zeta24-lean/formalization/RHV6Fresh/RHV6Fresh/Terminal/)
Convention : statut COMPILÉ = énoncé de théorème Lean présent dans le fichier avec preuve (aucun `sorry`/`axiome` de code dans ces 26 fichiers : le grep ne trouve que des phrases de prose « aucun sorry » ; seul le compilateur compte, `#print axioms` présents mais sortie non vérifiée ici). « (prose) » = affirmation du commentaire non vérifiée par moi.

======================================================================
## 1. StageCell.lean (726 l.)
Rôle : étage `k = n` du membre canonique de rang n ; progression du fond par cellule de contacts (li(C⁺) − li(C⁻)), et « attendu de la fibre suivante » dans le canal lissé.
Prose d'en-tête : « tout est DÉMONTRÉ, axiomes standard » (prose). Aucun sorry/axiome dans le code.
### §1 Objets d'étage (COMPILÉ)
- `stageLogStart`, `stagePitch` (= π/T), `stageBackground` (L_k = intégrale de e^v/v sur [u_k, u_k+W]), `canonicalStageBackground`. Début d'étage u_k = (arctan(T/β)+kπ)/T = log C_k. Aucun paramètre ajouté à la Tour : l'étage lu est k = n.
- `stagePitch_pos`, `stageLogStart_pos` (u_k>0 pour k≥0), `contactMinusAt_eq_exp_stage`, `contactMinusAt_succ_eq_exp_stage` (C_{k+1} = e^{u_k+W}).
### §2 Progression du fond (COMPILÉ)
- `integral_expDiv_eq_cellBackground` / `stageBackground_eq_cellBackground` : changement de variable t=e^v ; L_k = li(C_{k+1}) − li(C_k).
- `expDiv_le_of_one_le` (après 1, e^v/v croît), `expDiv_le_of_le_one` (avant 1 décroît), `exp_one_le_expDiv` (minimum global e en v=1).
- `integral_expDiv_after/before/crossing/ge`, `stageBackground_after/before/crossing/ge`, `stage_cases` : encadrements de L par min/max de e^v/v sur la cellule dans les 3 cas (avant, après, traversant v=1) ; borne universelle L_k ≥ e·W (`stageBackground_ge`). Aucune décroissance de L supposée ; après 1, L/W ≥ e^u/u croît avec u (`stageBackground_div_pitch_ge_after`).
### §3 Contacts, extrema, modulation (COMPILÉ)
- `modulationExtremum_mem_cell` : l'extremum D_k de la modulation est STRICTEMENT dans la cellule ]C_k, C_{k+1}[ (décalage arctan(β/T)/T ∈ ]0, W/2[).
- `stageModulation_abs_le` : |Δb_{ρ,k}| ≤ 2 e^{(β−1)u_k} L_k, toute position radiale.
- `stageBackground_div_pitch_ge` (L/W ≥ e), `stageBackground_div_onRadius`, `..._sq`, `stage_ratios_ge` (L/a ≥ eπ√(T²+1/4)/T ; L/a² ≥ eπ(T²+1/4)/T, a = rayon ON) : « objets d'étude, non obligations ».
- `canonical_stage` : pour le rang n, L_n = li(C_{n+1}) − li(C_n), L_n ≥ eπ/T_n, extremum intérieur.
### §4 Partie finie du reste sous une hauteur (COMPILÉ)
- `precedingWeight`, `precedingBudget` (somme des modules des coefficients de hauteur ≤ H), `precedingSum_term_eq`, `explicitIndex_upper_readings`.
- `precedingSum_le_budget_of_onLine` : si tous les zéros de hauteur ≤ H sont ON, la partie finie du reste est bornée par budget(H)·√x. (CONTRAINTE/rigidité : historique ON ⇒ borne √x sur le passé.)
- `followingSum_sqrt_of_remainder_sqrt` : sous historique ON jusqu'à H, la borne √x du reste lissé donne la borne √x de la somme des suivants.
### §5 Attendu de la fibre suivante, canal LISSÉ (COMPILÉ)
- `nextFiberSum H H' x = P_{H'} − P_H` (contribution des membres de hauteur dans ]H,H'], « fibre » du membre suivant avec miroir et multiplicités) ; `fiberWeight`.
- `expected_next_fiber` : identité fibre = R − P_H − Q_{H'} pour tout x>1 (aucune borne). `expected_next_fiber_increment` : version incrément sur fenêtre.
- `followingSum_norm_le_budget_linear` : ‖Q_H(x)‖ ≤ budget(H)·x (toute position radiale, Re ρ ≤ 1). `followingBudget_tendsto_zero` : budget(H) → 0 quand la hauteur de coupure monte (convergence dominée).
- `expected_next_fiber_bound` : sous historique ON jusqu'à H, la fibre ]H,H'] est enfermée dans C·x + B_H√x + budget(H')·x.
- `nextFiberSum_eq_tsum` ; `nextFiber_growth_bounds_each` : (RIGIDITÉ locale) si la fibre est bornée par C·x^θ, tout zéro de la fibre a Re ≤ θ. `nextFiber_onLine_of_sqrt` : si la fibre ]H,H'] est bornée par C·√x, tout membre de hauteur dans ]H,H'] est ON (le membre et son miroir de même hauteur sont tous deux dans la fibre).
- `expected_sqrt_iff_remainder_sub_tail_sqrt` : « l'inégalité manquante sous sa forme exacte » : sous historique ON jusqu'à H, attendu de la fibre borné par √x ⟺ R − Q_{H'} borné par √x. Docstring : « Aucun des deux côtés n'est démontré » -> OUVERT.  (Équivalence interne, pas ⟺ RH ; mais la borne √x sur R − Q est de la famille ÉQUIVALENT-À-RH.)
### §6 Fenêtres communes (COMPILÉ)
- `followingSum_term_summable`, `tail_window_increment_bound` (‖Q(b) − Q(a)‖ ≤ budget(H)(a+b), exposant 1), `tail_history_cut_bound` (H ≤ H' ⇒ ‖Q_{H'}(x)‖ ≤ budget(H)·x : le budget de l'arrivée n'est pas lisible avant elle).
- `tail_joint_functional_bound` : contrainte conjointe sur plusieurs fenêtres, signes et corrélations conservés : si chaque profil σ de la queue vérifie ‖Σ λ_r x_r^σ‖ ≤ M alors ‖Σ λ_r Q_H(x_r)‖ ≤ budget(H)·M. « Tout gain de M passe par la répartition des hauteurs Im σ de la queue (comptage) ».
- `expected_next_fiber_joint` : Σλ(R−P_H)(x_r) − Σλ F(x_r) = lecture conjointe de la queue, borne budget(H')·M.
- `expected_next_fiber_window_bound` : ‖ΔF‖ ≤ ‖ΔR‖ + B_H(√a+√b) + budget(H')(a+b).
- `followingBudget_pos_of_above` (budget > 0 dès qu'un index est au-dessus de H) ; `fixed_cut_budget_not_sqrt` (NO-GO COMPILÉ) : pour une coupure FIXÉE avec budget>0, aucune constante ne fait de budget·x une borne en √x ; budget → 0 est en la hauteur de coupure, pas en x.
Prédicteur d'auteur (prose, 2026-10-10, relecture E189) : sur fenêtres communes Y = R − P_H doit valoir F + Q_{H'}.
Canal J : aucune formule explicite de J (Σ_ρ li(x^ρ)) dans le dépôt ni Mathlib ; module n'importe PAS la représentation lissée dans le canal J ; « l'obligation de transport vers J reste explicite » -> OUVERT.

======================================================================
## 2. JointParameterReading.lean (657 l.)
Rôle : relie amplitude, résolution (pas logarithmique ℓ=π/T) et arithmétique d'un vrai zéro ρ=β+iT ; compose, sous la prémisse d'enroulement entier, la flèche réelle ; nomme le premier raccord non démontré.
Statuts d'en-tête : DÉMONTRÉ / CONDITIONNEL (sous la prémisse d'enroulement entier, `riemannHypothesis_of_whole_winding_all_passages`) / OBSERVATION NUMÉRIQUE / OUVERT (§7). Le module « n'ajoute aucune prémisse » et « n'identifie pas le reste lissé au déficit de comptage π−li (aucun théorème de liaison) ».
### §1 Relations exactes (COMPILÉ, toute position radiale)
- `contact_log_step` : log C_{k+1} − log C_k = π/T = ℓ ; le pas ne dépend que de la hauteur. `contact_ratio_eq_exp_pitch` (C_{k+1}/C_k = e^ℓ). `contact_ordinary_gap_eq` / `contact_ordinary_gap_strictMono` : distance ordinaire entre contacts = C_k(e^ℓ−1), strictement croissante avec k le long d'une Tour (pas log constant le long d'une Tour ; il diminue ENTRE Tours quand la hauteur monte).
- `zeroPoint_norm_eq_sqrt`. `normalizedRadius_eq_pitch` : amplitude normalisée A(x)=x^{β−1/2}·ℓ/√(π²+β²ℓ²) (amplitude et résolution = deux lectures des mêmes paramètres). `normalizedRadius_ratio` : A(y)/A(x) = (y/x)^{β−1/2}. `normalizedRadius_own_contact_step` : A(C_{k+1})/A(C_k) = e^{(β−1/2)ℓ}. `normalizedRadius_onLine_pitch` : sous ON, A constante = ℓ/√(π²+ℓ²/4) (conséquence de ON, jamais supposée pour prouver ON).
- `own_contact_amplitude_flat_iff` (CARACTÉRISATION ÉQUIVALENT-À-ON, local) : amplitude plate entre deux contacts propres consécutifs ⟺ zéro en ligne ; « lit la partie réelle, ne la fixe pas ».
- `joint_cross_reading` : aux contacts du membre e, la position de l donne T_l/T_e demi-tours (ne lit que les hauteurs) et le rayon normalisé de l est multiplié par e^{(β_l−1/2)π/T_e} (lit la partie réelle de l).
### §2 Inversion (COMPILÉ) — RIGIDITÉ
- `inversion_tan_ne_zero`, `inversion_from_consecutive_contacts` : deux contacts AUTHENTIQUES consécutifs d'un même zéro rendent T = π/log(C_{k+1}/C_k) puis β = T/tan(T log C_k). Lecture de contacts CONNUS, ne prédit pas un contact inconnu.
- `unknown_contact_bracket` : sur un passage où la hauteur avance depuis un départ en ligne, tout contact du membre atteint = contact de ligne à sa hauteur × facteur radial λ ∈ [1, e^{1/(2T_l²)}[ ; λ=1 ⟺ arrivée en ligne (encadrement, pas prédiction).
### §3 Facteur de lissage −m/(ρ+1) (COMPILÉ)
- `smoothingFactor`, `residueTerm_eq_smoothingFactor_mul`, `smoothingFactor_re/_im/_norm` (module m/√((β+1)²+T²), partie imaginaire >0 : le facteur TOURNE la contribution), `residueTerm_norm_joint`, `residueTerm_at_own_contact`, `residueTerm_re_at_own_contact`.
- `residueTerm_im_at_own_contact_ne_zero` : NO-GO COMPILÉ : les contacts bruts ne sont pas des contacts du terme lissé (partie imaginaire non nulle) ; aucun transport automatique des contacts bruts au terme lissé.
- `remainder_eq_member_add_others` : identité : reste lissé = contribution de z + somme finie des autres de hauteur ≤ H + queue.
### §4 Dérivée de la contribution de comptage (COMPILÉ, primitive locale de e^w/w en hypothèse)
- `counting_contribution_hasDerivAt` : relie la Tour brute à la variation de la contribution de comptage ; n'identifie ni contacts ni extrema. Mathlib ne définit pas Ei : la primitive est une hypothèse explicite.
### §5 Canaux arithmétiques (COMPILÉ) ; liaison MANQUANTE
- `primeCounting_primeAtRank` (π(p_n)=n+1), `primeCounting_step` (π avance de 1 entre premiers consécutifs), `psi_jump_at_prime` (Λ(p)=log p), `psi_jump_at_prime_power` (ψ compte aussi les puissances : sauts de π et ψ ne sont pas les mêmes événements).
- `offsetLogIntegral` (li₂, borne basse 2), `offsetLogIntegral_sub`, `countingDeficit` (π−li₂ aux entiers), `countingDeficit_step` : R(p_{n+1}) − R(p_n) = 1 − ∫_{p_n}^{p_{n+1}} dt/log t. **LIAISON ABSENTE (OUVERT/TROU)** : aucun théorème ne lie `countingDeficit` à `smoothedRemainder`. C'est l'incrément exact entre premiers consécutifs (écart premier) mais dans le canal π−li, pas dans le canal ψ-pondéré du reste lissé.
### §6 Fenêtres (COMPILÉ)
- `window_amplitude_ratio` : A(p_{n+m})/A(p_n) = (p_{n+m}/p_n)^{β−1/2}. `window_amplitude_decay_of_low` : sous la ligne (β<1/2), pour m pair non nul, p_n>3, le rapport ≤ (1+3m/p_n)^{β−1/2} < 1 ; borne UNE Tour entre deux premiers, ne dit rien d'un passage entre Tours. (Utilise `primeAtRank_window_ge_three_mul` : p_{n+m} ≥ p_n+3m, m pair.)
### §7 Flèche réelle sous l'enroulement entier (CONDITIONNEL / ÉQUIVALENT-À-RH)
- `joint_reading_of_whole_winding` : sur un passage vertical parti du zéro ON engagé, si la Tour du membre atteint reste sous celle du précédent en tout point de l'axe (hypothèse hWind), alors β_l=1/2, amplitude plate aux contacts propres, pas log de l strictement contracté, rayon de l conservé aux contacts de e. Prémisse non dérivée.
- `renewed_height_advance_of_whole_winding` : sous hWind, p:e→l monte ⇒ q:l→s monte (composition `whole_winding_conserves_radial` + `engaged_regime_kept`).
- `whole_winding_all_passages_of_riemannHypothesis` : sous RH la prémisse tient sur tout passage (sens acquis `riemannHypothesis_iff_passage_whole_winding`). Équivalence complète avec `riemannHypothesis_of_whole_winding_all_passages` : ÉQUIVALENT-À-RH, non une dérivation.
- `whole_winding_of_own_contact_amplitude_nonincreasing` : « premier raccord non démontré (OUVERT) » : si l'amplitude normalisée est non croissante entre deux contacts propres consécutifs pour TOUS les zéros alors prémisse sur tout passage (réflexion zéro/miroir) donc RH : caractérisation de plus (ÉQUIVALENT-À-RH), pas la flèche. Ce qui n'est pas dérivé : que l'identité exacte du reste lissé impose à chaque zéro β ≤ 1/2.

======================================================================
## 3. AuthenticPassageProfile.lean (593 l.)
Rôle : réunit en une expression commune ce que le passage authentique p : e → l impose dès que e est ON engagé et que p monte ; fermeture « ancre ON ∧ loi de conservation radiale ⟹ RH » ; premier changement de régime. Prose : « axiomes standard ». Aucun sorry/axiome dans le code.
### §1-3,5,6 Profil (COMPILÉ)
- `mirror_fixed_iff_onLine` : ρ = 1 − ρ̄ ⟺ β = 1/2 (point fixe de la réflexion = la ligne). `engaged_mirror_annulled` : membre ON = son miroir (hauteur et multiplicité conservées).
- `authentic_contacts` : C_k = exp((arctan(T/β)+kπ)/T), pas log = π/T. `envelope_coupling` : enveloppe de paire A_ρ(x)=2x^{β−1/2}/‖ρ‖ ; en ligne 2/√(1/4+T²) = 2W/√(π²+W²/4).
- `prime_event_solicitations` : événement premier L_r=log(p_{r+1}/p_r) : Δθ = T·L_r ; A(p_{r+1})/A(p_r)=e^{(β−1/2)L_r} ; plancher mod 6 de l'écart (classFloor ≤ nPrimeGap) ; classe ∈ {0,2,4}. (lecture discrète de l'écart premier : phase = hauteur × log-écart ; c'est la lecture « écart → hauteur » au niveau d'un seul zéro connu.)
- `exact_reconstruction_profile` : reconstruction exacte du canal lissé normalisé sur un support fini de points (somme des contributions = reste, gain collectif D_n = ‖c_n‖²+2⟨r_n,c_n⟩, interactions, résidu conservé).
- `arithmetic_recovery_profile` : ψ reconstruite des zéros (x ≥ 2) ; comptage PONDÉRÉ des puissances de premiers (pas le simple comptage). `zero_weight_summable` : Σ m/|Im ρ|² sommable.
- `engaged_passage_profile` : membre de départ ON, passage qui monte : miroir annulé ; β_l ≤ 1/2 ; index +1 ; premier minimal partagé (occurrence de l = expectedMinimumPrime de e) ; pas log de l strictement plus petit que celui de e ; phase de l ≥ phase de ligne et excès < 1/(2T_l) ; facteur radial λ ≥ 1 ; contacts de l = contacts de ligne × λ ; liaison première (von Mangoldt, registre `raccordShift`) ; rapport des enveloppes ; sollicitations premières ; couplage ON de l ⟺ λ=1 (`radialFactor_eq_one_iff`). « Toutes les identités valent pour toute position radiale de l'arrivée : aucune ne la fixe ».
### §7 Fermeture disponible (COMPILÉ, hypothèses explicites)
- `bottom_exit_vertical` : depuis le membre le plus bas, ON, le passage sortant monte.
- `canonical_onLine_of_conservation` ; `riemannHypothesis_of_anchor_and_conservation` : ancre ON (canonicalZero 1) ∧ loi de conservation radiale (sur tout passage qui monte depuis un membre ON : β_l = β_e) ⟹ RH. Statut : CONDITIONNEL sous hLaw ; la loi est « l'obligation 2 de la chaîne unique », non dérivée. `conservation_of_riemannHypothesis` : RH ⟹ loi (donc loi ÉQUIVALENTE-À-RH, « pas plus forte que RH »). `engaged_law_of_vertical_law`.
### §8 Ancre (COMPILÉ)
- `anchor_constraints_at_passage` (sous ancre h₁ : β du premier = 1/2) : aucun membre sous le premier (T₁ ≤ T_e ≤ T_l) ; enveloppe du premier constante `2/√(1/4+T₁²)` sur tout l'horizon (champ du premier) ; domination de l'enveloppe du départ ON par celle du premier ; A_l/A_1 = x^{β_l−1/2}‖ρ₁‖/‖ρ_l‖ ; retrait exact du premier (`r_1=R−c_1`, `D_1 = 2⟨R,c_1⟩ − ‖c_1‖²`) ; produit de contributions premier×membre w = somme de cosinus (différence et somme de hauteurs) ; plancher de phase relative par événement premier : |T_l − T_1|·log(1+classFloor/p_r) ≤ |Δphase_l − Δphase_1|. (C'est un plancher discret relié aux écarts premiers.)
- `universal_captivity_of_all_onLine` : si tout membre est ON alors chaque Tour reste dans le champ du premier (CONSÉQUENCE, non supposée). `riemannHypothesis_via_captivity_of_conservation` : ancre ∧ loi ⟹ RH via captivité.
### §9 Premier changement de régime (COMPILÉ)
- `high_member_mirror_low_precedes` : un membre HAUT (β>1/2) est précédé par son miroir bas de même hauteur. `second_member_not_high` : sous ancre, le passage canonique 0 monte et β du 2e membre ≤ 1/2 (côté haut exclu ; côté BAS reste l'obligation 2 : OUVERT). `canonical_vertical_of_history` : historique entièrement ON ⟹ le passage canonique monte.
- `exists_first_regime_break` : si RH fausse, il existe un premier rang canonique BAS dont tous les prédécesseurs sont ON. `riemannHypothesis_iff_no_first_regime_break` : ÉQUIVALENT-À-RH (RH ⟺ aucun premier changement de régime).
- `first_regime_break_profile` : sous ancre, au premier changement de régime : le passage qui l'atteint part d'un membre ON de hauteur positive et MONTE ; tous les précédents ON ; déficit de comptage nul et saturation N=N₀ strictement sous sa hauteur ; ≥ 1 membre bas compté à sa hauteur ; son miroir le suit à la même hauteur.
- `canonical_onLine_of_history_conservation`, `riemannHypothesis_of_anchor_and_history_conservation` : fermeture RENFORCÉE : ancre ∧ conservation seulement sur passages dont TOUT l'historique est ON ⟹ RH (CONDITIONNEL sous hLaw renforcée ; ÉQUIVALENT-À-RH). `history_conservation_of_conservation`.
Statut prose : ancre ON du premier membre « certifiée hors Lean, obligation 1 de la chaîne unique » -> hypothèse explicite OUVERTE dans Lean.

======================================================================
## 4. PrimeTransitionDecomposition.lean (490 l.)
Rôle : décompose la masse première d'un bloc (primeMass N = Σ Λ(n)(N−n)) en premiers/puissances puis en quatre transitions grammaticales mod 6 (état de p, état du premier suivant, A=6k−1, B=6k+1) ; montre que le « but de blocs » ⟺ bande sans zéro. Aucun sorry/axiome dans le code.
### COMPILÉ
- `primeMass_split` : primeMass = primePart + powerPart (Λ conservé). `powerPart_nonneg`, `powerPart_le` : part des puissances ≤ 2·N·√N·log N (sous tout exposant > 1/2).
- Définitions : `nextPrimeOf` (premier suivant = rang count+1), `transitionOf` (couple d'états mod 6), `transitionSum` (somme pondérée log p·(N−p) par transition, p>3), `boundaryPart` (p ∈ {2,3}).
- `primePart_four_transitions` : décomposition EXACTE primePart = bord + Σ des quatre transitions ; `transitionSum_nonneg`, `boundaryPart_nonneg`, `boundaryPart_le` (≤ 2N log 3), `sum_transitionSum_eq`.
- `card_goodMod6_le`, `primePart_grammar_upper` : ce que la grammaire borne EFFECTIVEMENT : primePart N ≤ 2N log 3 + N log N (N/3+2) — majoration UNILATÉRALE d'exposant 1 avec perte log, plus faible que Chebyshev ; AUCUNE minoration ; « une avance minimale des premiers n'est pas une réduction du terme signé ».
- `primeMass_blocks_of_prime_blocks` : absorption des puissances (bloc des premiers seuls d'exposant 1+θ ⟹ bloc de la masse d'exposant 1+max(θ,η), η>1/2).
- `mirror_closes_of_prime_blocks` : une estimation de blocs des premiers avec θ < 1−β_z contredit β_z < 1/2 (fermeture miroir).
- `prime_blocks_zero_free_strip` : estimation de blocs des premiers seuls d'exposant 1+θ ⟹ TOUT zéro a Re ≤ max(θ,1/2) : « le but n'est pas local au passage, il porte sur tous les zéros à la fois » (NO-GO de localité).
- `remainder_growth_of_zero_free` : si tout zéro a Re ≤ θ, le reste lissé ≤ C·x^θ (généralise la borne √x sous RH). `prime_blocks_of_zero_free`.
- `prime_blocks_iff_zero_free` : ÉQUIVALENT-À-RH (famille) : pour θ>1/2, estimation de blocs des premiers d'exposant 1+θ ⟺ tout zéro Re ≤ θ. Aucun côté dérivé ici.
- `prime_blocks_iff_future_zero_free` : sous historique ON jusqu'à T, le but ⟺ tout zéro de hauteur ≥ T a Re ≤ θ : la borne arithmétique « ne peut pas être locale au passage : elle lit tous les zéros au-dessus de l'arrivée ».
- `transitions_upper_acquired` : côté supérieur signé démontré à l'exposant 1+1 (Chebyshev) : Σ transitions − N²/2 ≤ (log 4+5)N². `transitions_lower_acquired` : côté inférieur démontré à l'exposant 1+1 (positivité) : N²/2 − Σ transitions ≤ N²/2. (Exposant 2 total : trivial, pas d'information.)
- `prime_blocks_of_transition_bounds` : deux estimations SIGNÉES des transitions (exposant 1+θ, θ≥0) donnent celle de primePart avec constante C+2 log 3.
Statut : le but (exposant 1+θ < 2 sur les transitions) est OUVERT ; il est équivalent à une bande sans zéro (⟺ RH pour θ→1/2).

======================================================================
## 5. GrammarTransportLaw.lean (444 l.)
Rôle : loi de transport grammatical entre deux événements premiers consécutifs (auteur 2026-10-19, 13e message), puis ses réductions successives (loi à 5 conditions → condition unique « aucun déplacement radial ») ; chaque version se révèle équivalente à β_l = 1/2. Aucun sorry/axiome dans le code.
### §1-3 (COMPILÉ)
- `meetingExponent`, `meetingExponent_sub`. `stageChangePrime` (premier suivant au-delà du contact qui ferme la cellule de q), `stageChangePrime_spec/_prime/_gt_contact/_min`.
- `event_in_own_cell` (R) : C_k < q ≤ C_{k+1}, k = cellule de q, toute position radiale. `meeting_frequency_compatible` (F) : log C_{k'} − log C_k = (k'−k)π/T, toute position radiale. `need_ratio_two_cells` (B) : rapport des amplitudes brutes = e^{β(k'−k)π/T} ; `scale_ratio_two_cells` : échelle commune e^{(k'−k)π/(2T)}.
- `need_compatible_iff` : besoin d'amplitude de deux cellules compatible avec l'échelle commune ⟺ même cellule ∨ β = 1/2.
### §4 Loi de transport (COMPILÉ ; `GrammarTransport` est une `def … : Prop` de conjonction, non une prémisse supplémentaire)
- `grammarTransport_iff` : loi entière ⟺ même cellule ∨ β_l=1/2. `grammarTransport_same_cell` (loi vide dans la même cellule). `stageChangePrime_stage_ne` (le premier événement de la cellule suivante change de cellule).
- `grammarTransportAtEvent_iff_onLine` (ÉQUIVALENT-À-ON local) : au premier événement de dépassement et au premier événement de la cellule suivante, loi ⟺ β_l=1/2. `..._iff_localRaccord` : même obligation que le raccord local de contact. `low_arrival_impossible_of_transport` : ferme le cas bas (β<1/2) en consommant le certificat de dépassement, sous ancre ON. `..._of_onLine`, `..._of_riemannHypothesis`.
- `low_arrival_transport_within_cell` : sous un demi, la loi entre deux événements de la MÊME cellule tient ; « seule la traversée d'un contact porte la partie réelle » (ce que le régime dominé ne fournit pas).
### §5 Entrelacement (COMPILÉ)
- `neg_lineHeightShift_ge_one`; `interlacing_iff_factor_bound` : (ancre ON, arrivée plus haute) contacts de l entrelacés sous ceux du premier ⟺ log du facteur radial < −décalage de hauteur au premier indice. `interlacing_of_onLine` : arrivée ON au-dessus du premier ⇒ entrelacée. `interlacing_blind_of_window` : si la fenêtre radiale 1/(2T_l²) ≤ décalage de hauteur à l'indice 1, toute arrivée β ≤ 1/2 est entrelacée sous le premier quelle que soit sa partie réelle (l'entrelacement est AVEUGLE à β dans cette fenêtre : n'identifie pas ON).
- `GrammarTransportNested`, `grammarTransportNested_iff_onLine` : au-dessus du premier zéro, loi entrelacée ⟺ β_l=1/2 ; l'entrelacement n'ajoute rien au cas ON et ne ferme pas seul le cas bas. `low_arrival_impossible_of_nested_transport`.
### §6 Condition UNIQUE `NoRadiusDrift` (COMPILÉ ; remplacée par §7)
- `noRadiusDrift_iff_onLine`, `low_arrival_impossible_of_noRadiusDrift` (utilise `low_radius_decreases_between_contacts` : sous un demi, le rayon normalisé décroît strictement d'un contact au suivant), `noRadiusDrift_of_onLine/_of_riemannHypothesis`, `noRadiusDrift_iff_grammarTransportNested`. Les cinq anciennes conditions « restent compilées, aucune n'est plus une prémisse ».
### §7 Condition UNIQUE CORRIGÉE `NoRadialShift` (COMPILÉ) — CORRECTION d'auteur (17e message)
- La §6 lisait le rayon aux rencontres de la Tour ENGAGÉE « comme si une seule horloge battait » : oubli de deux faits démontrés : (i) la FRÉQUENCE AUGMENTE ; (ii) les rencontres de l'arrivée sont entrelacées en deçà par la hauteur seule.
- `arrival_frequency_rises` : toute position radiale : si T_e < T_l alors le pas log π/T de l est strictement plus petit (« la fréquence de l'arrivée augmente »). **Pertinent croissance stricte de la fréquence (pour une Tour réelle).**
- `arrival_meetings_inward_by_height` : part de hauteur du déplacement de la rencontre d'indice k≥1 strictement négative.
- `meeting_displacement_split` (départ sur la ligne) : log(C_k(l)/C_k(e)) = part de hauteur (`lineHeightShift`) + log(facteur radial de l) — DÉCOMPOSITION exacte hauteur / β : la hauteur seule donne un déplacement connu, β ajoute log λ ≥ 0.
- `noRadialShift_iff_onLine` (ÉQUIVALENT-À-ON local) : aucune part radiale ⟺ β_l=1/2. `low_arrival_impossible_of_noRadialShift` : sous un demi, part radiale strictement positive. `noRadialShift_of_onLine/_of_riemannHypothesis`, `noRadialShift_iff_noRadiusDrift`.
Remarque : toutes les conditions, tant qu'elles portent sur β_l, sont ÉQUIVALENTES à ON de l'arrivée : elles ne peuvent pas servir d'entrée de la preuve ; elles nomment la face de la clé.

======================================================================
## 6. FirstZeroContactComparison.lean (376 l.)
Rôle : compare les contacts authentiques de l'arrivée l à ceux du premier zéro (ou de tout membre ON w) ; sépare exactement déplacement radial (log λ ≥ 0), changement dû à la hauteur seule (`lineHeightShift`, indépendant de β_l) et contacts fixes. « Aucune hypothèse ajoutée ; aucun énoncé ne ferme le but. » Aucun sorry/axiome dans le code.
### COMPILÉ
- `lineHeightShift T₁ T k` = (arctan(2T)+kπ)/T − (arctan(2T₁)+kπ)/T₁ ; `linePhase_eq_arctan`, `lineHeightShift_eq_arctan`, `lineHeightShift_split` (kπ(1/T−1/T₁) + part de phase de ligne). `log_contactMinusAt`, `log_radialFactor` (déplacement radial = (arctan(T/β) − arctan(2T))/T), `log_radialFactor_nonneg` (≥ 0 si β ≤ 1/2, nul ⟺ en ligne).
- `contact_log_ratio` : identité de l'auteur : log(C_{z,k}/C_{w,k}) = log λ_z − log λ_w + lineHeightShift T_w T_z k ; `contact_log_ratio_onLine` : avec w ON, = log λ_z + différences de phases de ligne. RIGIDITÉ/SÉPARATION : la hauteur seule fixe la partie `lineHeightShift` ; β n'entre que dans log λ.
- `lineHeightShift_strictAnti_index` : (T₁<T) le terme de hauteur décroît strictement avec l'indice (rapport des contacts divisé à chaque étage par exp(π(1/T₁−1/T))). `lineHeightShift_neg`, `_neg_of_one_le` (k ≥ 1), `_neg_of_nonneg` (k ≥ 0 si T₁ ≥ 1/2) : strictement négatif. **Pertinent croissance de fréquence : une hauteur plus haute décale les contacts vers l'intérieur.**
- `contact_lt_iff_factor`, `contact_le_iff_factor` : C_{l,k} < C_{w,k} ⟺ log λ_l < −lineHeightShift (w ON). `factor_le_one_of_contact_le` / `onLine_of_contact_le` : une comparaison C_{z,k} ≤ C_{w,k} ne donne λ ≤ 1 (donc ON) que si lineHeightShift ≥ 0, indices tous NÉGATIFS (`index_neg_of_heightShift_nonneg`, `contact_lt_one_of_neg` : contacts < 1, aucun premier lu). `onLine_fails_strict_comparison` : à ces indices l'arrivée ON viole elle-même la comparaison stricte (donc pas une obligation du régime conservé). `upper_bound_one_only_below_one`, `upper_bound_one_only_nonpos_index`. NO-GO : la comparaison des contacts avec le premier zéro ne peut pas fournir β ≤ 1/2 aux indices où vivent les premiers (k ≥ 0 : contacts > 1).
- `param_grid_lt_line_iff`, `contact_order_of_window` : la fenêtre radiale (λ < e^{1/(2T²)}) donne à elle seule l'ordre des contacts à tout indice où 1/(2T²) ≤ −lineHeightShift : l'emboîtement n'y ajoute rien (aveugle à β).
- `exists_shifted_grid_of_gap`, `exists_shifted_grid_nested_in_first` (k ≥ 0, T₁ ≥ 1/2), `exists_shifted_grid_windingNested` (k ≥ 1), `windingNested_realized_by_shifted_grid` : NO-GO de rigidité : pour toute hauteur T > T₁ il existe β ∈ ]0,1/2[ (λ>1) dont tous les contacts sont emboîtés sous ceux de ligne à T₁. Donc l'ordre des contacts par rapport au premier zéro ne fournit pas λ ≤ 1 (ne verrouille pas β).
- `passage_first_zero_comparison` : instanciation à un passage (e ON, w premier ON, l β ≤ 1/2, T_w<T_l) : les trois termes de l'identité, déplacement radial ≥ 0, lecture du signe, k ≥ 1 : hauteur strictement négative, ordre acquis par la fenêtre, emboîtement réalisé par une grille translatée.

======================================================================
## 7. ContinuousProgression.lean (361 l.)
Rôle : compile ce qui est vrai de la progression CONTINUE de phase ΔΘ_n = T·log(p_{n+1}/p_n) entre deux premiers consécutifs (plan TDD 2026-09-28, suite de TranslationVsProgression, 237c075c). Ne pose JAMAIS un quantum de phase comme prémisse globale. Aucun sorry/axiome ; « aucun Prop de prémisse n'est défini » ; verdict final « RH_FOUND=FALSE ».
### COMPILÉ
- `phase_increment_pos` (C1) : ΔΘ_n > 0 pour tout membre et tout rang (π × portée), sans hypothèse sur β.
- `phase_increment_eq_of_sameHeight` (C2) RIGIDITÉ/β-AVEUGLEMENT : deux membres de même hauteur ont le même ΔΘ_n ; la progression continue ne dépend que de (T, n). **Pertinent (b) : la lecture de l'écart donne la hauteur seule, jamais β.**
- `primeSuccessor_le_two_mul` (Bertrand sur l'histoire première : p_{n+1} ≤ 2p_n) ; `phase_increment_le_height_mul_log_two` : ΔΘ_n ≤ T log 2.
- `primeGap_ge_one` (restaté), `primeGap_ge_two_of_two_lt` (nouvelle brique : écart ≥ 2 après le premier 2, par parité) ; `phase_increment_ge_height_mul_log_one_add_inv` : ΔΘ_n ≥ T·log(1+1/p_n) (universel) ; `phase_increment_ge_height_mul_log_one_add_two_div` : ΔΘ_n ≥ T log(1+2/p_n) après 2. Plancher MOBILE (se contracte avec p_n), non réfuté par E112. **Pertinent (c) : contrainte discrète de l'écart premier sur la phase.**
- `height_lower_bound_of_phase_quantum` : forme EXACTE et seulement LOCALE : si ΔΘ_n ≥ c alors T ≥ c/log(p_{n+1}/p_n). « Ne donne jamais T_E<T_L sur un passage, seulement une croissance moyenne ».
- `quantum_pair_satisfiable_at_same_height` (C5) NO-GO : un quantum, même admis, est satisfait par une seule hauteur T pour deux arêtes consécutives : il ne distingue pas « un T pour deux événements » de « deux T ». Le maillon « quantum ⟹ T croît strictement d'un passage à l'autre » n'existe dans aucun théorème.
- `mirror_continuous_progression_pos` (C6), `off_consecutive_continuous_progression_eq_span` (sous consécutivité z / miroir : progression du second événement = π · portée S_{n(z)+1}), `consecutive_continuous_signature` (C7) : signature continue du passage OFF consécutif : horloge avance d'un cran, hauteur identique, progression > 0, = T·log(p_{n+2}/p_{n+1}), ≤ T log 2. **Prémisse retirée** (auteur 2026-09-28) : l'hypothèse `PIsOffCriticalLine` (hOff) a été retirée (non référencée ; le compilateur accepte sans) : la signature continue ne distingue pas OFF de ON ; ce qui distinguerait est T_E<T_L (`PHeightProgression` ⟺ RH, `ReverseEngineeredClosure.lean`), « non compilable sans prémisse ». Prémisse `hB` du lemme C6 initial aussi retirée (linter).
- `mirror_translation_over_next_progression_lt` (C8, E113) : translation miroir / progression du prochain événement < (1−2β)/(T² r_{n+1}) ; (β<1/2, consécutivité). Composition de `mirror_translation_lt` et `phase_increment_eq_pi_span`.
### EXPÉRIMENTAL (cités)
- E112 (`e112_phase_quantum_per_event_published.py`) : ΔΘ_j > 0 sur 300/300 zéros ON, mais son minimum décroît SANS plancher (1,238 → 0,551 rad par blocs de 50 sur 300 zéros ; 0,454 → 0,224 rad par blocs de 500 sur 5000 zéros) : pas de quantum de phase structurel. RÉFUTE un quantum constant c > 0 ; la chaîne « raréfaction logarithmique + quantum ⟹ T croît » n'a pas son second maillon.
- E113 (`e113_translation_vs_next_progression_published.py`) : rapport translation miroir / progression suivante < 10⁻² partout sur 299 arêtes, décroissant avec le rang, y compris arêtes jumelles (g_{n+1}=2).
### RÉFUTÉ / retiré
- Réfutation citée de 237c075c : « EV+1 ⟹ franchissement d'au moins un anneau » (pas « EV+1 a une progression strictement positive »). On abandonne k, frontières d'anneau, progression = différence de coordonnées. Quantum constant c uniforme : RÉFUTÉ par E112.

======================================================================
## 8. ConstraintCorrelation.lean (323 l.)
Rôle : compositions vérifiées pour le modèle de contraintes (2026-10-26) : relie états mod 6 des premiers, poids G4, registre de passage, cellules de pivot, seuil de lecture. Déclaration d'en-tête : « Ces lemmes relient des contraintes ; ils ne constituent pas encore la contradiction terminale », sans stabilité ON globale. Namespace `RHV6Fresh.ConstraintCorrelation`. Aucun sorry/axiome dans le code.
### COMPILÉ
- `primeStates` (état mod 6 de p_{a+i}), `primeMass` (poids G4 d'extrémité fixée par le rang).
- `dwell_character_variation` : le défaut séjour/caractère (G11−G55 contre le canal orienté signé) est borné par la variation des MÊMES poids ((|w0|+|w_{n−1}|+Σ|Δw|)/2).
- `prime_orientation_mass_bound` : G4 sur vrais premiers : |G15−G51| ≤ p_{a+n}·log p_{a+n} (transitions orientées, poids de masse) ; `prime_dwell_character_mass_bound` : séjours et caractère ne sont pas deux budgets indépendants, même borne p log p.
- `passage_magnitude_radial_ledger` : registre exact du passage : écart de position d'occurrence = décalage de hauteur + T_e·log(1 + (6·magnitude + classe)/p_r) + (T_e log λ_e − T_l log λ_l) ; aucune part du registre supprimée. **Pertinent (c) : l'écart premier (magnitude, classe mod 6) entre dans le registre de passage, avec β via log λ.**
- `occurrence_expected_cells_separated` : un certificat d'écart (π ≤ T·log(p_attendu/p_occ)) sépare les cellules de pivot ; « ne permet pas de les identifier dans une contradiction ». `cell_separation_with_exact_synchronization` : séparation géométrique + synchronisation spectrale locale (`localSynchronization`) sur le même rang, somme infinie conservée. `chain_states_match`, `spectral_dwell_character_variation` (aucune borne uniforme de variation introduite).
- Raccord du pivot : `pivot_upper_contact_lt_exp_width` (dernier contact du pivot < q·e^{π/T}, strict même au cas frontière) ; `pivot_upper_below_expected_of_exp_margin` ; `pivot_phase_residual_threshold` (grossière, nom historique) ; `pivotResidual` (distance log exacte au contact supérieur sélectionné, ∈ [0, π/T[, `pivotResidual_bounds`) ; `pivot_log_contact_ratio` ; `pivot_reading_iff_residual` : p ≤ dernier contact ⟺ log(p/s) ≤ résidu (seuil exact dans les deux sens, « ne produit pas l'obligation de lecture ») ; `pivot_reading_excluded_of_residual_gap` ; `pivot_gemini_boundary` (frontière entière) ; `passage_reading_excluded_of_residual_gap` ; `expected_reading_excluded_of_magnitude_gap` (la comparaison stricte résidu < log(1+(6m+c)/p) « reste une obligation » ; la décomposition de l'écart seule ne la démontre pas -> OUVERT).
Lecture : la lecture de l'événement premier suivant dans la cellule du pivot est un test discret (écart premier vs résidu de phase) — lien (c), mais l'inégalité clé résidu vs log-écart n'est pas démontrée.

======================================================================
## 9. BackgroundModulation.lean (297 l.)
Rôle : progression du fond li et modulation d'un zéro (et son conjugué) dans le canal de comptage J(x)=Σ_{p^m≤x}1/m ; b_ρ(x) = −2 Re Ei(ρ log x). Primitive locale de e^w/w en hypothèse explicite `hF` (Mathlib n'a pas Ei). « Tout est DÉMONTRÉ, pour toute position radiale ». Aucun sorry/axiome dans le code.
### COMPILÉ
- Définitions : `countingModulationDensity`, `backgroundRelativeModulation` (−2 t^{β−1} cos(T log t)), `cellBackground` (Δli = ∫dt/log t), `cellModulation`, `modulationExtremum` (D_k = exp((π/2+kπ)/T)).
- `cpow_zeroPoint_div_re`, `counting_pair_hasDerivAt` : b_ρ' = −2 x^{β−1}cos(T log x)/log x (sous `hF`).
- `countingModulation_over_background`, `pairContribution_hasDerivAt`, `counting_modulation_eq_raw_derivative` : rapportée au fond, la modulation du canal de comptage EST la dérivée de la contribution brute du canal ψ (« normaliser le canal de comptage par le fond, c'est lire le canal brut »).
- `backgroundRelativeModulation_abs_le` (≤ 2x^{β−1}, toute position radiale), `_onLine` (≤ 2x^{−1/2}), `background_envelope_tendsto_zero` : la stabilité relative au fond vaut pour TOUTE partie réelle < 1 : elle ne lit pas le régime, ne peut pas porter l'échelle ON (NO-GO : domination par le fond aveugle à β).
- `backgroundRelativeModulation_onScale`, `onScale_envelope_flat_iff` : à l'échelle ON, l'enveloppe x^{β−1/2} est plate (même valeur en deux abscisses distinctes) ⟺ ON (CARACTÉRISATION, non obligation).
- `backgroundRelativeModulation_extremum` (s'annule en D_k), `extremum_contact_offset` : log D_k − log C_k = arctan(β/T)/T (ON : arctan(1/(2T))/T) : les contacts sont un repère des extrema, non ces extrema. RIGIDITÉ exacte (β, T) → décalage extremum/contact.
- `cellBackground_nonneg`, `cellModulation_abs_le` (|Δb| ≤ 2a^{β−1}·Δli, individuelle), `cellModulation_abs_le_onLine`, `cellModulation_abs_le_at_contacts` (cellules [C_k, C_{k+1}], k ≥ 0).
Manque exposé : aucun énoncé ne relie la somme de toutes les modulations à J − li (aucune formule explicite de J dans le dépôt) ; aucun ne borne le reste collectif -> OUVERT/TROU.

======================================================================
## 10. PrimeCellError.lean (280 l.)
Rôle : erreur signée E(N)=S(N)−N²/2 du but (S(N)=Σ_{3<p<N}Λ(p)(N−p)) décomposée EXACTEMENT par cellules [p_k,p_{k+1}] entre premiers consécutifs, fenêtres de 12/24/36 transitions. « Tout est démontré (axiomes standard). Le contrôle de ϑ₃(M)−M d'exposant θ<1 n'est PAS démontré. » Aucun sorry/axiome dans le code.
### COMPILÉ
- Objets : `primeTail` (S), `goalError` (E), `cellTheta` (ϑ₃(M)=Σ_{3<p≤M}log p), `tailWeight`, `cellIncrement`. `primeTail_eq_sum`, `cellTheta_eq_sum/_succ/_zero`.
- `primeTail_succ`, `goalError_succ` : pas exact E(N+1) − E(N) = ϑ₃(N) − N − 1/2. `goalError_eq_sum`, `goalError_sub_eq_sum` : E(n) − E(m) = Σ_{m≤M<n}(ϑ₃(M) − M − 1/2).
- `not_prime_between`, `cellTheta_on_cell` (ϑ₃ constant sur [p_k, p_{k+1}[), `sum_Ico_mid`.
- `goalError_in_cell` : pour p_k ≤ N ≤ p_{k+1}, E(N) − E(p_k) = (N−p_k)ϑ₃(p_k) − (N²−p_k²)/2 (bord partiel) ; `goalError_cell` : cellule entière : E(p_{k+1}) − E(p_k) = g_k·ϑ₃(p_k) − (p_{k+1}²−p_k²)/2 (écart g_k exact entre premiers consécutifs). **Pertinent (c) : l'erreur du but se lit EXACTEMENT par les écarts premiers discrets g_k.**
- `goalError_window`, `goalError_window_profile` (m pair, p_k>3 : somme des pas ; fenêtre ≥ 3m entiers ; |#AB−#BA| ≤ 1 `prime_ab_ba_channel_lock` ; « aucune des deux propriétés grammaticales ne porte sur le signe des pas »), `goalError_windows_12_24_36` (planchers p_k+36, +72, +108), `goalError_windows_accumulate` (aucune compensation entre fenêtres imposée), `goalError_initial` (E(N)=−N²/2 pour N ≤ 5 ; E(5)=−25/2), `goalError_cumulative`, `primeMass_goal_split` (primeMass − N²/2 = E + bord + puissances).
- `goal_sides_of_cell_control` : si ϑ₃(M)−M ≤ C·M^θ (resp. M−ϑ₃(M) ≤ C·M^θ) pour tout M ≥ 1 alors côté supérieur (resp. inférieur) du but à exposant 1+θ, constante C+1/2.
### OUVERT
- Contrôle signé de ϑ₃(M) − M à exposant θ<1 : NON démontré (équivalent, via PrimeTransitionDecomposition, à une bande sans zéro ⟹ famille ÉQUIVALENT-À-RH).

======================================================================
## 11. HarmonicRestoringLaw.lean (263 l.)
Rôle : modèle harmonique exact des Tours (mission E224–E230, 2026-10-13) : en t=log x, x^ρ/√x = e^{dt}e^{iTt}, d=β−1/2 : fréquence T (hauteur) sous enveloppe e^{dt} (position radiale). Aucun sorry/axiome dans le code. « L'énergie harmonique DÉTECTE le déplacement radial, elle ne l'interdit pas. Sa conservation n'est jamais posée. » (Le nom « RestoringLaw » : aucune loi de rappel n'est démontrée.)
### COMPILÉ
- `harmonicMode`, `harmonicCompanion`, `harmonicMode_hasDerivAt`/`_companion_`/`_deriv` : y' = dy − Tz ; z' = dz + Ty.
- `harmonicMode_ode` : y'' − 2d y' + (T²+d²) y = 0, vrai pour TOUT (d,T,φ) ; `harmonicMode_ode_onLine` (d=0 : oscillation pure y''+T²y=0).
- `harmonicEnergy_eq` : énergie adaptée E = (T²/2)e^{2dt} quelle que soit la phase ; `harmonicEnergy_hasDerivAt` : E' = 2dE ; `harmonicEnergy_flat_iff` : à T≠0, énergie stationnaire en un point ⟺ d=0 (détecteur exact, ÉQUIVALENT-À-ON local) ; `harmonicEnergy_deriv_sign` : croissante au-dessus de la ligne, décroissante en dessous.
- Paire miroir : `complexMode`, `complexMode_eq/_norm`, `mirrorMode_add` (somme = 2cosh(dt)e^{iTt}), `mirrorMode_sub` (2sinh(dt)e^{iTt}), `mirrorMode_add_norm` (2cosh), `mirrorMode_add_norm_eq_two_iff` (égal 2 en un t≠0 ⟺ d=0), `mirrorMode_add_norm_ge` (≥2).
- `complexMode_bounded_iff` : un mode est borné sur toute la droite ⟺ d=0 ; `zero_mode_bounded_iff_radialFactor` : (zéro réel) borné ⟺ radialFactor = 1 : CARACTÉRISATION, aucun côté démontré. 
- `zeroTerm_normalized_mode` : x^ρ/√x = e^{(ρ−1/2)log x}. `zero_mode_ode_all_beta` : le mode de tout zéro satisfait sa propre équation quelle que soit β. `harmonicEnergy_flat_iff_radialFactor` : énergie stationnaire ⟺ radialFactor=1 (CARACTÉRISATION non dérivation).
- `shiftedCompleted`, `shiftedCompleted_one_sub` (même équation fonctionnelle), `shiftedCompleted_zero_shift` : CONTRE-MODÈLE : Λ(s−δ)Λ(s+δ) a F(1−s)=F(s) et s'annule en ρ±δ : la symétrie fonctionnelle seule n'impose pas d=0 (NO-GO : l'équation fonctionnelle ne verrouille pas la ligne).
Pertinence : la hauteur T = fréquence d'oscillation, β = enveloppe : « fréquence » et « amplitude » sont deux paramètres séparés (d'où la séparation OFF sert via β, pas via T).

======================================================================
## 12. SuccessionInvariants.lean (241 l.)
Rôle : P8 (2026-09-28) : les invariants calculables d'une succession authentique p : e → l SANS cible RH-équivalente. Corrections d'auteur sur P7 (acceptées) : (1) `hinv` ne contredit le but qu'en q>q₀ ; (2) `PVerticalEnergyPush` est ↔ RH : circulaire, évité ; (3) la 1re branche de V4 (T_e<T_l) fusionne A (ΔT>0, Δβ=0) et B (ΔT>0, Δβ≠0) ; vertical pur = A, horizontal pur = C (ΔT=0, Δβ>0), B mixte ; (4) « exclure B est RH » non démontré ; seule l'exclusion de C l'est (`noNullPassage`). Aucun sorry/axiome dans le code.
### COMPILÉ
- `passage_trichotomy_ABC` (S1) : A vertical pur / B mixte / C horizontal pur (depuis l'ordre lexicographique hauteur puis radial). `passage_deltaT_nonneg` : ΔT ≥ 0 sur tout passage (hauteur non décroissante ; la stricte croissance n'est pas ici).
- `passage_grid_translation_of_sameHeight` (mode C) : à même hauteur la grille du later = grille du earlier translatée rigidement par λ_C = exp(Δφ/T). RIGIDITÉ.
- `energyRatio` ; `energyRatio_eq` : R_E(q) = q^{Δβ}·‖ρ_e‖/‖ρ_l‖ exact. `energyRatio_const_of_deltaBeta_zero`, `energyRatio_lt_one_of_vertical` (mode A : constant < 1). `energyRatio_const_iff` : R_E constant en q ⟺ Δβ=0 (deux points q=2,4 suffisent) — IDENTIFICATION : le rapport d'énergie lit Δβ seul. `energyRatio_unbounded_of_deltaBeta_pos` : si Δβ>0, R_E dépasse tout M au-delà d'un seuil (quel que soit ΔT) : signature asymptotique B/C.
- `passage_raccords` : Occ(l) = p_min(e) = p_{n_e+1} et p_min(l) = p_{n_e+2} (deux raccords premiers) ; (via `passage_event_increment`, `occurrence_eq_primeAtRank`). **Pertinent (c) : le passage avance d'exactement un rang premier : discret.**
- `succession_invariants` (P8) : paquet complet (trichotomie, R_E exact, constance ⟺ Δβ=0, raccords, cellule unique contenant chaque raccord sur les deux Tours (`prime_raccord_has_unique_tower_cell`), énergie signée sur rayons (`ray_energy`), excès inter-Tours ≥ 0 `interTowerExcess_nonneg`). « Ce terme compile pour TOUT passage : aucune contradiction n'est disponible à ce niveau, ON ou OFF. » (CONSISTANCE, non preuve).
### OUVERT (question posée par l'auteur)
- Existe-t-il une identité de raccord, imposée par la Tour et M et indépendante de β, que les deux signatures de Δβ (géométrique dans les rayons ; énergétique sur l'axe) ne peuvent satisfaire simultanément ? « Rien de compilé ne la fournit ni ne l'exclut. »
- P6 (imposer E_l = E_e) et P7 (imposer E_l ≤ E_e) : NON faits ici (circulaires).

======================================================================
## 13. CanonicalTransition.lean (234 l.)
Rôle : la flèche entre deux événements canoniques successifs (Tour_n, p_n, EV_n, β_n=1/2) ⟶ (Tour_{n+1}, p_{n+1}, EV_n+1) (auteur 2026-10-01, correction : E140 avait correctement isolé le problème : composante radiale nulle au départ engagé, conservation par la transition NON démontrée). Aucun sorry/axiome, aucune `def` de prémisse (la structure `CanonicalTransition` est une `Prop` de données de passage, pas une prémisse).
### COMPILÉ
- `CanonicalTransition e l` (départ ON engagé, rang +1, premier partagé = minimum attendu de e = occurrence de l ; aucun champ ne porte sur β de l) ; `canonicalTransition_of_passage` : existe sur tout passage parti de la ligne.
- `linePosition`, `phase_eq_linePhase_of_onLine`, `exit_position_fixed_by_departure` : côté départ, la position du premier partagé dans la Tour de départ est sa position dans la Tour de ligne à la hauteur de départ : fixée par (T_e, rang). RIGIDITÉ côté départ.
- `tower_relative_position` : dans une même Tour l'écart de position de deux réels = T·log(q/q')/π : « la grille mesure les écarts par la hauteur seule ». **Pertinent (b) : la lecture de l'écart (log du rapport de deux premiers) donne la hauteur seule dans une Tour donnée.**
- `towerPosition_eq_line_add_residue`, `entry_position_window` : position = position de ligne + D/π avec D (`changeResidue`) strictement entre −1/(2πT) et 1/(πT) cellule ; `entry_cell_eq_line_cell_of_margin` : hors marge, la cellule d'entrée est celle de ligne (aveugle à β).
- `entry_position_determines_radial` : RIGIDITÉ/IDENTIFICATION : à hauteur égale la position d'un même réel dans la Tour détermine la position radiale (arctan injective).
- `transition_shared_prime_shift` : déplacement du premier partagé d'une Tour à l'autre = part de hauteur + D (aucun terme de grammaire). `transition_conserves_iff_shared_prime_shift` et `transition_conserves_iff_entry_position` (ÉQUIVALENT-À-ON local) : β_l = 1/2 ⟺ le déplacement du premier partagé = sa seule part de hauteur ⟺ le premier partagé entre dans la Tour suivante à sa position de ligne.
- `canonical_transition_radial_carrier` : bilan des cinq lectures.
Borne exposée : la liaison Tour–grammaire compilée lit la position d'entrée du premier partagé, elle ne la fixe pas ; les deux membres de l'équivalence sont des données de l'arrivée. Verrou écrit : « le premier partagé entre dans la Tour suivante à sa position de ligne » = OUVERT (face de la clé, ÉQUIVALENT-À-ON de l'arrivée).

======================================================================
## 14. InversePrimeSpectral.lean (221 l.)
Rôle : démarche inverse (E334, auteur 2026-10-18) : premiers ⟶ impulsions de comptage ⟶ signal collectif ⟶ décomposition spectrale ⟶ (fréquences, amplitudes, contacts, (β,T)). Écrit les objets arithmétiques et la normalisation EXACTE ; aucun zéro dans les énoncés §1–§3. Aucun sorry/axiome dans le code (les `#print axioms` sont en fin de fichier, hors namespace).
### COMPILÉ
- `countingJLeft` (J₋(t)=Σ_{n<t}w(n)), `countingJLeft_eq_steps`, `step_test_integral`, `counting_distributional_derivative` : DJ = Σ w(n)δ_n sur ]a,b[ (dérivée distributionnelle ; les impulsions ne sont jamais remplacées par la dérivée ordinaire, nulle entre événements). **Pertinent (c) : le signal arithmétique est une mesure atomique DISCRÈTE (impulsions aux premiers/puissances), pas un continuum de bornes.**
- `normalized_atom_weight` : impulsion en n, normalisée (facteur −u e^{−u/2}/2, CORRECTION de la prescription : pas e^{+u/2}), poids Λ(n)/√n. `normalized_background_density` : fond e^u/u normalisé → e^{u/2}/2. `normalized_mode_density` : la densité de comptage d'un zéro, transportée et normalisée, vaut EXACTEMENT e^{(β−1/2)u}cos(Tu). `normalized_mode_abs_le` : module e^{(β−1/2)u} « seule place de la position radiale ».
- Le signal normalisé est une MESURE (atomes Λ(n)/√n − densité lisse), pas une fonction ; sa représentation spectrale est une égalité au sens des fonctions test, jamais ponctuelle. Régularité : J₀−F lisse sur tout intervalle ouvert sans puissance de premier, saute de w(n) en chaque n ; (prose) aucun énoncé « nulle part dérivable » n'est vrai de J₀−F.
- `IndividualAmplitudeRigidity` (def Prop de caractérisation) ; `individualAmplitudeRigidity_iff` : amplitude intrinsèque constante ⟺ β=1/2 (CARACTÉRISATION). `individualAmplitudeRigidity_all_iff` : pour tous les vrais zéros ⟺ RH (ÉQUIVALENT-À-RH ; « n'est l'hypothèse d'aucune fermeture »).
### OUVERT (explicitement)
- Le maillon précédent « contraintes arithmétiques ⟹ rigidité d'amplitude » : NON démontré ; le dernier maillon (amplitude constante ⟺ β=1/2) n'est qu'une caractérisation. Ce chaînon est précisément le « chaînon manquant » : des impulsions premières discrètes (écarts) vers (β,T).

======================================================================
## 15. MirrorPairExactSum.lean (202 l.)
Rôle : identités exactes (audit E118 / E163b / E172, 2026-10-05) sur le terme BRUT x^ρ/ρ (la Tour) et le terme LISSÉ x^ρ/(ρ(ρ+1)) : signe au contact propre et paire miroir. « Aucune borne n'est transportée d'un objet à l'autre. » Aucun sorry/axiome dans le code.
### COMPILÉ
- `zeroTerm_re_at_contact` (E118) : Re zeroTerm(C_k) = (−1)^k·‖zeroTerm(C_k)‖ : la contribution signée ALTERNE, seule l'amplitude est positive.
- `zeroPoint_mirrorMember` : point miroir = 1 − conj ρ. `mirror_cross_term` : produit du terme par le conjugué du terme miroir = x/(ρ(1−ρ)) (les deux phases en x se compensent exactement). `mirror_pair_normSq` (E163b) : ‖paire‖² = ‖terme‖² + ‖miroir‖² + 2 Re(x/(ρ(1−ρ))). `mirror_cross_re_pos` : terme croisé strictement positif en tout point de l'axe. `mirror_pair_no_internal_compensation` : la paire (zéro + miroir) dépasse strictement chacun de ses deux membres en tout point ; NE dit RIEN de la somme avec les autres zéros. (CONTRAINTE : pas de compensation interne à la paire.)
- Termes lissés : `mirror_cross_term_smoothed` (x/(w(w+2)), w=ρ(1−ρ)), `mirror_cross_re_pos_smoothed`, `mirror_pair_no_internal_compensation_smoothed` (facteur commun c≠0, ex. c=−m multiplicité égale par `zeta_mult_reflect`) : même conclusion pour la paire lissée.
Pertinence (a) : un zéro hors ligne vient avec son miroir (paire) dont l'amplitude de somme est strictement supérieure : appui pour « OFF = paire plus haute » sans compensation interne ; ne règle pas la compensation entre zéros différents.

======================================================================
## 16. WindowCorrespondence.lean (198 l.)
Rôle : correspondance collective par fenêtres canoniques de membres consécutifs (auteur 2026-10-11) ; portage dans RHV6Fresh de la correspondance à deux côtés (historique rhv4_lean, non importé), prouvée depuis rhv3_lean seul. « Aucune prémisse. » Aucun sorry/axiome dans le code (pas de `#print axioms` ici).
### COMPILÉ
- `canonical_MZ_eq_primeAtRank` : M^Z (occurrence reconstruite) d'un membre canonique d'index n = premier de rang n. RIGIDITÉ/IDENTIFICATION : le membre canonique n est lié au n-ième premier. `window_correspondence` : sur une fenêtre n₀..n₀+m−1 : M^Z = p_index, l'occurrence suivante = successeur premier, membres consécutifs. `canonical_occurrence_strictMono`, `canonical_occurrence_injective` (deux membres distincts ⇒ occurrences distinctes, même ordre). **Pertinent (c) : bijection ordonnée zéros canoniques ↔ premiers (discrète) ; chaque zéro canonique a SON premier.**
- `window_gap_telescope` : Σ(p_{n₀+k+1}−p_{n₀+k}) = p_{n₀+m}−p_{n₀}.
- `windowMembers`, `windowMembers_card`, `window_raccord` : fenêtre concaténée = réunion disjointe (ni omission ni double compte).
- Fibres de hauteur : `fiber_contiguous`, `canonical_fiber_finite`, `window_fiber_completion` (toute fenêtre contenue dans une fenêtre de fibres complètes), `fiber_mirror_stable` (le miroir d'un membre canonique est un membre canonique de même hauteur), `window_completion_mirror`. « Appartenance à une fibre ≠ localisation entre contacts : rien ici ne lit une cellule de Tour. »
- `group_complement_hasSum` : pour toute sélection finie S de rangs, les contributions lissées normalisées des AUTRES rangs ont pour somme le reste lissé normalisé moins la somme SIGNÉE de S (aucun signe retiré). `window_group_split` : reste = historique (rangs < n₀) + fenêtre + complément (série convergente), tous signés.

======================================================================
## 17. GrammaticalRaccordJump.lean (194 l.)
Rôle : raccord grammatical au saut d'un événement premier, contacts partagés (théorèmes A et B du programme d'auteur 2026-10-15) : A = identité du saut collectif des zéros à chaque événement premier ; B (forme exacte) = condition de ligne sur un contact ⟺ ON. « Rien dans ce module n'est une prémisse, un sorry, un admit ni un axiome. » (prose ; aucun dans le code).
### COMPILÉ
- `psi_step` (ψ(N+1)−ψ(N)=Λ(N+1)), `primeAtRank_ge_three` (rang ≥ 1 ⇒ p ≥ 3), `psi_step_at_prime_event` (ψ(p)−ψ(p−1)=log p). `exactRemainder_step`.
- `collective_jump_at_prime_event` (THÉORÈME A) : au premier p=p_n (n ≥ 1), la contribution collective de TOUS les zéros non triviaux (différence du résidu spectral entre p−1 et p) = log p moins la seconde différence du fond lisse (`stepAt backgroundPrimitive`). Identité sur la famille authentique, sans hypothèse radiale (ne contraint pas β) ; vient de `arithmetic_eq_spectral`. **Pertinent (c) : saut discret à chaque premier = seul endroit où les poids exacts entrent dans la famille des zéros.**
- `complement_forced_at_prime_event` : pour toute partie S d'indices (ex. le paquet de hauteur de l'arrivée) la contribution du complément au saut = saut exact − fond − contribution de S (identité, aucune borne). `collective_jump_at_arrival_occurrence` : instance à Occ(l)=p_{n_l}.
- `contactPlusAt_eq_succ`. `shared_consecutive_contacts_same_height` : deux Tours qui partagent deux contacts consécutifs ont la même hauteur (T=π/log(C_{k+1}/C_k)) ; `shared_consecutive_contacts_same_member` : même hauteur ET même partie réelle (inversion tangentielle, sans hypothèse de branche de phase) : RIGIDITÉ/IDENTIFICATION : deux contacts consécutifs identifient le zéro. `distinct_heights_no_shared_consecutive_contacts` : deux Tours de hauteurs distinctes (ON comprises) ne partagent jamais deux contacts consécutifs.
- `contact_eq_line_iff_onLine` (THÉORÈME B, forme exacte) : un contact d'un membre = contact de la Tour de ligne à sa hauteur ⟺ ON ; CARACTÉRISATION du but radialFactor=1 (ÉQUIVALENT-À-ON local), « pas une loi ».
- `grammar_contacts_admit_any_radial` : NO-GO : pour toute β ∈ ]0,1/2], les contacts lineContact·λ (1 ≤ λ < e^{1/(2T²)}) satisfont toutes les obligations de contact connues : la grammaire n'impose pas λ=1.
Théorème B au sens de l'auteur (« la condition ne peut pas être satisfaite par une arrivée à β'<1/2 ») : seulement reformulée comme équivalence, non démontrée comme impossibilité à partir des poids premiers -> OUVERT.

======================================================================
## 18. TowerTwoSidedRoom.lean (180 l.)
Rôle : la place d'une Tour parmi TOUTES les autres, bloquée par le haut (elle s'enroule dans toutes celles qui la précèdent) et par le bas (toutes celles qui la suivent s'enroulent en elle) ; ordre des membres = hauteur d'abord, position radiale ensuite (paramètre d'auteur 2026-10-04). Aucun sorry/axiome, aucune prémisse `def P… : Prop` (`TowerRoom` est un objet). Sondes hors build : `experiments/tower_two_sided_room_probe/` (non lues).
### COMPILÉ
- `contactMinusAt_eq_windingContact`. `TowerRoom z` (def Prop objet : double obstruction `WindingNested` sur tous les membres, tout k ≥ 1). `towerRoom_of_riemannHypothesis` : NÉCESSAIRE : sous RH toute Tour a sa place (donc `TowerRoom` ⟸ RH ; non dérivé de l'arithmétique : ÉQUIVALENT-À-RH-ish, ne doit pas servir d'entrée).
- `towerRoom_squeeze` : si TowerRoom l, à tout k ≥ 1 : 1 < C_k(b) < C_k(l) < C_k(e) (encadrement par toutes les autres, plancher 1).
- `windingContact_lt_of_radial_lt` : à hauteur égale, la Tour de β plus grand s'enroule dans l'autre (contacts plus petits). `mirror_takes_room_below` : pour β<1/2, le miroir suit z (même hauteur, β plus grand), s'enroule en lui à tout indice et garde son pas : RIGIDITÉ de l'ordre miroir.
- `room_parameter_model_with_mirror_pair` : monde témoin de paramètres : quatre Tours (1/2,1), (1/4,4), (3/4,4), (1/2,8) satisfont la double obstruction avec une paire miroir hors ligne à la même hauteur : la double obstruction n'EXCLUT PAS une paire miroir (NO-GO : TowerRoom seul ne ferme pas ; le modèle « ne lit ni les premiers ni le poids exact »).
- `renewed_captivity_iff_no_translation` : (pas e→l vertical, puis l→b, T_l ≥ 2) captivité locale de b dans l au premier de l'événement ⟺ radialFactor(l)=1 ; aucun côté dérivé.
- `WindingNestedAtInfinity` ; `windingNestedAtInfinity_of_precedes` : sans prémisse, toute Tour qui en suit une s'enroule en elle à l'infini (hauteur plus grande par profondeur ; même hauteur par translation vers l'intérieur), toutes positions radiales ; `TowerRoomAtInfinity`, `towerRoomAtInfinity` : toute Tour a sa place à l'infini, sans prémisse. `TowerRoom` (tout k ≥ 1) reste non dérivé -> OUVERT.
Pertinence (a)/(e) : la double obstruction à l'infini est acquise ; à k ≥ 1 elle équivaut à des propriétés RH-équivalentes ; elle ne donne pas la croissance stricte T_E < T_L.

======================================================================
## 19. TowerWinding.lean (170 l.)
Rôle : l'enroulement des Tours à indice de contact fixé (E151, auteur 2026-10-02) : à k fixé les cellules des zéros successifs rapetissent ; vaut pour tout β>0 (mondes témoins compris) ; « il ne lit pas la position radiale ». Aucun sorry/axiome/prémisse.
### COMPILÉ
- `windingContact β T k` = exp((arctan(T/β)+kπ)/T) ; `windingContact_half` (β=1/2 = contact de ligne), `windingContact_pos`, `phase_pos`.
- `phase_increment_lt` : T·(arctan(T'/β)−arctan(T/β)) < (T'−T)/2 (la phase croît moins vite que la hauteur).
- `windingContact_strictAnti_height` : EMBOÎTEMENT STRICT : à k ≥ 1 fixé, le contact décroît strictement quand la hauteur monte, pour tout β>0. **Pertinent (e) : une hauteur plus haute = contacts plus intérieurs à indice fixé, indépendamment de β.** `windingSegment_nested`.
- `windingContact_sameHeight` : à même hauteur, aucun enroulement : translation rigide, même facteur pour tout k (rapport e^{(arctan(T/β')−arctan(T/β))/T}).
- `cell_height_window` : réel q dans la cellule k ⇒ kπ < T log q < (k+1)π + π/2. `cell_empty_above_height` : au-delà de la hauteur ((k+1)π+π/2)/log 2 la cellule k ne contient aucun réel ≥ 2 (prose : pour k=4, seuls T_1 et T_2 parmi tous les zéros ont hauteur < 24,93). Lien discret : un premier q n'est dans la cellule k que dans une fenêtre de T log q.
- `contact_below_of_height` : tout premier traverse tout indice fixé et s'enfonce sans retour (dès T log q ≥ kπ+π/2). `windingContact_position` : le contact k d'une Tour (β',T') lu dans (β,T) est à la position (T(φ'+kπ)/T' − φ)/π : contraction T/T' de l'indice.
Pas de sorry. Pas de lecture de β : l'enroulement est la contraction du pas (régime vertical) lue à indice fixé.

======================================================================
## 20. WindingReadingChain.lean (157 l.)
Rôle : chaîne de lecture, d'enroulement et de compensation entre zéros (auteur 2026-10-19, 21e message) : Z_n=(β_n,T_n) → enroulement → contacts C_{n,k} → lecture des événements premiers → raccord avec la Tour n+1 → compensation signée. Compilé par composition de théorèmes existants. Aucun sorry/axiome dans le code.
### COMPILÉ (toute position radiale sauf la réduction)
- `winding_contacts` : contacts propres et pas log π/T. `winding_pitch_contracts` : T_e<T_l ⇒ π/T_l < π/T_e (alias de `arrival_frequency_rises`) : **« Fréquence croissante »**, conditionnel à T_e<T_l (hypothèse hV, vertical).
- `same_tower_full_pitch_inter_tower_half` : pas π/T dans une Tour ; séparation des contacts d'indice zéro entre deux Tours < demi-pas (`interMemberLogSeparation_lt_half_pitch`).
- `passage_reading_chain` : sur tout passage vertical (T_e<T_l donné en hypothèse hV) : ordre des hauteurs, ordre des fréquences, lecture du précédent (`next_zero_reads_previous` : successeur déterminé, rang +1, premier minimum attendu, hauteur du précédent retrouvée par T_e = π/(π/T_l − cascadeIncrement)), contacts des deux Tours, enroulement du suivant dans le précédent à l'infini (`windingNestedAtInfinity_of_precedes`), additivité de `cellModulation` sur cellules adjacentes, contribution du suivant = reste lissé − part fixe des autres vrais zéros (`imposed_contribution_eq`). **Pertinent (b)/(c)/(e) : T_e est lu depuis T_l et l'incrément de cascade (lecture discrète) ; la croissance de fréquence est hypothèse (hV), pas conséquence.**
- RÉDUCTION de la prémisse : `radialShiftAt_nonneg_of_on` / `radialShiftAt_nonneg_of_on_departure` : depuis un départ ON, passage qui monte, la part radiale est ≥ 0 à toute rencontre. `noRadialShift_of_nonneg_of_one_sided`, `noRadialShift_of_one_sided` : il suffit qu'à UNE rencontre le contact du suivant ne dépasse pas la position fixée par la seule hausse de fréquence (inégalité à une rencontre, sans tolérance). `one_sided_iff_contact_le` : forme en contacts : C_{l,k} ≤ C_{e,k}·exp(lineHeightShift). `one_sided_iff_onLine` : équivalent à l'arrivée ON, « quantifiée de la force de RH » : ÉQUIVALENT-À-RH (face de la clé).
Portée (prose) : « la transmission universelle n'est pas dérivée » -> OUVERT.

======================================================================
## 21. WindowComparison.lean (153 l.)
Rôle : comparaison de fenêtres de zéros (E197, 2026-10-11) : identités de chaîne exactes (reste, historique retiré, groupes successifs, complément) et borne de groupe √x sous ON des membres du groupe. L'expérience E197 (`experiments/e197_window_comparison.py`) est hors Lean : « sur toutes les fenêtres, la même identité exacte relie le reste... ; seule la taille relative des termes varie avec la hauteur » (EXPÉRIMENTAL, chiffres non fournis ici). Aucun sorry/axiome dans le code.
### COMPILÉ
- `fiber_chain_telescope` : P_{h_K} − P_{h_0} = Σ fibres ]h_i,h_{i+1}]. `remainder_window_chain` : R − P_{h_0} = Σ fibres + Q_{h_K}. `historyRemoved_shift` : retrait(H) = groupe ]H,H'] + retrait(H'), sans condition. `historyRemoved_chain`.
- `fiberWeight_eq_zero_of_le`. `nextFiberSum_le_sqrt_of_onLine` : si tous les membres de hauteur dans ]H,H'] sont ON, ‖fibre(x)‖ ≤ fiberBudget(H,H')·√x. `groupSignal_le_sqrt_of_onLine` : borne conjointe. (CONTRAINTE : ON du groupe ⇒ borne √x sur le groupe : sens ON ⇒ borne ; le sens inverse est `nextFiber_onLine_of_sqrt` de StageCell.)
- `certified_estimate_of_history_estimate` : sous historique ON jusqu'à H ≥ 28, une estimation du retrait de l'historique d'exposant θ donne celle du retrait certifié d'exposant max(θ,1/2) : on peut lire l'estimation à la position de la fenêtre (utilise `certifiedPart`, `fiberBudget 28 H`).
Pertinence (a) : lecture de la fenêtre [H,H'] contre l'historique ; la constante 28 vient d'ailleurs (non justifiée ici).

======================================================================
## 22. ReadingArithmetic.lean (138 l.)
Rôle : contenu arithmétique exact de la lecture de la seconde Tour (« destruction de V », 2026-09-26) : la lecture est une inégalité entre π/T et un écart logarithmique de premiers consécutifs. Aucun sorry/axiome dans le code.
### COMPILÉ
- `towerPosition_sub` : position(q₂) − position(q₁) = T·log(q₂/q₁)/π (linéaire en log). **Pertinent (b) : la différence de positions de deux premiers ne lit que T et le log du rapport.** `sameRing_imp_gap_lt_pi` : même anneau ⇒ T·log(q₂/q₁) < π. `coordinate_lt_of_gap_ge_pi` : T·log(q₂/q₁) ≥ π ⇒ coordonnée du pivot strictement inférieure (un pas entier π/T sépare). **Pertinent (c) : seuil discret en écart premier : π ≤ T·log(p_{n+1}/p_n).**
- `secondTower_reads_of_gap_ge_pi` : si π ≤ T·log(p_min(z*)/Occ(z*)) alors la seconde Tour lit l'occurrence (lecture C acquise dès que l'écart log est ≥ π/T).
- `mirror_phase_lt` (β<1/2 : phase du miroir < phase du membre), `towerPosition_mirror_sub`, `pivotCoordinate_mirror_mem` : la coordonnée du miroir = celle du membre ou +1 (recul du miroir d'au plus un anneau ; « n'impose aucune position »).
- `riemannHypothesis_iff_noLowerSide` : ÉQUIVALENT-À-RH : RH ⟺ aucun zéro de côté β<1/2.
### RETIRÉ / RÉFUTÉ (prose du docstring)
- « Destruction (auteur 2026-09-26) » : la notion « V » et tout ce qui la confrontait à une référence d'un autre zéro sont retirés : `secondTower_verification_imp_gap_lt_pi`, `pair_collision_is_sameRing_and_not_of_consecutive`, `secondTower_readings_iff_noLowerSide`, `riemannHypothesis_iff_secondTower_readings` (dépendaient de `pair_constats_exclusive`/`pair_towers_false`, supprimés). Cible de fermeture : `riemannHypothesis_iff_noLowerSide`.

======================================================================
## 23. RemovalExponent.lean (119 l.)
Rôle : exposant exact du retrait de l'historique R − P_H sur toute fenêtre finie d'événements premiers (auteur 2026-10-11 : « démontre le retrait d'exposant »), canal lissé. Caractérisation EXACTE, aucune borne d'exposant < 1 démontrée (seul θ=1, `removal_increment_le` cité). Aucun sorry/axiome dans le code.
### COMPILÉ
- `historyRemoved_eq_tail` : sur la fenêtre le retrait signé = queue Σλ_r Q_H(x_r) (identité exacte).
- `followingSum_le_of_zero_free_above` : si tout zéro au-dessus de H a Re ≤ θ alors ‖Q_H(x)‖ ≤ budget(H)·x^θ. `removal_estimate_of_zero_free_above` : retrait d'exposant θ sur TOUTE fenêtre, constante budget(H).
- `zero_free_above_of_removal_estimate` : réciproquement, estimation d'exposant θ (même à un seul point) force tout zéro au-dessus de H sous θ (« lecture du pôle », via `followingSum_growth_bounds_each`).
- `removal_estimate_iff_zero_free_above` : les exposants admissibles du retrait sont EXACTEMENT les majorants des parties réelles des zéros au-dessus de H : ÉQUIVALENT-À-RH (famille) ; aucun côté dérivé. 
- `removal_estimate_reads_arrival` : au-dessus de H<T_l, toute estimation d'exposant θ lit l'arrivée ET son miroir : max(β_l, 1−β_l) ≤ θ (CONTRAINTE : la borne sur l'historique lit les zéros AU-DESSUS, donc l'arrivée, y compris par miroir).
Pertinence (a) : le retrait de l'historique est un test sur TOUS les zéros au-dessus de H : aucune lecture locale ; le OFF est lu par β (via θ ≥ max(β,1−β)), pas par la hauteur.

======================================================================
## 24. LinkedProduction.lean (108 l.)
Rôle : « zêta produit les zéros, ils sont liés » (auteur 2026-09-30) : à partir de l'état engagé sur la ligne, sans accorder aucun hors-ligne, applique au membre d'arrivée toutes les liaisons compilées (ordre, miroir, grammaire première, somme, côté arithmétique, fonction réelle). Aucun sorry/axiome/prémisse dans le code. Conclusion de prose : « la position radiale du membre d'arrivée n'est pas un degré de liberté ; elle est fixée par le côté arithmétique seul, dans toute représentation » ; borne : le point 5 est une équivalence : « où le régime est écrit, pas ce qui y est écrit ».
### COMPILÉ
- `vertical_arrival_written_in_arithmetic` : sur un passage vertical (T_e<T_l donné), arrivée ON ⟺ dans toute représentation spectrale `Rep` du reste arithmétique, tout exposant de poids non nul à la hauteur d'arrivée est sur la ligne (utilise `vertical_arrival_onLine_iff_fibre_singleton`, `Rep.no_intruder`, `Rep.recovers_member`). Équivalence : ÉQUIVALENT-À-ON local.
- `engaged_linked_production` (7 conjoints, sous o vertical, e ON, hJ) : (1) tout passage parti de e a la même arrivée (unicité du suivant `passage_successor_unique`) ; (2) miroir de l'arrivée de même hauteur, égal à elle ⟺ ON ; (3) il existe un raccord grammatical `GrammaticalRaccord` dont l'événement = événement premier reconstruit du rang d'arrivée ; (4) l'arrivée figure dans toute `Rep` avec sa position radiale, sa hauteur et un poids non nul ; (5) elle n'est pas retirable (`no_member_removable` : le canal sans elle ≠ le reste entier) ; (6) arrivée ON ⟺ tout exposant de Rep à cette hauteur sur la ligne ; (7) en ligne, la fonction réelle de la ligne s'annule à sa hauteur (`lineValue_member_onLine`).
Pertinence (a)(c) : « non retirable » + poids non nul : chaque zéro est présent dans toute représentation spectrale ; rigidité d'unicité du suivant. N'établit pas quel β y est écrit -> OUVERT.

======================================================================
## 25. GrammarForcesStop.lean (61 l.)
Rôle : « le test dans l'autre sens » (auteur 2026-09-28) : M^Z=M (grammaire des premiers) en prémisse : deux énoncés distincts portant ce nom : grammaire par RANG (inconditionnelle, aveugle à β et T) et grammaire par HAUTEUR (`grammarsAgree_iff_riemannHypothesis`, ⟺ RH). Aucun sorry/axiome dans le code.
### COMPILÉ (seulement 2 théorèmes dans le fichier)
- `rank_grammar_forces_no_displacement` (G2) : un zéro hors ligne (hypothèse `PIsOffCriticalLine`, s'il existait) fournit un passage satisfaisant TOUTE la grammaire par rang (n+1, raccord, Occ<) avec `interTowerExcess = 0` (J=0) : cette grammaire ne force aucune amplitude (c'est d'elle que parlait `double_constraint_required_displacement`, RayEnergy D3 : « la double contrainte exige seulement J ≥ 0 »). NO-GO : la grammaire par rang ne sépare pas ON de OFF.
- `rank_grammar_unconditional` (G3c) : la grammaire par rang est vraie sur tout passage sans condition (alias de `passage_event_increment`).
### ABSENT / TROU
- Le docstring annonce « G1 » (sous la grammaire par hauteur, J strictement positive sur tout passage, la hauteur progresse, Δβ=0, le rayon d'arrêt du LATER est celui de β=1/2 : « la géométrie sait où s'arrêter ») et G3 (« J>0 partout EST la grammaire par hauteur, et toutes deux sont RH ») : AUCUN théorème G1 ni G3a/b dans ce fichier (section G1 vide ; seules G2 et G3c présentes). Ces énoncés ne sont pas compilés ICI (peut-être dans d'autres fichiers : non vérifié).
- Prémisse (prose) : prendre M^Z=M par hauteur en prémisse = prendre RH (ÉQUIVALENT-À-RH).

======================================================================
## 26. Universalization.lean (41 l.)
Rôle : niveau UNIVERSALISATION (maîtres finaux 2026-09-23 §9 ; destruction de V 2026-09-26) : `RiemannHypothesis` n'apparaît que dans ce module et dans `RHV6Closure.lean` (affirmation de prose). Aucun sorry/axiome.
### COMPILÉ
- `riemannHypothesis_of_noOff` : aucun zéro OFF (∀ z, ¬ PIsOffCriticalLine) ⇒ RH (via `thm_riemannHypothesis_of_allUpperOnCriticalLine`, chaîne RHV3Lean compilée). `riemannHypothesis_of_noLowerSide` : aucun membre de côté β<1/2 ⇒ RH (via `off_lowerSide` : côté bas ou miroir bas). Ces deux sont le sens « aucun zéro hors droite ⟹ RH » (ÉQUIVALENT-À-RH, c'est la clé elle-même).
### RETIRÉ (prose)
- Destruction (2026-09-26) : retirés `riemannHypothesis_of_constats`, `mirror_lock_iff_counted_lt`, `riemannHypothesis_of_pairTowers`, `riemannHypothesis_of_pairTowers_counted`, `riemannHypothesis_of_secondTower_readings`, et les modules `Terminal/PairContradiction.lean`, `Terminal/TwoTowersComparison.lean` (câblaient RH sur la notion « V » : dernier rayon de la seconde Tour comparé à p_min(z), référence d'un AUTRE zéro). « Seule reste la chaîne RHV3Lean, jamais remise en cause ». Le sens RH ⟹ … « n'est jamais étudié ni mentionné » (prose ; contredit en pratique : plusieurs fichiers de ma liste prouvent `…_of_riemannHypothesis`, voir CONTRADICTIONS).

======================================================================
# PERTINENT POUR LA DEMANDE
Légende : (a) domination du premier zéro ON / fréquences plus hautes ; (b) la lecture de l'écart donne la hauteur seule ; (c) identifiabilité d'un signal depuis les seuls écarts premiers (discrets) ; (d) passage ON/OFF (OFF sert l'écart par β, pas par T) ; (e) croissance stricte de la fréquence attendue. Statut entre crochets.

## (a) Domination du premier zéro ON, fréquences plus hautes, reste
- AuthenticPassageProfile.anchor_constraints_at_passage [COMPILÉ, sous ancre ON h₁ hypothèse explicite] : aucun membre sous le premier ; enveloppe du premier constante 2/√(1/4+T₁²) sur tout l'horizon ; enveloppe d'un départ ON dominée par celle du premier (`pairAmplitude_onLine_le_of_height`) ; retrait exact du premier (r_1 = R − c_1). `universal_captivity_of_all_onLine` [COMPILÉ, conséquence de « tout ON », non entrée] : chaque Tour reste dans le champ du premier.
- FirstZeroContactComparison.contact_log_ratio / passage_first_zero_comparison [COMPILÉ] : log(C_{l,k}/C_{1,k}) = log λ_l + lineHeightShift ; `lineHeightShift_neg*` : hauteur > T₁ ⇒ contacts strictement plus intérieurs à tout k ≥ 1 (k ≥ 0 si T₁ ≥ 1/2). `upper_bound_one_only_below_one`, `exists_shifted_grid_nested_in_first`, `contact_order_of_window`, `interlacing_blind_of_window` [COMPILÉ, NO-GO] : l'ordre/entrelacement des contacts avec le premier est AVEUGLE à β ; il ne fournit pas λ ≤ 1. Donc « domination par le premier » côté contacts ne verrouille pas β.
- GrammarTransportLaw.interlacing_of_onLine, interlacing_iff_factor_bound [COMPILÉ] : entrelacement ⟺ borne du facteur radial ; vrai pour ON ; n'identifie pas ON.
- StageCell.precedingSum_le_budget_of_onLine / expected_next_fiber_bound / expected_next_fiber_window_bound [COMPILÉ] : sous historique ON jusqu'à H (le premier ON compris), le passé est dominé par budget(H)·√x ; l'attendu de la fibre suivante est enfermé dans C·x + B_H√x + budget(H')·x. Le terme linéaire budget(H')·x n'est PAS un √x (`fixed_cut_budget_not_sqrt`, NO-GO COMPILÉ).
- WindowComparison.nextFiberSum_le_sqrt_of_onLine, certified_estimate_of_history_estimate [COMPILÉ] : ON du groupe ⇒ √x ; changement de position de l'estimation sous historique ON (H ≥ 28).
- TowerWinding.windingContact_strictAnti_height [COMPILÉ] : à k ≥ 1 fixé, hauteur plus haute ⇒ contact strictement plus petit, pour tout β > 0 (fréquences plus hautes dominées « en contacts » par le plus bas).
- TowerTwoSidedRoom.windingNestedAtInfinity_of_precedes / towerRoomAtInfinity [COMPILÉ sans prémisse] : toute Tour qui en suit une s'enroule en elle à l'infini. `TowerRoom` (k ≥ 1) et `towerRoom_of_riemannHypothesis` : TowerRoom non dérivé ; `room_parameter_model_with_mirror_pair` [COMPILÉ, NO-GO] : la double obstruction n'exclut pas une paire miroir.
- MirrorPairExactSum.mirror_pair_no_internal_compensation(_smoothed) [COMPILÉ] : une paire (zéro hors ligne + miroir) est strictement plus grande que chaque membre, en tout point : pas de compensation interne ; rien sur la compensation avec les autres zéros.

## (b) La lecture de l'écart donne la hauteur seule
- ContinuousProgression.phase_increment_eq_of_sameHeight [COMPILÉ] : ΔΘ_n ne dépend que de (T,n), jamais de β. `phase_increment_pos`, `phase_increment_le_height_mul_log_two` (Bertrand), `phase_increment_ge_height_mul_log_one_add_inv` / `_two_div` (plancher mobile) [COMPILÉS].
- CanonicalTransition.tower_relative_position [COMPILÉ] : écart de position de deux réels dans une Tour = T·log(q/q')/π : « la grille mesure les écarts par la hauteur seule ». ReadingArithmetic.towerPosition_sub (même énoncé) ; `coordinate_lt_of_gap_ge_pi` : seuil T·log(q₂/q₁) ≥ π.
- JointParameterReading.inversion_from_consecutive_contacts [COMPILÉ] : deux contacts consécutifs authentiques d'un même zéro rendent T = π/log(C_{k+1}/C_k) puis β = T/tan(T log C_k). GrammaticalRaccordJump.shared_consecutive_contacts_same_height / _same_member [COMPILÉ] : deux contacts consécutifs identifient (T puis β) : RIGIDITÉ (mais contacts supposés CONNUS, non prédits ; écarts premiers ≠ contacts).
- CanonicalTransition.exit_position_fixed_by_departure [COMPILÉ] : la position du premier partagé dans la Tour de départ est fixée par (T_e, rang). `entry_position_determines_radial` [COMPILÉ] : à hauteur égale, la position d'un même réel détermine β (lecture de β, pas de T, par la position d'entrée).
- WindingReadingChain.passage_reading_chain / `next_zero_reads_previous` [COMPILÉ] : T_e retrouvé depuis T_l et l'incrément de cascade (lecture de la hauteur du précédent).
- HarmonicRestoringLaw : T = fréquence d'oscillation, β = enveloppe : deux paramètres indépendants [COMPILÉ].

## (c) Identifiabilité d'un signal depuis les seuls écarts premiers (discrets)
- InversePrimeSpectral.counting_distributional_derivative, normalized_atom_weight, normalized_mode_density [COMPILÉ] : le signal arithmétique est une MESURE ATOMIQUE discrète (poids Λ(n)/√n en chaque n) moins une densité lisse ; chaque zéro apporte exactement e^{(β−1/2)u}cos(Tu). Pas de continuum de bornes : impulsions aux premiers. `individualAmplitudeRigidity_iff`/`_all_iff` [ÉQUIVALENT-À-RH] : amplitude constante ⟺ β=1/2. Chaînon « contraintes arithmétiques ⟹ rigidité » : OUVERT, explicitement non démontré (= le chaînon manquant).
- GrammaticalRaccordJump.collective_jump_at_prime_event, complement_forced_at_prime_event [COMPILÉ, identités, ne contraignent pas β] : saut discret à chaque premier = log p moins seconde différence du fond ; entrée des poids exacts dans la famille des zéros.
- PrimeCellError.goalError_cell / goalError_window / goalError_in_cell [COMPILÉ] : l'erreur signée E(N) se lit EXACTEMENT par cellules entre premiers consécutifs avec l'écart g_k (E(p_{k+1})−E(p_k) = g_k ϑ₃(p_k) − (p_{k+1}²−p_k²)/2). `goal_sides_of_cell_control` : contrôle signé de ϑ₃(M)−M à exposant θ ⇒ but à 1+θ. Contrôle θ<1 : OUVERT (équivalent à bande sans zéro).
- PrimeTransitionDecomposition.prime_blocks_iff_zero_free, prime_blocks_zero_free_strip, prime_blocks_iff_future_zero_free [COMPILÉ, ÉQUIVALENT-À-RH] : le but de blocs d'exposant 1+θ ⟺ tous zéros Re ≤ θ ; NON local au passage, lit tous les zéros au-dessus. `primePart_grammar_upper` [COMPILÉ] : la grammaire mod 6 ne borne qu'unilatéralement à l'exposant 1 avec perte log (plus faible que Chebyshev) ; aucune minoration. `transitions_upper_acquired/lower_acquired` : exposant 2, sans information.
- RemovalExponent.removal_estimate_iff_zero_free_above / removal_estimate_reads_arrival [COMPILÉ, ÉQUIVALENT-À-RH famille] : le retrait de l'historique à exposant θ ⟺ tous zéros au-dessus de H sous θ ; lit l'arrivée ET son miroir (max(β,1−β) ≤ θ).
- ConstraintCorrelation.passage_magnitude_radial_ledger, prime_orientation_mass_bound, prime_dwell_character_mass_bound [COMPILÉ] : registre du passage = hauteur + T_e log(1+(6·magnitude+classe)/p_r) + part radiale ; contrôle G4 des transitions orientées par p log p ; `expected_reading_excluded_of_magnitude_gap` : comparaison résidu vs log(1+(6m+c)/p) reste une obligation [OUVERT].
- AuthenticPassageProfile.prime_event_solicitations, anchor_constraints_at_passage (plancher de phase relative |T_l−T_1|·log(1+classFloor/p_r) ≤ |Δphase_l − Δphase_1|) [COMPILÉ] : contraintes discrètes de l'écart sur les phases.
- WindowCorrespondence.canonical_MZ_eq_primeAtRank, canonical_occurrence_injective, window_gap_telescope [COMPILÉ] : bijection ordonnée membres canoniques ↔ premiers (discrète, rang n ↔ p_n).
- SuccessionInvariants.passage_raccords [COMPILÉ] : Occ(l)=p_min(e)=p_{n_e+1}, p_min(l)=p_{n_e+2} (un cran de rang à chaque passage). GrammarForcesStop.rank_grammar_unconditional / rank_grammar_forces_no_displacement [COMPILÉ, NO-GO] : la grammaire par rang est inconditionnelle, aveugle à β et T ; elle ne sépare pas ON de OFF.
- ContinuousProgression E112 [EXPÉRIMENTAL, RÉFUTE un quantum constant] : min ΔΘ décroît sans plancher (1,238→0,551 sur 300 zéros ; 0,454→0,224 sur 5000) : aucun quantum de phase structurel ; `quantum_pair_satisfiable_at_same_height` [COMPILÉ NO-GO] : un quantum ne distingue pas un T pour deux événements.
- JointParameterReading.countingDeficit_step [COMPILÉ] : R(p_{n+1}) − R(p_n) = 1 − ∫_{p_n}^{p_{n+1}} dt/log t (incrément exact du déficit π−li₂ entre premiers consécutifs) ; LIAISON avec `smoothedRemainder` ABSENTE [TROU].
- StageCell.integral_expDiv_eq_cellBackground, stageBackground_ge, stageBackground_crossing etc. [COMPILÉ] : fond L_k = li(C_{k+1}) − li(C_k) ≥ e·W ; canal J : transport OUVERT.

## (d) Passage ON/OFF : le OFF sert l'écart par β, pas par T
- ContinuousProgression.consecutive_continuous_signature [COMPILÉ] : la signature continue du passage consécutif (miroir) ne distingue pas OFF de ON : même T, mêmes ΔΘ ; ce qui distingue est T_E<T_L (`PHeightProgression` ⟺ RH). Hypothèse `PIsOffCriticalLine` retirée par le compilateur.
- SuccessionInvariants.passage_trichotomy_ABC, energyRatio_eq, energyRatio_const_iff, energyRatio_unbounded_of_deltaBeta_pos [COMPILÉ] : le rapport d'énergie R_E(q)=q^{Δβ}·‖ρ_e‖/‖ρ_l‖ lit Δβ seul ; constant ⟺ Δβ=0 ; divergent si Δβ>0 ; mode C (même hauteur) = translation rigide de la grille (`passage_grid_translation_of_sameHeight`). OFF = déplacement radial.
- FirstZeroContactComparison.contact_log_ratio, GrammarTransportLaw.meeting_displacement_split [COMPILÉ] : déplacement des contacts = part de HAUTEUR (lineHeightShift, indépendante de β) + part RADIALE (log λ ≥ 0, nul ⟺ ON) : c'est littéralement « l'écart OFF passe par β, la hausse de T par lineHeightShift ». `noRadialShift_iff_onLine`, `one_sided_iff_onLine` (WindingReadingChain) [ÉQUIVALENT-À-ON] : il suffit d'UNE inégalité à UNE rencontre pour ON, mais elle est elle-même équivalente à ON (face de la clé).
- JointParameterReading.joint_cross_reading, normalizedRadius_own_contact_step, own_contact_amplitude_flat_iff [COMPILÉ] : la lecture croisée aux contacts de e donne T_l/T_e demi-tours (hauteurs seules) et le rayon de l multiplié par e^{(β_l−1/2)π/T_e} (lit β_l).
- CanonicalTransition.transition_conserves_iff_shared_prime_shift / _entry_position [ÉQUIVALENT-À-ON] : β_l=1/2 ⟺ le premier partagé se déplace de sa seule part de hauteur.
- AuthenticPassageProfile.first_regime_break_profile, exists_first_regime_break, riemannHypothesis_iff_no_first_regime_break [COMPILÉ] : si RH fausse, premier changement de régime BAS depuis un historique ON qui MONTE ; le côté haut est exclu par le miroir (`high_member_mirror_low_precedes`) ; seul le côté BAS reste OUVERT. `riemannHypothesis_of_anchor_and_history_conservation` [CONDITIONNEL ; loi ÉQUIVALENTE-À-RH].
- TowerTwoSidedRoom.mirror_takes_room_below [COMPILÉ] : pour β<1/2, miroir à même hauteur, β plus grand, contacts plus intérieurs à tout k.
- HarmonicRestoringLaw : `harmonicEnergy_flat_iff`, `complexMode_bounded_iff`, `mirrorMode_add_norm_eq_two_iff` [COMPILÉ] : énergie/amplitude détectent d≠0 (OFF) sans l'interdire ; `shiftedCompleted_*` [COMPILÉ, contre-modèle] : l'équation fonctionnelle seule n'impose pas d=0.
- LinkedProduction.engaged_linked_production / vertical_arrival_written_in_arithmetic [COMPILÉ] : l'arrivée est présente (poids non nul, non retirable) dans toute représentation du reste ; ON ⟺ tous les exposants de Rep à cette hauteur sur la ligne (équivalence : où le régime est écrit, pas ce qui y est écrit).
- StageCell.nextFiber_onLine_of_sqrt, nextFiber_growth_bounds_each [COMPILÉ] : borne √x de la fibre ]H,H'] ⇒ tous ses membres ON ; mais cette borne [`expected_sqrt_iff_remainder_sub_tail_sqrt`] est OUVERTE.

## (e) Croissance stricte de la fréquence attendue
- GrammarTransportLaw.arrival_frequency_rises / WindingReadingChain.winding_pitch_contracts [COMPILÉ] : T_e<T_l (hypothèse) ⇒ pas π/T_l < π/T_e : la croissance stricte de fréquence est CONDITIONNELLE à T_e<T_l donnée, pas dérivée. `passage_deltaT_nonneg` (SuccessionInvariants) : seulement ΔT ≥ 0 inconditionnel. Dans `ContinuousProgression` : aucun théorème T_E<T_L ; « PHeightProgression ⟺ RH, non compilable sans prémisse ».
- AuthenticPassageProfile.bottom_exit_vertical, canonical_vertical_of_history, second_member_not_high [COMPILÉ] : sous historique ON, le passage monte (T_e<T_l) car le côté haut est exclu par le miroir : seule voie compilée vers T strictement croissant, et elle requiert l'historique ON.
- StageCell (§5) `expected_next_fiber*`: « l'attendu de la fibre suivante » (le mot « attendu » ici = somme lissée de la fibre, canal lissé) : l'attendu est enfermé C·x + B_H√x + budget(H')·x ; sa réduction à √x ⟺ R − Q_{H'} en √x : OUVERT. Aucun énoncé ne parle de « fréquence attendue strictement croissante » (`ExpectedFrequencyRises`) dans mes 26 fichiers : AUCUNE occurrence de ce nom (confirmé par grep en lecture seule sur les 26 fichiers).
- ContinuousProgression.height_lower_bound_of_phase_quantum [COMPILÉ conditionnel] : un quantum c donnerait T ≥ c/log(p_{n+1}/p_n) : croissance MOYENNE seulement ; quantum constant RÉFUTÉ (E112) ; un quantum satisfiable à même hauteur (C5).
- JointParameterReading.renewed_height_advance_of_whole_winding [CONDITIONNEL, hWind ÉQUIVALENT-À-RH] : sous « enroulement entier » p:e→l monte ⇒ q:l→s monte.

======================================================================
# CONTRADICTIONS / TROUS
1. Prémisses/énoncés retirés ou corrigés (traces dans ces fichiers) :
   - ReadingArithmetic.lean et Universalization.lean : « destruction de V » (2026-09-26) : retrait de `secondTower_verification_imp_gap_lt_pi`, `pair_collision_is_sameRing_and_not_of_consecutive`, `secondTower_readings_iff_noLowerSide`, `riemannHypothesis_iff_secondTower_readings`, `riemannHypothesis_of_constats`, `mirror_lock_iff_counted_lt`, `riemannHypothesis_of_pairTowers(_counted)`, `riemannHypothesis_of_secondTower_readings`, modules `PairContradiction`/`TwoTowersComparison`.
   - ContinuousProgression.lean : hypothèses `hab` (C6) et `hOff : PIsOffCriticalLine` (C7) RETIRÉES (linter / compilateur) ; réfutation de 237c075c (EV+1 ⟹ franchissement d'anneau) ; quantum constant de phase RÉFUTÉ par E112.
   - GrammarTransportLaw.lean : §6 (NoRadiusDrift) CORRIGÉE par §7 (NoRadialShift) (17e message) : oubli de la fréquence croissante et de l'entrelacement par la hauteur (« comme si une seule horloge battait ») ; la loi à 5 conditions « n'est plus une prémisse ».
   - SuccessionInvariants.lean : correction de P7 (hinv ne contredit qu'en q>q₀ ; PVerticalEnergyPush ↔ RH circulaire ; V4 fusionne A et B ; seule l'exclusion de C est démontrée).
   - StageCell.lean : « Canal J : aucune formule explicite de J dans le dépôt ni Mathlib ». InversePrimeSpectral.lean : « CORRECTION de la prescription : le facteur est −u e^{−u/2}/2 (et non e^{+u/2}) ».
2. Désaccords internes :
   - Universalization.lean (prose) : « Le sens RH → … n'est jamais étudié ni mentionné » vs. plusieurs fichiers de ma liste : `conservation_of_riemannHypothesis`, `whole_winding_all_passages_of_riemannHypothesis`, `towerRoom_of_riemannHypothesis`, `grammarTransportAtEvent_of_riemannHypothesis`, `noRadiusDrift_of_riemannHypothesis`, `noRadialShift_of_riemannHypothesis`, `individualAmplitudeRigidity_all_iff` (sens ⟹) prouvent explicitement RH ⟹ … Contradiction de prose (le sens est étudié) ; sans effet sur la validité Lean. À signaler : ces énoncés « nécessaires sous RH » ne peuvent pas servir d'entrée.
   - Universalization (prose) « RiemannHypothesis n'apparaît que dans ce module et RHV6Closure » vs. nombreux autres fichiers qui l'utilisent comme hypothèse/conclusion (AuthenticPassageProfile.riemannHypothesis_of_anchor_and_conservation, JointParameterReading, GrammarTransportLaw, InversePrimeSpectral, ReadingArithmetic `riemannHypothesis_iff_noLowerSide`...). Contradiction de prose.
   - Plusieurs docstrings disent « Aucun sorry/axiome » : grep du code sur ces 26 fichiers : AUCUN `sorry`/`axiom`/`admit` hors prose ; mais je n'ai pas lancé le compilateur : statut compilé non vérifié (les `#print axioms` sont présents sans sortie).
   - En-tête de StageCell : « tout est DÉMONTRÉ » et en même temps `expected_sqrt_iff_remainder_sub_tail_sqrt` : « Aucun des deux côtés n'est démontré » : pas contradictoire (équivalence démontrée, côtés ouverts) mais à ne pas lire comme borne démontrée.
3. Trous / obligations ouvertes signalés :
   - GrammarForcesStop.lean : le docstring annonce G1 (sous M^Z=M par hauteur, J>0, hauteur progresse, Δβ=0, « la géométrie sait où s'arrêter ») et G3 complet ; le fichier ne contient que G2 (`rank_grammar_forces_no_displacement`) et G3c (`rank_grammar_unconditional`) : G1 absent du fichier (section vide).
   - Chaînon manquant (InversePrimeSpectral §3) : « contraintes arithmétiques ⟹ rigidité d'amplitude » non démontré, n'est l'hypothèse d'aucune fermeture : c'est précisément le pont écarts premiers → (β,T) de la demande. Aucun énoncé de mes 26 fichiers ne va des écarts EXACTS g_n entre premiers vers les points de passage obligés du signal suivant ; les plus proches : `goalError_cell` (erreur = g_k·ϑ₃ − …), `passage_magnitude_radial_ledger` (registre du passage avec magnitude/classe), `coordinate_lt_of_gap_ge_pi` (seuil π ≤ T log(p'/p)), `phase_increment_ge_height_mul_log_one_add_two_div` (plancher mobile). Aucun ne contraint β ni ne donne T_E<T_L.
   - Canal π−li vs reste lissé : `countingDeficit` (JointParameterReading) non lié à `smoothedRemainder` ; aucune formule explicite de J ; aucun énoncé ne borne la somme des modulations (BackgroundModulation) ; transport vers J OUVERT (StageCell).
   - Contrôle de ϑ₃(M)−M à exposant θ<1 (PrimeCellError) et blocs (PrimeTransitionDecomposition) : OUVERTS ; équivalents à une bande sans zéro. La grammaire mod 6 ne donne qu'une majoration unilatérale exposant 1 (`primePart_grammar_upper`), aucune minoration.
   - Domination par budget : `followingBudget_tendsto_zero` est en la hauteur de coupure ; `fixed_cut_budget_not_sqrt` : pour coupure fixée l'exposant reste 1. Donc l'attendu de la fibre suivante n'est jamais ramené à √x sans RH.
   - Condition de ligne (une inégalité à une rencontre `one_sided_iff_onLine`, `noRadialShift_iff_onLine`, `transition_conserves_iff_entry_position`, `contact_eq_line_iff_onLine`, `grammarTransportAtEvent_iff_onLine`) : toutes ÉQUIVALENTES à ON de l'arrivée ; « le premier partagé entre dans la Tour suivante à sa position de ligne » est la face de la clé, non démontrée. NO-GO de contact : `upper_bound_one_only_below_one`, `exists_shifted_grid_nested_in_first`, `grammar_contacts_admit_any_radial`, `interlacing_blind_of_window` : ni l'ordre des contacts, ni l'entrelacement, ni la grammaire ne verrouillent β ; `room_parameter_model_with_mirror_pair` et `shiftedCompleted_*` : les contraintes géométriques/fonctionnelles seules admettent des paires miroir hors ligne.
   - OFF (côté bas) : `second_member_not_high` exclut le côté haut ; le côté BAS reste l'obligation 2 de la chaîne unique (non dans mes fichiers : `DemonstrationChain.lean` non lu).
   - Ancre ON du premier zéro : hypothèse explicite (« certifiée hors Lean, obligation 1 de la chaîne unique »).
   - Croissance stricte T_E<T_L (hV) : jamais dérivée de l'arithmétique dans mes fichiers ; seulement ΔT ≥ 0 (`passage_deltaT_nonneg`) et la montée sous historique ON (`canonical_vertical_of_history`) ; `ExpectedFrequencyRises` n'est pas dans mes 26 fichiers.
   - Constante 28 (`certified_estimate_of_history_estimate`, WindowComparison) non justifiée dans ce fichier (vient de `certifiedPart`).
   - `expected_reading_excluded_of_magnitude_gap` (ConstraintCorrelation) : l'inégalité stricte résidu < log(1+(6m+c)/p) reste une obligation ; E112/E113 numériques n'y suffisent pas (E113 : ratio translation miroir / progression suivante < 10⁻² sur 299 arêtes, décroissant avec le rang, EXPÉRIMENTAL, aucune démonstration).
   - Fichiers de sonde cités et non lus (hors liste) : `experiments/tower_two_sided_room_probe/`, `experiments/e197_window_comparison.py`, `e112_*`, `e113_*`, `PLAN_TDD_PROGRESSION_CONTINUE_20260928.md`.

FICHIERS_LUS: 26/26
