# E133 — Grammaire signée × énergie du raccord : audit de l'identité qui souderait σ_gram et σ_E

Audit de définitions et de théorèmes existants. Aucune simulation. Aucun fichier Lean modifié.

## Question
Existe-t-il, dans le code compilé ou les anciennes bases, une identité qui impose au même premier
M = p_min(e) = Occ(l) un signe grammatical σ_gram(e,l) ∈ {−1,0,+1} et un signe énergétique
σ_E(e,l) = sgn log(A_l(M)/A_e(M)), sans que ce soit PTowerRaccordOrientation sous un autre nom ?

## Ce que l'audit établit
1. **σ_E est déjà un théorème, par type de passage, pour tout M > 0.**
   `towerRaccord_oriented_of_vertical` (β_e = β_l, T_e < T_l : σ_E ≤ 0) et
   `towerRaccord_reverses_of_sameHeight` (même T ≥ 2, β_e < β_l : σ_E > 0). Les hypothèses ne
   contiennent ni classe mod 6, ni transition τ, ni mot grammatical. `energyRatio_eq` :
   le rapport ne dépend de M que par M^{β_l − β_e}.
2. **σ_gram (cobord signé τ15 − τ51) ne vit pas dans RHV6Fresh.** Il est dans `rh_gap_criterion`
   (`phiOf n := grammarPotentialV2 (p n % 6)`, `Transform6`, `phiOf_coboundary_eq_walsh`,
   `weighted_grammar_coboundary_le_log_p`). Sa définition ne mentionne aucun zéro : c'est une fonction de
   l'indice de premier n seul. Dans RHV6Fresh, la grammaire ne compile que `Grammar/Mod6Rigidity.lean`
   (classes 1/5, gapClass6, alternance), sans cobord signé.
3. **RECTIFICATION (audit complet `AUDIT_SEMANTIQUE_CUMULE_TOUS_REPERTOIRES.md`, commit 003f31fc).**
   Le point 3 initial (« aucun théorème n'associe un zéro et le cobord ») était FAUX : je l'avais
   établi par mots-clés au lieu d'interroger l'audit publié. Les jointures existent (rh_gap_criterion,
   statuts de l'audit) et toutes FACTORISENT le signe grammatical hors de la partie zéro :
   * `orientedPrimeComplex_sub` (CONFIRMÉE) : lift15 − lift51 = signedGrammarCoboundary n × rawZeroPrimeSignature ρ P.
   * `canonicalCarrier_accumulationConstant_orientation_blind` (CONFIRMÉE) : τ15 et τ51 reçoivent la même constante.
   * `orientedTau_trailingCoeff_eq`, `residue_orientedTau15_eq_tau51` (SOUS CONDITION Re ρ > 1/2) : même résidu pour les deux orientations au vrai zéro.
   * `grammarZeroModeEnergy_exact_growth` (CONFIRMÉE) : énergie = énergie de résidu grammatical × exp(2(Re ρ − 1/2)U) ; `..._blind_to_height` (V158, V159).
   * V159 : `derived_object_invariant_under_any_zero_hypothesis`, `no_grammatical_property_separates_reflected_pair`,
     `offline_difference_stays_outside_the_grammar` ; `lock_two_grammatical_route_closed_negatively` est ÉQUIVALENTE À RH (V126).
   * `stateCoboundary_loop_forces_critical` (SOUS CONDITION `IsStateCoboundary h z s s`, h s > 0) : un bloc-boucle
     dont le poids d'état absorbe ‖z‖² impose Re ρ = 1/2 (via `norm_twistedTowerCharacter` : ‖χ‖ = p_n^{−(β−1/2)}).
     C'est la seule soudure signe-grammaire / énergie compilée ; sa prémisse (poids d'état préservé) est
     exactement l'orientation demandée, donc pas une identité inconditionnelle.
   Conséquence : le « même mot ⇒ même orientation » n'a pas de théorème inconditionnel ; les théorèmes
   inconditionnels disent le contraire (la grammaire ne voit pas Re ρ ni la hauteur).
4. **Forme d'une soudure, si elle existait.** σ_E = g(mot) ferait de « passage horizontal ou vertical »
   une fonction du mot mod 6 / 2-4 d'un indice n. C'est un énoncé sur la position des zéros hors
   ligne dicté par les premiers : de force RH (E131 : le mot peut être le même dans les deux cas).
   La contradiction voulue exigerait de plus un passage vertical certifié de même mot que le passage
   OFF ; ce certificat n'est pas compilé (zéros de la ligne critique publiés, pas en Lean).
5. **Correction du tableau du détecteur.** Le tableau « Δh = 1 ⇒ A_l/A_e < 1 » n'est compilé que
   pour β_e = β_l. Pour Δh = 1 avec Δβ ≠ 0 (passage diagonal, par exemple d'un zéro de la ligne vers un
   zéro hors ligne de plus grande hauteur), `oriented_iff_transport_le_one` ramène l'orientation à
   M^{Δβ}·‖ρ_e‖/‖ρ_l‖ ≤ 1, sans signe imposé : la case n'est pas fermée. Le détecteur sépare
   « vertical » de « horizontal » ; il ne sépare pas « Δh = 1 » de « Δh = 0 ».

## Verdict
Aucune identité INCONDITIONNELLE soudant σ_gram et σ_E n'existe (audit complet consulté) ; la seule soudure, `stateCoboundary_loop_forces_critical`, est sous prémisse. Le poser
serait une nouvelle prémisse (même force que PTowerRaccordOrientation). Aucune contradiction dérivée.
Limite : statuts repris de l'audit publié (données `audit_semantique/data/*.jsonl`, fragments C4a-c), non recompilés ici.

RH_FOUND=FALSE
