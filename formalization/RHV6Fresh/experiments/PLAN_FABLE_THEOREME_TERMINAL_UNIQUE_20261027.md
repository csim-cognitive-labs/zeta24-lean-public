# PLAN FABLE — THÉORÈME TERMINAL UNIQUE
## RHV6Fresh / zeta24-lean — reprise intégrale, recherche du théorème indépendant manquant, décision
### 27 octobre 2026 — réponse au prompt maître (sections 0–18) et à la directive corrective `FABLE_REPRISE_INTEGRALE_DIRECTIVE_20261027.md`

Dépôt `csim-cognitive-labs/zeta24-lean`, branche `main`, HEAD vérifié `701a94d4` (commits `7a9534c7`, `ad63ca57`, `701a94d4` lus et confrontés : le premier est le build allégé et le plan précédent, le deuxième archive le prompt source (937 lignes, lui aussi tronqué en §11), le troisième est la directive corrective, seule source des sections 11–18 et de la transcription du PDF).

Conventions de classement (exigées par la directive, §2) : **[LEAN]** théorème compilé dans le build par défaut, axiomes standard vérifiés ; **[LEAN-OUT]** compile hors build (TDD, cible optionnelle) ; **[PAPIER]** démonstration mathématique écrite ici ou dans un document, non compilée ; **[NUM]** résultat numérique reproductible (fichier cité) ; **[HEUR]** heuristique ; **[CM]** contre-modèle ; **[OUVERT]** ; **[RÉFUTÉ]**.

Aucune modification de la chaîne terminale n'a été faite. Aucun `sorry`, `admit`, axiome ni prémisse nouvelle n'a été introduit. Le présent document est un plan soumis à validation (§14, §18 du prompt).

---

## 0. Verdict en dix lignes

1. Le but ouvert est inchangé : `DemonstrationChain.lean:797:39`, `authentic_engaged_cascade_forbids_insertion`, `⊢ False`, 27 faits en contexte, 0 consommé (§A).
2. Toutes les identités compilées du contexte (formule explicite lissée, contribution imposée, synchronisation locale, gel, profil OFF, bande sans zéro) sont **vraies aussi dans le monde témoin** `ζ(s−δ)ζ(s+δ)`, qui possède un produit eulérien, une équation fonctionnelle, des coefficients positifs et des zéros OFF. Elles ne peuvent donc pas, seules, produire `False` (§C.1, §K).
3. La seule flèche compilée qui transporte la position radiale `β_n` de la première rupture vers un objet des premiers est `mirror_pair_exponent_le` : une borne `‖smoothedRemainder x‖ ≤ C x^θ` avec `θ < 1 − β_n` ferme le but (§J, lemme `first_break_excluded_of_remainder_bound`, compilable aujourd'hui).
4. **Théorème no-go par exposant** [PAPIER, standard] : toute borne de croissance, **même unilatérale (signée)**, d'exposant `1+θ` sur `E(x)` ou sur n'importe quelle combinaison finie de dilatations `Σ c_j E(x/a_j)` équivaut à « aucun zéro de partie réelle `> θ` » (Landau + Mellin + Ingham). Luna 1, Luna 2 (`E − ½E(X/2)` comme `D₄`), Luna 4 et toute « borne signée » sont dans cette classe : aucune ne peut être indépendante de la région sans zéro qu'elle produit (§D).
5. La cellule du pivot, les contacts et la marge sont **insensibles à `β`** à `1/(πT)` près (théorème compilé `pivotCoordinate_sameHeight_shift_le_one`, mesure 1/5000) et la marge `Δ ≥ 0` est fausse pour 4 534 rangs sur 5 000 : la route géométrique locale est close (§E).
6. La grammaire mod 6 est **aveugle au rang près** (`rank_grammar_unconditional`, `reading_transition_radial_blind`, `rfl`) ; ses canaux ζ / L(χ₃) ne contiennent `β` que par le canal commun, dont la borne est l'obligation du point 3 (§F.C1).
7. Les neuf TDD de transport sont conditionnels (A1–A6), des contre-modèles (A7, A8) ou une reformulation (A9) ; `F(q,0) = 0` pour le producteur authentique **est** l'énoncé ON de l'arrivée (`mirrored_successor_iff_on`, hors build) (§F.C3).
8. Aucune des 300 expériences E44–E376 relues sur fichiers ne fournit une contrainte utilisable à une première rupture inconnue ; les auteurs de chaque rapport le disent eux-mêmes (§C.3).
9. **Raccord global–local** (§H) : la première rupture **force** `remainderExponent ≥ 1 − β_n > 1/2` (compilé, `mirror_pair_exponent_le_remainderExponent`). La réciproque, la seule qui ferme, est une région sans zéro ; quantifiée sur toutes les ruptures possibles elle est RH. Numériquement, le terme miroir d'une rupture `β_n = 0,45` à `T ≈ 50` ne domine le reste authentique qu'au-delà de `x ≈ 10^{43}` (§G.4, [NUM]).
10. **Décision (§L)** : aucun candidat ne passe le test de non-circularité ; l'obligation est identifiée exactement et à l'unique endroit ; je recommande **de ne pas modifier la chaîne terminale, de ne pas lancer de campagne TimesFM**, et de ne retenir qu'un lemme de verrouillage (optionnel, sans effet sur `False`).

---

## A. État réel

### A.1 HEAD, build, erreur
- HEAD `701a94d4` (après `git pull --ff-only`, arbre propre).
- `lake build RHV6Fresh` (journal `experiments/PLAN_FABLE_20261027_build.log`, EXIT=1) : une seule erreur, `RHV6Fresh/Terminal/DemonstrationChain.lean:797:39: unsolved goals … ⊢ False`. Aucun `sorry` dans les sources. `riemannHypothesis_terminal` (`DemonstrationChain.lean:1035`) dépend de `sorryAx` **uniquement** parce qu'il consomme ce but ouvert (journal, ligne 34378).
- Cible optionnelle `lake build RHV6FreshCertificates` (`ZetaBox22/28`, `FirstThreeZerosCertified.lean`) : EXIT=0, axiomes standard (`experiments/PLAN_FABLE_20261027_certificates_build.log`). Conservée hors build principal, conformément à §14.
- `scripts/status.sh --build` incrémental : 21,5 s. `scripts/goal_dependencies.py` : « 27 faits en contexte, 0 fait consommé ».

### A.2 Contexte complet du but (reproduit depuis le journal, pas depuis la liste du prompt)
`p : TZeroPassage`, `hHMR : HorizontalMirrorRealization p`, `hNot : ¬RiemannHypothesis`, `n : ℕ`, `hLow : β(cM n) < 1/2`, `hHist : ∀ k < n, β(cM k) = 1/2`, `_hn1 : 1 ≤ n`, `_hE0`, `_hOn0 : β(cP(n−1).earlier) = 1/2`, `hLater : cP(n−1).later = cM n`, `hV0 : VerticalPassage (cP (n−1))`, `_hHistW : ∀ w, w ≺ cM n → β w = 1/2`, `right✝ : (∀ T < T_n, lowCount T = 0 ∧ N(T) = onCount T) ∧ 1 ≤ lowCount T_n ∧ cM n ≺ mirror(cM n)`, `hJ`, `hβ`, `hEq`, `hLq`, `hFreeze : HorizontalPassage (cP n) ∧ ∀ k, δ_{k+1} = δ_k`, `hStepReading : δ₁ − δ₀ = π/T_{n+1} − π/T_n`, `hMirror : ∀ k, C⁻_k(mirror) ≠ C⁻_k(cM n)`, `hImposedBreak`, `hImposedNext : ∀ x > 1, terme(ρ) = smoothedRemainder x − othersSum`, `hGapSync : ∀ I, localArithmeticTarget I = ∑' ρ, smoothedLocalContribution ρ I`, `hT3 : 3 < T_n`, `hBand : ∃ A ∈ (0,1/2], A/log⁹T_n < β_n < 1/2 < 1−β_n < 1 − A/log⁹T_n`, `hProfile : 15 < T_n ∧ (miroir distinct, même hauteur, β > 1/2, précédé) ∧ (fibre finie, contient les deux) ∧ (∃ q sortant horizontal gelé) ∧ 2 ≤ zeroCountDeficit T_n ∧ (toute sortie verticale depuis T_n part de β > 1/2)`, `hFrozen : δ₁ = δ₀`, `hGeometricImplication : Occ·e^{π/T_n} ≤ p_min → (pivotPair (cM n) Occ).lastRayContact < p_min`. But : `False`.

Objets (vérifiés dans la source, pas dans les commentaires) : `occurrence z = fnPrimeAtRank (nZeroSourceIndex z) = p_n` (`MemberSensitiveMZCorrespondence.lean:82,91`) ; `expectedMinimumPrime z = p_{n+1}` (`Grammar/ExpectedMinimum.lean:14`) ; `nZeroSourceIndex z = card {w | 0 < T_w ∧ w ≺ z}` (ordre hauteur puis `β`, `MemberZeroSourceOccurrence.lean:116`) ; phase `rTowerPhase = arctan(T/β)`, contacts `exp((φ+kπ)/T)` (`HarmonicTower.lean:73–100`, `Tower/Incidences.lean:17–22`) ; `pivotCoordinate z q = ⌈(T log q − φ)/π⌉ − 1` (`Direct/PivotCell.lean:54`) ; `lastRayContact` = champ de `AnalyticContactPair` = `C_{k+1}` (`Tower/ProperTower.lean:51–55, 244–251`) ; `interlacingOffset e l k = log C⁻_k(l) − log C⁻_k(e)` (`InterlacingLink.lean:36`) ; `zeroCountDeficit T = N(T) − onCount T = 2·lowCount T` (`CountingDeficit.lean:129,132`) ; `HorizontalMirrorRealization p = (T_e = T_l ∧ β_e < β_l ∧ (OFF e ∨ OFF l))` (`HorizontalExclusion.lean:59`) ; `smoothedRemainder x = Σ_{n<x} Λ(n)(1 − n/x) − (x/2 − log 2π + (ζ'/ζ)(−1)/x + Σ triviaux)` (`ArithmeticReading.lean:452`, rhv3 `ZetaPerronLineIdentity.lean:39`, `ZetaSmoothedZeroFormulaP5.lean:30`) ; formule explicite lissée **compilée** : `smoothedRemainder x = ∑' ρ, −m(ρ) x^ρ/(ρ(ρ+1))` pour `x > 1` (`smoothed_riemann_explicit_formula`, rhv3 `ZetaSmoothedExplicitFormulaP4_6.lean:217` ; `smoothedRemainder_eq_tsum_residueTerm`, `RemainderRepresentation.lean:77`).

### A.3 Axiomes (exécution `lake env lean`, 2026-10-27)
`exists_first_regime_break`, `first_regime_break_profile`, `low_arrival_freezes_cascade`, `off_disturbance_profile`, `low_member_band_of_height`, `mirror_pair_exponent_le`, `riemannHypothesis_iff_remainder_sqrt_growth`, `smoothedRemainder_linear_growth`, `imposed_contribution_eq`, `localSynchronization`, `mirror_contacts_never_coincide`, `ConstraintCorrelation.pivot_upper_below_expected_of_exp_margin`, `smoothed_riemann_explicit_formula`, `ZetaZeroFree` (rhv3), `low_member_above_15` : tous `[propext, Classical.choice, Quot.sound]`. `anchor_canonical_one` est défini dans `DemonstrationChain.lean:261` (module non compilé jusqu'à l'olean) : ses dépendances (`ZetaBox` de base, `upperCount_of_zeta_boxes`) sont dans des modules à axiomes standard.

### A.4 Graphe de dépendances du but
Flèches compilées menant au contexte : `hHMR → hNot` (`thm_zeroRadialPosition_half_of_riemannHypothesis`) → `exists_first_regime_break` → `first_regime_break_profile anchor_canonical_one` → `low_arrival_freezes_cascade`, `interlacing_frequency_reading`, `mirror_contacts_never_coincide`, `imposed_contribution_eq`, `localSynchronization`, `low_member_above_15` → `low_member_band_of_height`, `off_disturbance_profile`, `pivot_upper_below_expected_of_exp_margin`. Aucune flèche ne part du contexte vers `False`. Les deux propositions attendues par le prompt (§2.2), `M ≤ P_counted` et `P_counted < M`, ne sont présentes **ni l'une ni l'autre** ; `hGeometricImplication` n'est que l'implication « marge ⟹ lecture », sa prémisse `Occ·e^{π/T} ≤ p_min` est fausse pour la majorité des rangs (§E.3) et `β`-aveugle.

### A.5 Audit des noms exigés (§15 de la directive)
Présents [LEAN] : `expectedMinimumPrime`, `lastPrimeAtStateUpper` (`ExpectedObserved.lean:25`), `NoRadialShift` (`GrammarTransportLaw.lean:380`), `low_arrival_impossible_of_noRadialShift` (`:417`), `next_zero_reads_previous` (`ZeroCascadeReading.lean:63`) ; modules `MirrorEventCollision`, `CascadeContinuation`, `HorizontalExclusion`. Hors build [LEAN-OUT] : `mirrored_successor_iff_on` (`experiments/TDD_RootCauseMirrorTransport.lean:19`), TDD A1–A9 (`experiments/authentic_transport_causality/TDD_TransportReductionAudit.lean`). **Absents de RHV6Fresh** : `thm_passage_index_succ`, `thm_passage_occurrence_succ`, `thm_passage_occurrence_lt` (RHV5Fresh uniquement, `Off/PassageArithmetic.lean:101–120` ; analogues RHV6 : `expectedMinimumPrime_eq_laterOccurrence`, `expectedMinimumPrime_succ_of_passage`), `authenticContactPlus`, `lastPrimeAtAuthenticPlus`, `primeCountAtAuthenticPlus` (archives RHV4/RHV5). `horizontalExclusion_iff_riemannHypothesis` n'existe que dans des commentaires (`DemonstrationChain.lean:791`, `HorizontalExclusion.lean:328`). Les modules `StrictRaccordHierarchy`, `InversionClosure`, `ReflectedTransition` n'existent plus.

---

## B. Synthèse des acquis (par niveau de preuve)

| Niveau | Résultat | Référence |
|---|---|---|
| [LEAN] | Formule explicite lissée exacte ; reste des premiers = somme sur tous les zéros | rhv3 `ZetaSmoothedExplicitFormulaP4_6.lean:217` ; `RemainderRepresentation.lean:77` |
| [LEAN] | Lecture par la croissance : `‖R x‖ ≤ C x^θ` ⟹ chaque zéro a `Re ≤ θ` ; `max(β,1−β) ≤ θ` ; `RH ⟺ θ* = 1/2` ; `θ* ∈ [1/2, 1]` | `ArithmeticReading.lean:225,462` ; `RemainderExponent.lean:165,185,201,208` |
| [LEAN] | Borne d'exposant 1 depuis `Λ ≥ 0` et Chebyshev | `RemainderExponent.lean:100` |
| [LEAN] | Bande sans zéro inconditionnelle `A/log⁹T < β < 1 − A/log⁹T` (port PNT+) | `ZeroFreeRegionBand.lean:62` ; rhv3 `ZetaBounds.lean:2324` |
| [LEAN] | Ancre : `N(15) = 1`, premier zéro ON (`anchor_canonical_one`) ; certificats `N(22)=2`, `N(28)=3` hors build | `DemonstrationChain.lean:261` ; `FirstThreeZerosCertified.lean` |
| [LEAN] | Première rupture : existence, profil, gel du pas sortant, miroir distinct, fibre finie, déficit ≥ 2 | `AuthenticPassageProfile.lean:427,464` ; `CascadeContinuation.lean:62` ; `OnRegimeStabilityPackage.lean:101` |
| [LEAN] | Unicité spectrale : `fibre_balance`, `no_intruder` ; poids non nul ⟺ zéro | `SpectralUniqueness.lean:403,483` |
| [LEAN] | Grammaire mod 6 : alternance stricte, verrou de canal, N11/N15/N51/N55, Abel pondéré (W1–W5), G4 unimodal | `Grammar/Mod6Rigidity.lean:99` ; `GrammarDwellDecomposition.lean:54–301` ; `GrammarWeightedG4.lean:148,251` |
| [LEAN] | Canal commun / différentiel : scission finie par `n mod 3` ; dérive `windowDrift = (β − 1/2)·Σ log-ratios` | `GapDemandStability.lean:322,333,347` |
| [LEAN] | Cellule du pivot : `P ≤ C⁺ ↔ log(P/S) ≤ résiduel` ; marge ⟹ lecture ; décalage de coordonnée entre deux membres de même hauteur `≤ 1` | `ConstraintCorrelation.lean:175,227,237` ; `pivotCoordinate_sameHeight_shift_le_one` |
| [LEAN] | Formule explicite de Weil (version littérature) | `Zeta23Port/ExplicitFormula.lean:81`, `WeilEF/Main.lean:51` |
| [LEAN] | Backlund `arg ζ = O(log T)` ; Riemann–von Mangoldt | `Zeta23Port/RvM/Backlund.lean`, `Hypotheses.lean:67` |
| [LEAN-OUT] | `mirrored_successor_iff_on` ; A1–A9 ; `active_support_iff_zero` | `experiments/TDD_*.lean` |
| [PAPIER] | Mellin de `E`, Landau unilatéral, no-go par dilatation, transfert d'Abel–Mertens (exposant conservé) | §D du présent document |
| [NUM] | Formule explicite vérifiée à `4·10⁻⁶ √x` près sur `[10, 10⁷]` avec 5 000 zéros ; `|R(x)| ≤ 0,0204 √x` | `experiments/PLAN_FABLE_20261027_off_window_results.txt` |
| [NUM] | `Δ ≥ 0` : 466/5000 ; lecture `P ≤ C⁺` : 2770/5000 ; verdict change 1/5000 entre `β = 1/2` et `0,1` | `experiments/PLAN_FABLE_20261027_delta_margin_results.txt` |

---

## C. Synthèse des échecs

### C.1 Le monde témoin, obstruction maîtresse [CM]
`W_δ(s) = ζ(s−δ)ζ(s+δ)`, `0 < δ < 1/2` : produit eulérien à coefficients `Λ_W(n) = Λ(n)(n^δ + n^{−δ}) ≥ 0`, équation fonctionnelle `s ↦ 1−s` (produit de deux `ξ` translatés), formule explicite lissée de même forme, bande sans zéro translatée, comptage de Riemann–von Mangoldt, zéros en `1/2 ± δ + iγ` (tous OFF, en quartets exacts). Toute propriété **vraie dans `W_δ`** ne peut impliquer `False` au contexte du but. Passent dans `W_δ` : les 27 faits du contexte, la positivité, l'unicité spectrale, les identités de Dirichlet des canaux, G1–G4, la bande, Z1, la synchronisation locale, le gel, le déficit. **Critère obligatoire pour tout candidat `𝒞`** : `𝒞` doit être faux dans `W_δ`, donc utiliser ce que `W_δ` n'a pas : l'**intégralité** des coefficients de la série de Dirichlet (`a(n) ∈ ℕ`, `Λ(p^k) = log p` exactement), et non seulement la positivité et l'équation fonctionnelle (généralisation : systèmes de Beurling, CM8 du prompt).

### C.2 Routes invalidées (avec portée exacte)
| Route | Statut | Portée | Référence |
|---|---|---|---|
| Marge géométrique `Δ(z) = log(p_{n+1}/p_n) − π/T ≥ 0` universelle | [RÉFUTÉ] | fausse 4 534/5 000, proportion décroissante (57 % → 17 % → 6 % par tranche) ; `β`-aveugle | `PLAN_FABLE_20261027_delta_margin_results.txt` |
| Lecture `P ≤ C⁺` comme contrainte radiale | [RÉFUTÉ] | verdict change pour 1 rang/5 000 entre `β=1/2` et `0,1` ; borne compilée `≤ 1` anneau | idem ; `pivotCoordinate_sameHeight_shift_le_one` |
| Quantum de progression `T log(p_{n+1}/p_n) ≥ c` | [RÉFUTÉ] | min 0,224 sur 5 000 zéros ON | E112 |
| Événement ⟹ progression ≥ 1 anneau | [RÉFUTÉ] | 88/300 zéros ON avec Prog = 0 | E111 |
| Égalités de norme aux raccords (E116) | [RÉFUTÉ] | fausses sur tout passage montant, ON inclus (`raccord_norm_equalities_false_of_vertical`) | E212–E217 |
| Verrou `C⁺(z*) < p_min(z)` | [RÉFUTÉ] | nié par la règle dès que `q(z*) ≥ Occ(z*)` | E81–E82 |
| Loi harmonique de rappel ; 6 clôtures | [RÉFUTÉ ×3, circulaire ×3] | | E224–E230 |
| Fenêtres finies, deux écarts, battements, premier OFF (E231–E238) | [RÉFUTÉ / circulaire] | CM1–CM9 | `e231_e238_countermodels.md` |
| Compensation par la seule fréquence | [RÉFUTÉ] | `FREQUENCY_ONLY_COMPENSATION_TRANSPORTS = FALSE` ; `β = 1/4` passe tous les contrats | E244, E301 |
| Demi-échelle `D₄`, `E − ½E(X/2)`, `E − E(X/2)` comme gain d'exposant | [RÉFUTÉ, PAPIER] | théorème no-go §D.2 : aucun gain pour aucune combinaison finie de dilatations | §D.2 |
| Luna 4, itération `1 → 3/4` | [RÉFUTÉ comme itération ; prémisse = région sans zéro] | §D.4 | |
| Borne signée (Luna 2, p. 8 du PDF) comme affaiblissement | [RÉFUTÉ, PAPIER] | Landau : unilatérale ⟺ bilatérale ⟺ région sans zéro | §D.3 |
| Gram / `S(t)` / décalage `+2` | [non contradictoire] | aucune borne de comptage n'exclut un saut de 2 (multiplicité, paires proches) | §D.5 |
| Weil, inertie localisée `(1,−1)` | [circulaire] | la partie arithmétique de la forme localisée est la borne de fenêtre de §G.4 | §D.6 |
| `b = 0`, `F(q,0) = 0` (TDD) | [= but] | `mirrored_successor_iff_on` | §F.C3 |
| Conservation ON au premier passage | [= but] | `NoRadialShift ⟺ ON` (`noRadialShift_iff_onLine`) | `GrammarTransportLaw.lean:417` |
| Rigidité spectrale ⟹ ON | [RÉFUTÉ] | l'unicité ne sélectionne pas la partie réelle ; vraie dans `W_δ` | E264–E300, `SpectralUniqueness.lean` |

### C.3 Expériences E44–E376 (relues sur fichiers, inventaire complet dans la réponse d'agent archivée ci-dessous §C.4)
Verdict commun : identités valables pour tout `β` (E219, E328–E333), identifications de `(β,T)` qui mesurent sans contraindre (E44, E242, E310 : `d ≥ 0,0004` exclu **pour le premier zéro seulement**, `x ≤ 10⁸`), mesures finies (E207 : 48 contacts du zéro 1 à `10⁻³` ne contraignent `β` qu'à `[0,275, 0,725]`), témoins synthétiques révoqués (`E44_TRUE_OFF_REVOCATION_20260827.json`, E312, E345/E346 retirées), caractérisations ⟺ RH (E208–E217, E244, E313, E321, E348). E348 (`CIBLE_VERIFIEE.md`) a déjà conclu sur la cible `low_arrival_freezes_cascade` : « candidats survivants : aucun ; (a) et (c) sont le but, (b) est un demi-plan sans zéro ». E372-P1 : `δ₀ ∈ ]−π/(2T), 0[` compatible avec le gel. E376 : « aucune borne arithmétique indépendante `θ* ≤ 1/2` ». E335 : « aucune propriété arithmétique indépendante n'est trouvée ». Demi-échelle : aucune expérience numérotée. Lacunes : E96–E100, E107, E108, E110 sans artefact ; E116 sondes supprimées.

### C.4 Trois documents confrontés (§1 du prompt)
Le prompt source et la directive s'accordent avec mon plan précédent sur les résultats négatifs (marge, sensibilité) et exigent de ne pas en tirer une impossibilité générale sans théorème. Le présent plan répond par des théorèmes de classe (§D.2, §D.3, §E.2, §F.C1) et non par généralisation des échecs ; là où aucun théorème de classe n'existe (contraintes utilisant l'intégralité), il le dit (§H.4).

---

## D. Synthèse des recherches analytiques

### D.1 Objet canonique et Mellin [PAPIER, standard, vérifié]
`A(x) = Σ_{n<x} Λ(n)(x−n) = ∫_1^x ψ(t) dt`, `E(x) = A(x) − x²/2`. Pour `Re s > 1` : `∫_1^∞ ψ(t) t^{−s−1} dt = (−ζ'/ζ)(s)/s` ; intégration par parties (`A(1) = 0`, bord nul à l'infini) : `∫_1^∞ A(x) x^{−s−2} dx = (−ζ'/ζ)(s)/(s(s+1))` ; `∫_1^∞ (x²/2) x^{−s−2} dx = 1/(2(s−1))`. Donc `∫_1^∞ E(x) x^{−s−2} dx = (−ζ'/ζ)(s)/(s(s+1)) − 1/(2(s−1))`, `Re s > 1`, pôle en `s = 1` éliminé. Lien exact avec Lean : `smoothedRemainder x = E(x)/x + log 2π − (ζ'/ζ)(−1)/x − Σ_k x^{−2k}/(2k(2k−1))`, donc `E(x) = x·R(x) − x log 2π + O(1)` et `‖R x‖ ≤ C x^θ` (`θ ≥ 0`) ⟺ `E(x) = O(x^{1+θ})`. Convention TimesFM `E_TF = E + 1/2` (vérifiée dans `generate.py`). Formule explicite : `E(x) = −Σ_ρ m(ρ) x^{ρ+1}/(ρ(ρ+1)) + O(x)` ; sous RH `E = O(x^{3/2})` **sans `ε`** (série absolument convergente, compilé `remainder_sqrt_growth_of_riemannHypothesis`). `E = O_ε(x^{3/2+ε})` a la force de RH ; `E = O(x^{2−δ})` donne seulement `Re ρ ≤ 1−δ`. Conforme à la directive.

### D.2 Théorème no-go par dilatation (Luna 2, `D₄`, `E − ½E(X/2)`, `E − E(X/2)`) [PAPIER]
Soit `L = Σ_{j=1}^J c_j δ_{a_j}` (`c_j ∈ ℝ`, `a_j > 0`) et `(LE)(x) = Σ_j c_j E(x/a_j)`. Alors `(LE)(x) = −Σ_ρ m_L(ρ) x^{ρ+1}/(ρ(ρ+1)) + O(x)`, `m_L(ρ) = Σ_j c_j a_j^{−ρ−1}`, et pour tout `θ ≥ 0` : `(LE)(x) = O(x^{1+θ})` (ou seulement `≥ −C x^{1+θ}`, §D.3) ⟹ tout zéro avec `m_L(ρ) ≠ 0` vérifie `Re ρ ≤ θ`. Le multiplicateur est **indépendant de `x`** : une dilatation fixe ne peut produire un facteur `x^{−η}`. Cas : `D₄ = E − 4E(x/2)` : `m = 1 − 2^{1−ρ}`, module dans `[2^{1−β} − 1, 2^{1−β} + 1] ⊂ ]0, 3[`, jamais nul (`β < 1`), fond `x²/2 − 4x²/8 = 0` ✓. `E − ½E(x/2)` : `m = 1 − 2^{−ρ−2}`, module dans `[1 − 2^{−β−2}, 1 + 2^{−β−2}]`, jamais nul ; fond `x²/2 − x²/16 = 7x²/16`. `E − E(x/2)` : `m = 1 − 2^{−ρ−1}`, jamais nul ; fond `3x²/8`. **Le « fond quadratique 3/8 X² » de la page 7 du PDF correspond à `E − E(X/2)` et non à `E − ½E(X/2)`** (incohérence interne du schéma à signaler à l'auteur). Pour un `c > 0` quelconque, `1 − c·2^{−ρ−1} = 0` exige `β = log₂c − 1 ∈ ]0,1[` et `T ∈ (2π/log 2)ℤ` : annulation possible seulement sur des zéros isolés inconnus, jamais sur un quartet entier (`β` et `1−β` ne peuvent satisfaire la même égalité). Conclusion : aucune combinaison finie de dilatations ne réduit l'exposant ; l'« équivalence » affichée page 6 du PDF (borne sous-linéaire ⟺ couplage télescopique) n'est pas démontrée et, si elle l'était, les deux membres seraient de la même classe. Sous un quartet OFF `{β±iT, 1−β±iT}`, `(LE)` porte le terme `x^{2−β}` avec le multiplicateur `m_L(1−β+iT) ≠ 0` : la contribution OFF **n'est pas supprimée**, elle est multipliée par une constante.

### D.3 Théorème de Landau unilatéral (la « borne signée » n'est pas plus faible) [PAPIER, standard]
Si `E(x) ≥ −C x^{1+θ}` pour `x ≥ 1` (`θ ≥ 0`), alors `ζ(s) ≠ 0` pour `Re s > θ`. Preuve : `F(s) = ∫_1^∞ (E(x) + C x^{1+θ}) x^{−s−2} dx` a un intégrande `≥ 0`, converge pour `Re s > 1`, vaut `(−ζ'/ζ)(s)/(s(s+1)) − 1/(2(s−1)) + C/(s−θ)` ; cette fonction est méromorphe sur ℂ, ses singularités réelles sont `s = θ`, `s = 0`, `s = −1` et les zéros triviaux (`s = 1` est éliminable, `ζ` n'a pas de zéro réel dans `]0,1[`). Par le théorème de Landau (transformée de Mellin d'une fonction positive : l'abscisse de convergence est une singularité), l'abscisse `σ_c ≤ θ`, donc `F` est holomorphe sur `Re s > θ` : aucun pôle `ρ` avec `Re ρ > θ`. Réciproque (Ingham, et version lissée compilée `remainder_sqrt_growth_of_riemannHypothesis` pour `θ = 1/2`) : `Re ρ ≤ θ` pour tout `ρ` ⟹ `E = O(x^{1+θ})`. **Donc : borne signée, borne bilatérale et région sans zéro `Re s ≤ θ` sont trois formulations équivalentes.** La « borne signée du défaut de masses à l'échelle `N^{1/2+ε}` » (PDF p. 8) est RH.

### D.4 Luna 4 et Luna 1 : transfert d'Abel–Mertens à exposant conservé [PAPIER, standard]
`r(x) = Σ_{n≤x} Λ(n)/n − log x + γ`. Sommation d'Abel : `ψ(x) − x = x r(x) − ∫_1^x r(t) dt + O(1)`, et réciproquement `r(x) = (ψ(x)−x)/x + ∫_1^x (ψ(t)−t) t^{−2} dt + c`. Donc `r(x) = O(x^{−δ})` ⟺ `ψ(x) − x = O(x^{1−δ})` (deux sens, même `δ`). La prémisse de Luna 4 (p. 9, `R_n − L = O(p_n^{−δ})`) est **exactement** la région sans zéro `Re s > 1−δ` (par D.3 et Ingham) : c'est la **première implication non démontrée**, et c'est la conclusion. L'identité de transfert vers `W_m` conserve l'exposant (`1−δ ↦ 1−δ`) : l'itération `θ_0 = 1 → θ_1 = 3/4` ne possède aucun mécanisme de gain ; dans `W_δ` la chaîne vaut avec `δ_W = 1/2 − δ` et ne s'améliore jamais. Luna 1 (Abel pondéré, compensation logarithmique bornée) : donne `O(x)` et rien de plus (p. 3 du PDF, confirmé par `smoothedRemainder_linear_growth` [LEAN], exposant 1), toute décroissance supplémentaire retombe dans D.3.

### D.5 Gram, Hardy `Z`, `S(t)` [PAPIER + NUM]
`N(T) = (T/2π) log(T/2πe) + 7/8 + S(T) + O(1/T)` ; `S(T) = O(log T)` (Backlund, [LEAN] `Zeta23Port/RvM/Backlund.lean`) ; `S = Ω_±((log T)^{1/3})` (Selberg, non compilé). Un quartet OFF à la hauteur `T_n` met deux zéros `ρ_n`, `1−ρ̄_n` dans le demi-plan supérieur à la même hauteur : saut `+2` de `N` et de `S` en `T_n`, c'est le `zeroCountDeficit T_n ≥ 2` de `hProfile`. Aucune borne connue n'exclut un saut `≥ 2` (la simplicité des zéros est ouverte ; des paires ON arbitrairement proches existent). E208 : loi de Gram vraie 292/299, `max |S| = 1,143` sur `T ≤ 300` : finie, non asymptotique (CM6). Non séparant : `W_δ` a le même comptage.

### D.6 Forme de Weil [PAPIER]
Critère de Weil : RH ⟺ `Σ_ρ ĥ(ρ) ≥ 0` pour `h = g ∗ g̃`. Le bloc `{ρ, 1−ρ̄}` d'un quartet OFF est de signature `(1,−1)` : exact. Pour l'exploiter il faut une `h` localisée en fréquence `T_n` telle que le bloc domine la somme (positive) des autres zéros et la partie archimédienne ; la partie arithmétique `Σ_n Λ(n)(h(n)+h(1/n))/√n` est alors une somme pondérée sur les premiers concentrée à `u = log x ≈` fenêtre de §G.4, dont le signe est précisément la borne de fenêtre cherchée. Non circulaire comme **reformulation** (elle identifie le verrou), circulaire comme **démonstration** : l'inégalité arithmétique à prouver pour la famille localisée équivaut à l'absence de zéro OFF près de `T_n`. [LEAN] disponible : `EF_lit_zeta` (`Zeta23Port/WeilEF/Main.lean:51`), inutilisé par la chaîne.

---

## E. Synthèse des recherches géométriques

### E.1 Objets (source) — voir §A.2. Données fondamentales `β`, `T` ; indices d'étage `k` dérivés (`pivotCoordinate`), jamais paramètres libres (conforme §3.3 du prompt).

### E.2 Théorème d'insensibilité radiale de la cellule [LEAN + PAPIER]
`towerPosition z q = (T log q − φ)/π`, `φ = arctan(T/β)`. Sur `β ∈ ]0,1[`, `φ` varie d'au plus `π/2 − arctan T = arctan(1/T) < 1/T`, donc `towerPosition` d'au plus `1/(πT)` : `|pivotCoordinate z q − pivotCoordinate z' q| ≤ 1` pour `T_z = T_{z'}` ([LEAN] `pivotCoordinate_sameHeight_shift_le_one`, E109 : 300/300 à `β = 0,4`, 299/300 à `β = 0,8`). La lecture `P ≤ C⁺` et le résiduel `d` ne lisent `β` qu'à travers cette translation : [NUM] 1 verdict/5 000. **Aucune inégalité de contact (`M ≤ P_counted`, `P_counted < M`) ne peut être dérivée des hypothèses de rupture sans une entrée extérieure `β`-sensible** ; la seule entrée `β`-sensible compilée est le reste des premiers (§H).

### E.3 Marge et lecture [NUM] (`PLAN_FABLE_20261027_delta_margin_check.py`)
`Δ = log(p_{n+1}/p_n) − π/T_n ≥ 0` : 466/5000, par tranches 57/100, 154/900, 255/4000 ; lecture `P ≤ C⁺` : 2770/5000, croissante (21/100, 401/900, 2348/4000). Le certificat `Occ·e^{π/T} ≤ p_min` de `hGeometricImplication` est donc faux pour la plupart des rangs : la flèche « marge ⟹ lecture » reste correcte mais sans prémisse.

### E.4 Miroirs, entrelacement, gel [LEAN]
`expectedMinimum_le_mirror_occurrence` (`MirrorCount.lean:147`) ; `mirror_contacts_never_coincide` ; gel `δ_{k+1} = δ_k` et `hStepReading : δ₁ − δ₀ = π/T_{n+1} − π/T_n = 0` (puisque `T_{n+1} = T_n` sur le pas gelé) : cohérent, pas contradictoire (CM2). `second_zero_mirror_or_le_half`, `HorizontalMirrorRealization`. Les contre-modèles CM1 (même hauteur ≠ consécutifs), CM3 (fibre symétrique sans point fixe, A8), CM7 (inégalité vraie sur un état, fausse sur l'autre) sont respectés par tous les énoncés compilés : aucun ne les viole.

### E.5 Gemini `k* = ⌊(T log S − φ)/π⌋`, `C⁻ ≤ S < C⁺` (§12 de la directive)
Identification avec la cellule authentique : `pivotCoordinate z S = ⌈(T log S − φ)/π⌉ − 1 = k*` sauf si `(T log S − φ)/π ∈ ℤ` (cas `S = C_k` exactement, mesure nulle, exclu par `mirror_contacts_never_coincide` pour le miroir). Donc `C⁻ = C_{k*} < S ≤ C_{k*+1} = C⁺ ≤ S·e^{π/T}` : identification démontrable en deux lignes depuis `Direct/PivotCell.lean:54` et `pivot_log_contact_ratio`. Mais, comme en E.2, `k*` lit `β` à `1/(πT)` près : séparer les deux cas d'indice miroir ne produit aucune contrainte sur `β`, et « un vrai premier dans l'intervalle `]C⁻, C⁺]` » n'est garanti par aucun théorème (la cellule a une longueur logarithmique `π/T`, inférieure aux écarts `log(p_{n+1}/p_n)` pour 4 534 rangs sur 5 000).

---

## F. Synthèse de la causalité

### C1 — Grammaire
Compilé : §B (alternance, verrou, N11/N15/N51/N55, W1–W5, G4). G1 ≡ `weighted_orientation_abs_le` ; G2, G3 [PAPIER seulement, plan Luna §5] ; `grammar_cross_difference` absent. Hypothèses : chemins abstraits `s : ℕ → Bool`, poids réels arbitraires ; aucune équidistribution de Dirichlet prouvée ; `N1• − N5•` non borné (biais de Chebyshev). Contre-modèles [LEAN-OUT] `common_shift`, `positive_common_unbounded`, `monotone_defect_countermodel` (`TDD_GrammarChannelObstructions.lean`). **Propriété `β` dans la grammaire : nulle** — `rank_grammar_unconditional` (`n_l = n_e + 1`, aveugle à `β` et `T`), `reading_transition_radial_blind` (`rfl`), `expectedMinimumPrime_succ_of_passage` (« aucune restriction sur `β` »). Canaux : `−ζ'/ζ = C_D + log2·2^{−z} + log3·3^{−z} + Q`, `Q` holomorphe sur `Re z > 1/2` (T2, papier), `D₁₅ − D₅₁` holomorphe sur `Re z > 0` (T1, papier) : donc **le canal différentiel ne porte aucun zéro de ζ**, et le canal commun `C_D` porte **tous** les zéros : « borner le canal commun » est l'obligation §H, sans gain. Une contrainte croisée nouvelle devrait relier `C_D` à `D₁₅ − D₅₁` au-delà de T1 : aucun théorème ne le fait, et dans `W_δ` les mêmes canaux existent avec `β` OFF (critère C.1 non rempli). Nécessaire : une propriété des **premiers eux-mêmes** (intégralité) qui ne survive pas à `W_δ`.

### C2 — Rigidité spectrale
`no_intruder`, `fibre_balance`, `cpow_series_growth_fibre_zero` [LEAN] ; `active_support_iff_zero` [LEAN-OUT]. Garantit : toute représentation du reste a exactement le support des zéros, avec les bonnes multiplicités. Ne garantit pas : la partie réelle (vrai dans `W_δ`) ; la queue infinie (`Z1` fini). Contre-modèle : `incidence_budget_is_free`, réindexation de phase `(u,j) ↦ (u+kv, j−k)`. Propriété nécessaire : une borne du signal infini (= §H).

### C3 — Transport authentique ON
A1–A9 (`TDD_TransportReductionAudit.lean`, axiomes standard, hors build) : A1 `j = Ae + b`, ON ⟹ `j = b`, `b = 0 ?` ; A2 `F(q,0) = 0 ?` ; A3 coercivité `j² ≤ V ≤ Ae²` ; A4 absorption `|b| ≤ q|j|`, `q < 1` ; A5 bornes arbitrairement petites ; A6 parité impaire ; A7, A8 contre-modèles (cycle `0,1,0` ; fibre `{−1,1}`) ; A9 reformulation. Les auteurs : « nombre d'obligations éliminées : zéro ». La loi indépendante demandée (§5 du prompt) : `b = 0` et `F(q,0) = 0` doivent venir « d'une loi indépendante de reconstruction ou de comptage » ; or pour le producteur authentique (successeur canonique), `F(q,0) = 0 ⟺ β_l = 1/2` (`mirrored_successor_iff_on`) : la loi recherchée **est** l'énoncé terminal, et `noRadialShift_iff_onLine` [LEAN] dit la même chose dans le build. Il n'existe donc pas de « loi de transport » intermédiaire : toute loi qui donne `F(q,0) = 0` est équivalente à ON.

### C4 — Reste arithmétique
Réduction compilée : `mirror_pair_exponent_le` ; `remainder_growth_of_blocks` (depuis `|primeMass N − N²/2| ≤ C N^{1+θ}`) ; `finite_exponential_sum_bounded_imp_nonpos` ; exposant 1 acquis. Contre-modèle `W_δ`. Propriété nécessaire : `θ < 1 − β_n`. Par §D.3, aucune version signée, locale ou dilatée n'est plus faible.

---

## G. TimesFM

### G.1 État réel revérifié (2026-10-27)
`experiments/E-XXX-TimeFMPatternMatching/` : `README.md`, `generate.py`, `generate_large.py`, `test_zeros.csv` (3 zéros), `sample_output/{metadata.json, splits.json, timesfm_long.csv (6 816 lignes), timesfm_multichannel.csv (852 lignes)}`. `metadata.json` : `x_max = 10⁴`, `du = 0,01`, 853 échantillons, 1 204 premiers, **3 zéros** (« embedded first 10 approximate ordinates; NOT a certification file »), `delta_off = 0,1`, avertissements explicites (OFF synthétique ; `W_abel_proxy` proxy ; demi-échelle diagnostique ; sommes tronquées ; gain de prévision = association). `generate_large.py --prime-count 2000000 --zero-count 2000000 … --spectral-zero-count 0` est un contrat d'export (aucune somme spectrale). Localement : 5 000 zéros d'Odlyzko (`experiments/data/odlyzko_zeros1_first5000.txt`) ; **le fichier des 2 001 052 zéros était absent** de la machine et du dépôt au moment de la rédaction (retrouvé ensuite : table `zeros6` d'Odlyzko, voir G.7) ; `p_{2 000 000} = 32 452 843` générable. internal-app : `/opt/internal-app/app/services/timesfm_forecasting.py`, `docs/TIMESFM_INTEGRATION.md`, `tests/test_timesfm_integration.py` présents ; `/opt/internal-app/.venv` : `timesfm` importable, `torch 2.13.0+cpu`, pas de GPU, poids `models--google--timesfm-3.0-pytorch` dans le cache HF. À retirer si réutilisé : `make_positive=True` et les `max(0,·)` (séries signées).

### G.2 Ce que TimesFM peut et ne peut pas faire ici
Un modèle de prévision opère sur une fenêtre finie de `u = log x`. Par CM6 et §D.3, toute propriété `𝒞` capable d'exclure une première rupture est asymptotique (une borne sur `[1, X]` n'exclut aucun zéro : les zéros inconnus au-dessus de `T_n` peuvent compenser sur toute fenêtre finie). Une propriété finie que TimesFM pourrait détecter est donc soit une identité (vraie pour tout `β`), soit une mesure sans portée universelle. **Il n'existe pas de candidat `𝒞` que TimesFM puisse départager** (critère §8.5 du prompt : « une expérience qui n'alimente aucun lemme terminal doit être écartée »).

### G.3 Les cinq vues A–E du prompt source, jugées sur le critère
A (marge) : tranchée [NUM], fausse et `β`-aveugle. B (demi-échelle) : tranchée [PAPIER §D.2], multiplicateur constant. C (grammaire) : `β`-aveugle au rang près (§F.C1). D (signature OFF) : la seule vue à contenu mathématique ; mais son résultat est connu exactement par la formule explicite (§G.4) et ne nécessite ni apprentissage ni 2 M de zéros. E (raccord au contact) : réductible à E.2. Les sept tests obligatoires (§8.4) n'ont donc d'objet que pour D, et D se calcule directement.

### G.4 Vue D exécutée directement (sans TimesFM) [NUM] — `experiments/PLAN_FABLE_20261027_off_window_check.py`, résultats `_results.txt`
Premiers `≤ 10⁷` (664 579), 5 000 zéros, grille de 400 points en `u`. Contrôle : `max |R_arith − R_spec| / √x = 4·10⁻⁶` (la formule explicite compilée est numériquement exacte) ; `|R(x)| ≤ 0,0204 √x` sur `[10, 10⁷]`. Quartet OFF **synthétique, contrefactuel, non certifié** remplaçant le zéro de rang `n₀` : enveloppe du terme miroir `x^{1−β}/|ρ*(ρ*+1)|`. Seuil `x₀` où elle dépasse `3·|R|` (extrapolation `|R| ≤ c√x`, `x₀ = (3c|ρ*(ρ*+1)|)^{1/(1/2−β)}`) :

| `n₀` | `T` | `β = 0,45` | `β = 0,40` | `β = 0,30` | `β = 0,10` |
|---|---|---|---|---|---|
| 10 | 49,8 | `10^{43,6}` | `10^{21,8}` | `10^{10,9}` | `10^{5,5}` (atteint sur la grille à `1,7·10⁵`) |
| 100 | 236,5 | `10^{70,7}` | `10^{35,3}` | `10^{17,7}` | `10^{8,8}` |
| 1000 | 1419,4 | `10^{101,8}` | `10^{50,9}` | `10^{25,5}` | `10^{12,7}` |

Lecture : une première rupture proche de la ligne (`β_n ≥ 0,45`), même basse, est **invisible dans toute plage calculable des premiers** ; la contrainte des premiers qui l'interdit est nécessairement asymptotique (cohérent avec E218 : `log₁₀ x_cross = 54,65` à `T_{10}`, `d = 0,01`). Une campagne TimesFM sur `x ≤ 10⁷` (ou `3·10⁷` avec 2 M de premiers) ne peut observer que des quartets `β ≤ 0,3` à `T ≤ 50`, déjà exclus par les certificats `N(15) = 1`, `N(22) = 2`, `N(28) = 3` et par E310 pour le premier zéro.

### G.5 Recommandation (avant exécution ; voir G.6 pour la campagne effectivement menée)
**Aucune campagne TimesFM.** Si l'auteur la maintient malgré ce plan, protocole borné minimal (vue D seule, `x ≤ 10⁷`, 5 000 zéros, CPU, `nohup`, < 30 min) avec critères : résultat invalidant = détection d'un quartet synthétique à `β ≥ 0,45` sur `x ≤ 10⁷` (contredirait §G.4, donc erreur de calcul) ; résultat « justifiant une tentative de preuve » : **aucun n'existe**, puisque la propriété détectée serait finie (CM6). Traduction Lean envisagée : aucune.

### G.6 Campagne TimesFM exécutée (E377, 2026-10-27, à la demande de l'auteur) [NUM] — `experiments/E377_TimesFM_CertificateCampaign/E377_RESULTS.md`
Une campagne, cinq vues, sept témoins (§8.4), 255 prévisions TimesFM 3.0 (CPU, 789 s), patron internal-app (base déterministe, verdict explicite). Résultats : (i) vue D : un OFF n'est visible dans le reste des premiers que si `2x^{1/2−β}/|ρ*(ρ*+1)| ≳ σ ≈ 4·10⁻³` ; à T = 1 419 aucun β n'est visible (ratio 1,000), à T = 49,8 β ≥ 0,4 invisible ; quand il est visible la série devient **plus** prévisible (mode dominant, gain 3–28×), donc le bon instrument est l'exposant de croissance (Landau), pas l'anomalie ; (ii) témoin 4 : un spectre à fréquences déplacées est **plus** prévisible (2,8×) que l'authentique (1,2×) : la prévisibilité ne certifie rien ; (iii) vue C : grammaire permutée aussi bonne que l'authentique (4,80 vs 4,97·10⁻³) ; (iv) vue B : `E−½E(x/2)` et `D₄` changent de signe (max +1,97·10⁻², +8,5·10⁻²) ; (v) vues A/E : lecture `C⁺<p_min` = 0,4460 pour tout β ∈ [0,3 ; 0,5], séries de marge identiques pour β = 0,5 et 0,1, premiers permutés aussi bons pour les écarts de zéros. Conjecture explicite produite, 𝒞_TF « aucun mode `e^{(1/2−β)u}` dans `R/√x` », qui échoue au test de non-circularité (⟺ RH). Aucun lemme terminal alimenté ; décision L inchangée.

### G.7 Rectificatif données et campagne grandes bases (E378, 2026-10-27) [NUM] — `experiments/E378_TimesFM_LargeBases/E378_RESULTS.md`
Le « catalogue de 2 001 052 zéros » est la table publique `zeros6` d'Odlyzko ; téléchargée, son SHA-256 est identique à l'empreinte enregistrée par E2M pour le fichier de l'auteur ; elle est versionnée (`experiments/data/odlyzko_zeros6_2001052.txt`, provenance jointe). Les comptes E2M sont reproduits exactement. E378 : premiers ≤ 10⁹ (base d'E327, 50,8 M), 2 M de zéros, 116 prévisions TimesFM, chacune confrontée au moteur déterministe internal-app et aux références théoriques (`e378_verify.py`, 11/11 PASS, pytest). Résultats : spacings des zéros et écarts de premiers sans structure prédictive au-delà de la médiane locale (mêmes gains sur les témoins Cramér/GUE) — réponse négative à la limite (v) d'E327 ; S(T) à mémoire longue (TimesFM −25 % contre AR(8)), sans lien avec β ; vue D à 10⁹ : seuils de visibilité déterministes confirmés, aucun OFF β ≥ 0,45 visible pour T ≥ 50. E377 a reçu la même vérification (`E377_VERIFICATION.md`, 11/11). Décision L inchangée.

---

## H. Théorème candidat principal et raccord global–local

### H.1 Le raccord démontré (sens local ⟹ global) [LEAN]
Soit `n` la première rupture, `β_n < 1/2`, `T_n`. Alors pour tout `θ < 1 − β_n` et tout `C`, `∀ x > 1, ‖smoothedRemainder x‖ ≤ C x^θ` est faux ; autrement dit `remainderExponent ≥ 1 − β_n > 1/2` (`mirror_pair_exponent_le_remainderExponent (mirrorMember (cM n))`). **C'est l'unique théorème compilé qui transporte `β_n` jusqu'aux premiers**, et il conserve l'identité de l'événement : la contribution `−m x^{1−β_n+iT_n}/(ρ*(ρ*+1))` du miroir est un terme de la même somme `∑' ρ` dont `hImposedBreak` et `hGapSync` parlent.

### H.2 Candidat principal `𝒞★` (énoncé précis)
> **`𝒞★(θ)`** : il existe `C` tel que pour tout `x > 1`, `Re(smoothedRemainder x) ≥ −C x^θ` (borne **signée**, la plus faible de la classe), avec `θ < 1 − β_n` pour la première rupture `n` du contexte.

Hypothèses : les 27 faits du contexte (en particulier `hLow`, `hBand`). Conclusion : `False` via §H.1 (version signée via §D.3, version bilatérale via `mirror_pair_exponent_le` directement). Rôle : **c'est exactement la propriété manquante**, sous sa forme la plus faible connue.

### H.3 Test de non-circularité de `𝒞★` — **échoue**
Par §D.3 et Ingham : `𝒞★(θ)` ⟺ `∀ ρ, Re ρ ≤ θ`. Au contexte, `θ < 1 − β_n` : `𝒞★` ⟺ « le miroir `1 − β_n + iT_n` n'est pas un zéro » ⟺ « `cM n` n'est pas OFF » : **`𝒞★` est la négation de l'hypothèse, écrite sur les premiers**. Quantifiée sur toutes les ruptures possibles (`β_n` peut être arbitrairement proche de `1/2`, `hBand` ne l'empêche pas), `𝒞★` est RH (`riemannHypothesis_iff_remainder_sqrt_growth`). Les variantes locales (fenêtre `[X, KX]`), signées, dilatées (`LE`), ou pondérées (Weil localisée) sont dans la même classe d'équivalence (§D.2, D.3, D.6). **Verdict : `𝒞★` identifie le verrou ; il ne le démontre pas.**

### H.4 Ce qu'un candidat indépendant devrait être (critères nécessaires, tous démontrés ci-dessus)
1. **Faux dans `W_δ`** (§C.1) : utiliser l'intégralité `a(n) ∈ ℕ` / `Λ(p^k) = log p`, pas seulement positivité, produit eulérien, équation fonctionnelle, formule explicite.
2. **Asymptotique** (CM6, §G.2) : aucune propriété d'une plage finie ne suffit.
3. **`β`-sensible** (§E.2) : hors de la classe « cellule / contact / rang / grammaire au rang près ».
4. **Hors de la classe des exposants de croissance** de `LE` pour toute dilatation `L`, signée ou non (§D.2–D.3) : sinon ⟺ région sans zéro.
5. **Non équivalente à `F(q,0) = 0`** pour le producteur authentique (§F.C3) : sinon = but.
Dans tout le corpus (Lean, quatre études, neuf TDD, PDF, E44–E376, mon plan précédent), **aucun énoncé ne satisfait 1 et 4 simultanément**. Je ne connais pas, dans la littérature, de propriété des premiers satisfaisant 1–5 et démontrée. Ceci n'est pas un théorème d'impossibilité (le prompt l'interdit à juste titre) : c'est la liste exacte des conditions que devra remplir toute proposition future, chacune justifiée par un théorème ou un contre-modèle précis.

---

## I. Stratégie de preuve (pour `𝒞★`, à titre d'obligation, non de programme)
1. Exprimer `𝒞★` sur `primeMass N = Σ_{n<N} Λ(n)(N−n)` (`remainder_growth_of_blocks` [LEAN] transfère `|primeMass N − N²/2| ≤ C N^{1+θ}` vers `R`).
2. Produire la borne `N^{2−β_n−η}`. Toute preuve connue passe par une région sans zéro (méthodes de de la Vallée-Poussin, Vinogradov–Korobov : `β > c/(log T)^{2/3+ε}`, **plus forte** que `hBand` mais sans atteindre `1/2`), donc par `ζ` et non « depuis les premiers ». Une preuve « depuis les premiers » devrait établir une annulation de type `Σ_{n<N} Λ(n)(N−n) − N²/2 = O(N^{2−β_n−η})` par une méthode arithmétique (crible, grand crible, dispersion) : aucune ne dépasse l'exposant `1` sans information sur `ζ`. Obligation ouverte ; aucune étape intermédiaire démontrable connue.

---

## J. Traduction Lean

### J.1 Chaîne (§13 du prompt), flèche par flèche
| Flèche | Source → cible | Hypothèses | Statut | Reste |
|---|---|---|---|---|
| Identités exactes | `smoothed_riemann_explicit_formula` → `smoothedRemainder_eq_tsum_residueTerm` | `1 < x` | [LEAN] | — |
| **Nouveau lemme indépendant** | `𝒞★(θ)` avec `θ < 1 − β_n` | contexte | **[OUVERT]** = région sans zéro | tout |
| Transport | `mirror_pair_exponent_le` (`RemainderExponent.lean:201`) | `∀ x > 1, ‖R x‖ ≤ C x^θ` | [LEAN] | — |
| Incompatibilité | `mirrorMember_radial`, `hBand`/`hLow` → `1 − β_n ≤ θ < 1 − β_n` | | [LEAN] (`linarith`) | — |
| But | `authentic_engaged_cascade_forbids_insertion` | | [OUVERT] | `𝒞★` |
| Terminal | `riemannHypothesis_terminal` (`DemonstrationChain.lean:1035`) | | dépend du but | — |

### J.2 Lemme de verrouillage (**compilé en isolation le 2026-10-27**, `lake env lean`, axiomes `[propext, Classical.choice, Quot.sound]` ; **ne change pas le but**, optionnel)
```lean
open RHV3Lean
/-- Tout vrai zéro est exclu par une borne du reste des premiers d'exposant `< 1 − β`.
Conditionnel : la borne est l'obligation ouverte ; ce lemme ne la démontre pas. L'hypothèse
`β < 1/2` est INUTILE (le linter le signale) : la structure de première rupture ne joue aucun
rôle dans cette route, ce qui confirme §E.2 et §H.3. -/
theorem first_break_excluded_of_remainder_bound (z : TrueZero)
    (_hLow : rZeroRadialPosition z.1 < 1 / 2) {θ C : ℝ}
    (hθ : θ < 1 - rZeroRadialPosition z.1)
    (h : ∀ x : ℝ, 1 < x → ‖smoothedRemainder x‖ ≤ C * x ^ θ) : False := by
  have := mirror_pair_exponent_le h z
  have h2 : 1 - rZeroRadialPosition z.1 ≤ θ := le_trans (le_max_right _ _) this
  linarith
```
Dépendances : `RemainderExponent.lean` seul. Son seul apport : fixer **dans Lean** la forme exacte de l'obligation (nom honnête : il dit « exclue par une borne », pas « exclue »). Je ne le livre que sur validation (§14).

### J.3 Lemmes optionnels de classe (négatifs, sans effet sur `False`)
- `halfScale_growth_bounds_zero` : pour `c ≥ 0`, `‖R x − c·R(x/2)·(…)‖ ≤ C x^θ` ⟹ `Re ρ ≤ θ` pour tout `ρ` avec `1 − c 2^{−ρ−1} ≠ 0` ; corollaire direct de `cpow_series_growth_fibre_zero`. Ferme Luna 2 dans Lean.
- `pivotCoordinate` : déjà compilé (`pivotCoordinate_sameHeight_shift_le_one`) ; rien à ajouter.
Ni l'un ni l'autre ne contribue à `False` ; je recommande de **ne pas** les engager avant la décision de direction.

### J.4 Dernière application au but
Impossible sans `𝒞★`. Aucune réécriture du but, aucune hypothèse supplémentaire, aucun `sorry`.

---

## K. Risques et contre-modèles (appliqués au candidat)
- CM1 (même hauteur ≠ consécutifs) : `𝒞★` n'utilise pas la consécutivité ; respecté.
- CM2 (gel ≠ contradiction) : respecté ; le gel n'entre pas dans `𝒞★`.
- CM3 (fibre sans point fixe) : respecté.
- CM4 (unicité n'exclut pas OFF) : respecté ; `𝒞★` est une borne, pas une unicité.
- CM5 (demi-échelle conserve les singularités) : démontré en général (§D.2).
- CM6 (observation finie) : `𝒞★` est asymptotique ; mais c'est pourquoi aucune expérience ne peut l'étayer (§G).
- CM7 (inégalité vraie sur un état, fausse sur l'autre) : `𝒞★` porte sur le reste global, même objet pour tous les états ; respecté.
- CM8 (modèle à zéros déplacés satisfaisant les identités) : `W_δ` satisfait tout sauf `𝒞★(θ < 1/2+δ)` ; `𝒞★` est donc bien séparant — mais parce qu'il **est** la position des zéros.
- Risque principal : présenter `𝒞★`, `𝒞★` signé, `𝒞★` de fenêtre, Luna 2 signé ou Weil localisé comme des énoncés distincts. Ils sont équivalents (§D.3, D.6).
- Risque secondaire : réintroduire une marge géométrique ou une contrainte de rang comme certificat : exclu par §E.2–E.3 et §F.C1.

---

## L. Décision scientifique
- **Candidat suffisamment fondé pour engager la formalisation : non.**
- **Candidat réfuté : non** — `𝒞★` est vrai si RH est vraie.
- **Candidat ouvert avec obligation précisément identifiée : oui.** L'obligation est `𝒞★(θ)` pour un `θ < 1 − β_n` à la première rupture, c'est-à-dire une région sans zéro excluant le miroir ; aucune forme signée, locale, dilatée, grammaticale, géométrique ou de transport n'est plus faible (théorèmes §D.2, D.3, E.2, F.C1, F.C3). Universellement quantifiée, c'est RH.
- **Conséquences opérationnelles** : (1) ne pas modifier `authentic_engaged_cascade_forbids_insertion` ; (2) ne pas lancer de campagne TimesFM ni générer les 2 M de zéros pour ce but ; (3) livrer, sur validation seulement, `first_break_excluded_of_remainder_bound` comme verrou documentaire (§J.2) ; (4) toute proposition future doit satisfaire les cinq critères §H.4 **avant** toute expérience ou formalisation ; (5) la demande du PDF binaire reste ouverte (seule la transcription de la directive a été utilisée : l'incohérence du fond `3/8 X²` (§D.2) devra être vérifiée sur l'original).

---

## Preuves d'exécution (toutes réelles, 2026-10-27)
- `git log --oneline -3` : `701a94d4`, `ad63ca57`, `7a9534c7` ; `git status` propre.
- Contexte du but : `experiments/PLAN_FABLE_20261027_build.log` lignes 34032–34110.
- `scripts/goal_dependencies.py` : 27 faits, 0 consommé.
- `lake env lean` sur un fichier `#print axioms` (scratchpad `Axioms.lean`, `Axioms3.lean`) : 15 théorèmes, axiomes standard ; `riemannHypothesis_terminal` dépend de `sorryAx` via le but ouvert (journal ligne 34378).
- `lake env lean` sur le lemme §J.2 isolé (scratchpad `Lock.lean`) : EXIT=0, axiomes standard, avertissement `hLow` inutilisée.
- `experiments/PLAN_FABLE_20261027_off_window_check.py` → `experiments/PLAN_FABLE_20261027_off_window_results.txt` (0,9 s, 10⁷ premiers, 5 000 zéros).
- `experiments/PLAN_FABLE_20261027_delta_margin_check.py` → `_results.txt` (session précédente).
- Inventaires par agents de lecture (E44–E376 ; TDD/causalité ; grammaire/objets) : conclusions intégrées aux §A.5, B, C.3, F ; chaque nombre cité provient du fichier indiqué.
