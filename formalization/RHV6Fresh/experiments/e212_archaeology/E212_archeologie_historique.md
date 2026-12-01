# E212 — Audit archéologique : persistance du régime ON (toutes branches, 2026-10-13)

Méthode : `git log --all -S'<clé>' -- formalization` sur les 34 clés demandées (4688 commits, 11 branches locales + 11 distantes),
`git show SHA:path` pour les signatures, `git grep HEAD` pour la présence actuelle. Aucun build relancé : le statut de compilation
vient des messages de commit (EXIT, « build PASS », « 0 sorry ») et de l'appartenance à l'import de `RHV6Fresh.lean`. HEAD = `dcc25340`.
Aucun fichier `REX*` n'existe dans l'historique ; le seul « REX » est le commit `a4076a04` (2026-09-22, REX de l'auteur sur l'audit
de clôture, unicité de la Tour ; sans rapport direct avec la persistance ON).

Légende : PROVED (inconditionnel, axiomes standard) · CONDITIONAL (hypothèse nommée) · ⟺RH · REFUTED (réfutation compilée /
contre-modèle) · OBSERVED (numérique) · MISSING (but ouvert).

## 1. Tableau

| # | Origine (SHA, fichier) | Nom | Hypothèses → conclusion (exactes) | Compilé hist. | Contre-modèle / réfutation | Retrait | HEAD | Statut |
|---|---|---|---|---|---|---|---|---|
| 1 | `d313bbdd` 2026-09-30, `Terminal/NoRegimeChange.lean` | `PNoRegimeChange` | `∀ p q : TZeroPassage, p.zLaterMember = q.zEarlierMember → ¬((VerticalPassage p ∧ HorizontalPassage q) ∨ (HorizontalPassage p ∧ VerticalPassage q))` | oui (seule `def P…` du code) | — | non | `NoRegimeChange.lean:291` | prémisse ⟺RH |
| 2 | `d313bbdd` | `noRegimeChange_iff_riemannHypothesis` | `PNoRegimeChange ↔ RiemannHypothesis` (via `riemannHypothesis_iff_no_regimeEntry` + `exists_two_heights` + `allHorizontal_of_bottom_horizontal`) | oui | — | non | `:363` | ⟺RH |
| 3 | `fb8b2508` 2026-09-29, `Terminal/TowerRaccord.lean` | `PTowerRaccordOrientation` | `∀ p hE hL, (towerRaccordOf p hE hL).Oriented` ; ⟺ RH **modulo** `PNoLowOffZero` | oui | même hauteur `T ≥ 2` : raccord strictement renversé (`towerRaccord_reverses_of_sameHeight`) | `d313bbdd` (remplacée par `PNoRegimeChange`, décision de l'auteur) | 1 mention (commentaire) | ⟺RH (mod amorce) |
| 4 | `389ab347` 2026-09-29, `Terminal/LocalReading.lean` | `PLocalReadingOrientation`, `PNoLowOffZero` | `‖zeroTerm l (Occ l)‖ ≤ ‖zeroTerm e (Occ l)‖` sur tout passage ; `PNoLowOffZero : ∀ z, OFF z → 2 ≤ T_z` | oui | déchargée mode A (vertical pur), **réfutée mode C** (même hauteur, `T ≥ 2`) ; mode B = résidu | `fb8b2508` (absorbée par le raccord) / `d313bbdd` | fichier présent, prémisses retirées | ⟺RH (mod `PNoLowOffZero`) |
| 5 | `8534fbc6` 2026-09-28, `Terminal/InterTowerExcess.lean` | `PNoNullPassage` / `noNullPassage_iff_riemannHypothesis` | `∀ p, ¬ PZeroPassageRelationNull p` ↔ RH (↔ `PHeightProgression`, ↔ PITE) | oui (3882 jobs, 0 sorry) | le passage nul OFF satisfait toutes les hypothèses grammaticales de PITE avec `J = 0` | `fb8b2508` | 4 mentions, aucune déclaration | ⟺RH |
| 6 | `03848069` 2026-09-28, `Terminal/HorizontalExclusion.lean` | `HorizontalMirrorRealization`, `horizontalExclusion_iff_riemannHypothesis` | HMR p := `T_e = T_l ∧ β_e < β_l ∧ (OFF e ∨ OFF l)` ; `(∀ p, HMR p → False) ↔ RH` | oui (3883 jobs) | — | l'équivalence retirée `fb8b2508` ; def conservée | def `:59` | ⟺RH |
| 7 | `03848069` | `energy_balance_two_primes_false` | `β_e < β_l`, `0 < q₁ < q₂`, `‖zeroTerm e q₁‖ = ‖zeroTerm l q₁‖`, `‖zeroTerm e q₂‖ = ‖zeroTerm l q₂‖` ⊢ `False` | oui | — | non | `HorizontalExclusion.lean:277` | PROVED |
| 8 | `03848069` | `PEnergyBalanceAtRaccords`, `energyBalance_iff_riemannHypothesis` | sur tout passage HMR : égalité des normes à `q = Occ(l)` ET à `q = p_min(l)` ; ⟺ RH | oui | objection de l'auteur (`e07756e3`) : prémisse mal posée (ces premiers ne sont pas des rayons des Tours) | `fb8b2508` | 5 mentions, aucune déclaration | ⟺RH |
| 9 | `098662cc` 2026-09-28, `experiments/e116_compiler_residual/P3c.lean` (hors build) | E116 P3/P3c/P6 | après injection de tout le contexte du passage OFF : **deux buts** `Occ(l)^{β_e}/‖ρ_e‖ = Occ(l)^{β_l}/‖ρ_l‖` et `p_min(l)^{β_e}/‖ρ_e‖ = p_min(l)^{β_l}/‖ρ_l‖` | EXIT≠0 (sondes) ; linarith/nlinarith/field_simp/exact? échouent | — | sondes supprimées `1a61a410` (2026-10-04) | non (historique seul) | MISSING |
| 10 | `87c5ad20` 2026-09-28, P7 | E116 P7 | sous `PVerticalEnergyPush` : deux buts `q^{β_l}/‖ρ_l‖ ≤ q^{β_e}/‖ρ_e‖` (cas `T_e<T_l`, cas même hauteur) | EXIT≠0 | auteur : P7 circulaire (part de `PVerticalEnergyPush ↔ RH`), redéroule V5 | sondes supprimées `1a61a410` | non | MISSING (circulaire) |
| 11 | `e07756e3` 2026-09-28, `Terminal/GeometricEnergyRaccord.lean` | `pivotCell_amplitude_brackets` | `(z : TrueZero) (hq : 0 < q)` ⊢ `‖zeroTerm z (contactMinusAt z (pivotCoordinate z q))‖ < ‖zeroTerm z q‖ ∧ ‖zeroTerm z q‖ ≤ ‖zeroTerm z (contactPlusAt z …)‖` | oui, 0 sorry | « ne force et ne peut forcer aucune égalité » | non | `:71` | PROVED |
| 12 | `e07756e3` | `sameHeight_pivotCoordinate_dichotomy`, `horizontal_cell_dichotomy_at_raccords` | `T_e = T_l` ⊢ cellule de `l` = cellule de `e` + {0, +1, −1}, aux deux raccords `Occ(l)`, `p_min(l)` | oui | aucune branche exclue | non | `:132`, `:160` | PROVED (ne ferme rien) |
| 13 | `3d60adf2` 2026-09-28, `Terminal/VerticalEnergyPush.lean` | `PVerticalEnergyPush` (V5) | `∀ p hE hL, ∀ q ≥ 1, ‖zeroTerm l q‖ ≤ ‖zeroTerm e q‖` ⟺ RH | oui (3886 jobs) | `amplitude_inverts_of_radial_lt` : `β_e < β_l ⟹` inversion au-delà de `q₀` | `fb8b2508` | 3 mentions | ⟺RH |
| 14 | `3d60adf2` | `passage_energy_sign_dichotomy` | tout passage : `T_e < T_l` ∨ (`T_e = T_l` ∧ `∃ q₀ ≥ 1, ∀ q > q₀, ‖zeroTerm e q‖ < ‖zeroTerm l q‖`) | oui | — | non | présent | PROVED |
| 15 | `c69add83` 2026-09-29, `Terminal/EnergyIdentity.lean` | `PVerticalDominatesAtRaccord` | `horizontalEnergy ≤ verticalEnergy` aux deux raccords ; identité `log(A_l/A_e) = H − V` ; résidu P7 ⟺ `H ≤ V` | oui | même hauteur : `H` domine `V` au-delà d'un seuil | `fb8b2508` | 1 mention | ⟺RH (nommée, non démontrée) |
| 16 | `fca9c7e0` 2026-09-28, `Terminal/GrammarForcesStop.lean` | `PGrammarByHeight` | `∀ z, nZeroSourceIndex z = nZeroHeightEventIndex (tZeroHeightEvent z)` ⟹ `J > 0` | oui | grammaire par rang seule admet `J = 0` (G2) ; « J>0 partout » ⟺ RH (G3) | `fb8b2508` | 0 | ⟺RH |
| 17 | `51bf3fda` 2026-09-25, `Terminal/MirrorEventCollision.lean` | `PMirrorTransport` | `∀ z, β_z < 1/2 → memberHeightTransport (mirrorMember z)` ↔ RH | oui | `mirror_transport_refuted` (hors ligne : `h(z*) = h(z) ≤ n(z) < n(z*)`) | `fb8b2508` | 0 | ⟺RH / REFUTED pour chaque OFF |
| 18 | `43d5fbfd` 2026-09-29, `Terminal/RegimeCapture.lean` | `PRegimeCapture`, `regimeCapture_iff_riemannHypothesis (hLow)` | `∀ p, 0 < T_e → β_e = 1/2 → β_l = 1/2` ; ⟺ RH modulo `PLowestZeroOnLine` | oui | — | fichier retiré `fb8b2508` | non (fichier absent) | ⟺RH (mod amorce) |
| 19 | `43d5fbfd` → restauré `30977990` (2026-10-10), `Terminal/CaptivityWithoutOn.lean` | `regime_captive_of_prime` | `(p) (hE) (hL)` ⊢ `Occ l = p_min e ∧ contactMinusAt l (pivot…) < p_min l ∧ p_min l ≤ contactPlusAt l (pivot…)` | oui | aucun : vrai pour toute `β` | — | `CaptivityWithoutOn.lean:38` | PROVED (aveugle à `β`) |
| 20 | `b98734ab` 2026-09-30, `Terminal/EngagedPersistence.lean` | `engaged_persists_to_infinity` | `hOnly : ∀ p, VerticalPassage p → β_e = 1/2 → β_l = β_e`, `o` vertical, `β(o.l) = 1/2` ⊢ tout membre au-dessus ON, atteint et quitté verticalement | oui | `regimeWitness_regime_changes` (`801a5b08`) : fonction sans paramètre, miroir, conjugaison, réelle sur la ligne, ON à `T=1` puis jumeaux à `T=2` | non | `:66` | CONDITIONAL (`hOnly` ⟺ RH avec amorce ; `heightOnly_of_riemannHypothesis`) |
| 21 | `fba16d0c`/`c4eef2c0` 2026-09-30, `Terminal/RegimeChange.lean` | `junction_vertical_vertical` | `p.zLaterMember = q.zEarlierMember`, `VerticalPassage p`, `VerticalPassage q` ⊢ `β(p.l) = 1/2` | oui | — | non | `RegimeChange.lean:101` | PROVED |
| 22 | `fba16d0c` | `riemannHypothesis_iff_no_regimeEntry` | RH ⟺ (aucune jonction V→H) ∧ (aucun départ horizontal du membre le plus bas) | oui | — | non | `:292` | ⟺RH |
| 23 | `9f136f27` 2026-09-30, `Terminal/GrammarKinematics.lean` | `first_off_configuration_two_transitions`, `_alternation_floor` | chaîne `ZeroChain 2`, `β₀ = 1/2`, `β₁ < 1/2`, `T₁ = T₂` (± `β₂ > 1/2`, `3 < Occ`) ⊢ registre `ΣX = H − T₂ log r₂`, plancher d'alternance | oui | vrai dans le monde témoin ; ne confronte rien | non | présent | PROVED (identité, ne réfute pas OFF) |
| 24 | `0a9ffed0` 2026-10-01, `Terminal/EngagedClosureVerdict.lean` | `conservation_not_structural`, `riemannHypothesis_iff_conservation_and_base` | loi locale (départ ON ⟹ arrivée ON) violée sur deux membres consécutifs du monde témoin ; RH ⟺ loi + amorce | oui | **contre-modèle compilé** | non | `:135` | REFUTED (comme conséquence structurelle) |
| 25 | `8afbf573` 2026-10-01, `Terminal/SpontaneousRegimeBreak.lean` | `engagedBreakWorld_line_then_twins` | monde à poids `Λ(n)n^c` : un membre ON à `T` puis deux jumeaux à `T+τ` | oui | consécutivité NON compilée (ne réfute pas une transmission entre consécutifs) | non | `:242` | REFUTED (partiel) |
| 26 | `35e94149` 2026-10-03, `Terminal/RegimeWindow.lean` + E158 | `log_charge_eq`, `abs_log_charge_le`, `mirrorPairTerm_even`, `mirrorPairTerm_first_order_blind` | `log C.charge = C.offset·(log(M₂/M₁) − log(M₃/M₂))` ; `mirrorPairTerm q T (−d) = mirrorPairTerm q T d` ; dérivée nulle en `d = 0` | oui (16 théorèmes) | E158 : défaut côté premier ∝ `d²` (rapport 4,00), horizon ≫ mot (d=0,1 : > 10⁷) ; charge amplifiante 51,6 % des triples | non | `:133`, `:167` | PROVED + OBSERVED (aucune contradiction) |
| 27 | `6450e212` 2026-10-04, `Terminal/SymmetricWinding.lean` | `symmetric_winding_iff_onLine` | `(hE) (hL) (hOn : β_e = 1/2)` ⊢ `(InsideField e l ∧ InsideField e (mirrorMember l)) ↔ β_l = 1/2` | oui (3946 jobs) | tentative sans hypothèse : deux buts (support ; Tour du miroir) | non | `:33` | ⟺ (caractérisation locale) |
| 28 | `6450e212` | `inside_iff_support` | `β_w ≤ β_z` ⊢ `InsideField z w ↔ ‖ρ_z‖ ≤ ‖ρ_w‖` | oui | — | non | `:52` | PROVED |
| 29 | `346bade3` 2026-10-04 | `whole_tower_inside_iff` | `(∀ x > 0, ‖zeroTerm w x‖ ≤ ‖zeroTerm z x‖) ↔ β_w = β_z ∧ ‖ρ_z‖ ≤ ‖ρ_w‖` | oui | tentative sans hypothèse : deux buts (`x ≥ 1`, `0 < x < 1`) | non | `:79` | PROVED (l'antécédent sur tout passage ⟺RH : `riemannHypothesis_iff_passage_whole_winding`) |
| 30 | `ae719595`/`194bc42e` 2026-10-04, `Terminal/PersistentCapture.lean` | `PersistentCapture`, `horizontal_escape_at_prime` | `PersistentCapture p hE hL := ∀ M ≥ p_min e, ‖zeroTerm l M‖ ≤ ‖zeroTerm e M‖` ; `HorizontalPassage p ⊢ ∃ q premier ≥ N, ‖zeroTerm e q‖ < ‖zeroTerm l q‖` | oui | revue de l'auteur : `PersistentCapture` est une inégalité de type RH, pas une loi de persistance ; sonde EXIT=1 | non | `:33`, `:156` | ⟺RH (partout) / PROVED (évasion) |
| 31 | `d0d72420` 2026-10-04, `Terminal/DoubleRigidity.lean` | `sameHeight_satisfies_both_rigidities`, `parameter_model_twin_escapes`, `no_sameHeight_iff_riemannHypothesis` | `(∀ p, 0 < T_e → ¬ HorizontalPassage p) ↔ RH` | oui ; sonde EXIT=1 (but `False`) | **le passage de même hauteur satisfait les deux rigidités** ; modèle de paramètres | non | `:154`, `:197`, `:225` | REFUTED (comme fermeture) + ⟺RH |
| 32 | `44f94103` 2026-10-04 → `b24b099c`, `56b6581f`, `70c35dc0`, `Terminal/OnLineBetaEqPrevious.lean` | `onLine_beta_eq_previous` | origine SANS prémisse : `hJ, hE, ho : VerticalPassage o, hOn` ⊢ `β(p.l) = β(p.e)` — EXIT=1 (un but : le zéro atteint au centre) ; aujourd'hui `+ hDom : ∀ w x, 0 < x → pairAmplitude w x ≤ pairAmplitude z₁ x` | origine EXIT=1 ; HEAD compile sous `hDom` | — | non | `:489` | CONDITIONAL (`hDom` ⟹ RH, ⟺RH pour le premier zéro) |
| 33 | `0cb8cd68` 2026-10-06, `Terminal/FirstGainPremise.lean` | `collectiveGain`, `hGain`, `riemannHypothesis_of_individual_domination` | `D_n = ‖r_{n−1}‖² − ‖r_{n−1} − c_n‖²` ; `hDom ⊢ RH` ; prémisse `∀ n ≥ 1, D_n ≤ D_1` | oui | E184 : perturbations hypothétiques jamais en violation de `D'_n ≤ D_1` (la prémisse ne lit pas une sortie) | non | `:234`, `:1309` | CONDITIONAL ; raccord `hGain ⟹ hDom` MISSING |
| 34 | `8ba6b12f` 2026-10-08, même fichier §21 | `riemannHypothesis_of_upper_gain_link`, `upper_gain_link_iff_refutation` | ancre ∧ `hGainUp` ∧ `hLinkUp` ⊢ RH ; `hLinkUp ⟺ (hGainUp → aucun rang haut)` | oui | `hGainUp` impliquée par RH (`gain_upper_of_riemannHypothesis`) | non | présent | CONDITIONAL |
| 35 | `70a9a267` 2026-10-08, `FirstGainPremise.lean` §22 | `riemannHypothesis_without_premise` | `(h₁ : β(canonicalZero 1) = 1/2) : RiemannHypothesis` | **EXIT=1**, `⊢ False` au rang haut (sig. f460aa4c1435) | rien en contexte ne lit la position radiale | déplacé en TDD `5ee7914d`, retiré `cb41cc61` (audit §23) | 0 | MISSING |
| 36 | `2b09d74b` 2026-10-08, `Terminal/AnchorStructure.lean` | `anchor_of_unique_band`, `anchor_of_count_one` | `∃! w : TrueZero, T_w ≤ 15 ⊢ β(canonicalZero 1) = 1/2` ; `upperCountWithMultiplicity 15 = 1 ⊢ …` | oui | — | non | `:89` | CONDITIONAL → devenu PROVED (valeur `N(15)=1` fermée en Lean, §41 audit, `zeta_box_certificate_fifteen`) |
| 37 | `8d6ee8ac` 2026-10-09, `Terminal/CountingDeficit.lean` | `upperCount_eq_on_add_two_low`, `riemannHypothesis_of_counting`, `extension_of_riemannHypothesis` | `N(T) = N₀(T) + 2W(T)` ; `N(H) = N₀(H) → CountingExtension H → RH` ; `RH → CountingExtension H` | oui (27 thms) | — | non | présent | PROVED / CONDITIONAL (prolongement ⟺RH sous saturation) |
| 38 | `1ab93109` 2026-10-09 | `lowCount_eq_zero_of_count_step`, `first_three_canonical_onLine` | `T ≤ U`, `W(T) = 0`, `N(U) < N(T) + 2 ⊢ W(U) = 0` ; comptages `0,1,2,3` aux coupures ⟹ trois premiers ON | oui | pas `< 2` plus fort que RH (exige la simplicité : `onLine_double_breaks_count_step`) | non | `:366` | PROVED (bandes finies seulement) |
| 39 | `d4087612` 2026-10-13, `Terminal/OnRegimeInduction.lean` | `regime_probes_equivalent`, `first_off_level_has_mirror_pair`, `on_regime_induction_of_independent_invariant`, `lineDefect_invariant_iff_riemannHypothesis` | sous `hHist` (tout prédécesseur de `l` ON) : `β_l = 1/2 ↔ ΔD = 0 ↔ lowFiberCount T_l = 0` et `↔ mirror l = l` ; invariant `ΔD = 0` quantifié ⟺ RH (sous ancre) | oui (seule erreur du build : `DemonstrationChain:399`) | E211 : trois sondes hors build, `unsolved goals` | non | `:243`, `:321` | PROVED (équivalences) / ⟺RH (invariant) |
| 40 | `344a87fc` 2026-10-09 → HEAD, `Terminal/DemonstrationChain.lean` | `radial_conservation_anchored` | `h₁`, `p`, `hE`, `hV : VerticalPassage p`, `hOn`, `hHist` ⊢ `β_l = β_e` | **EXIT=1** (but `⊢ False` sous `hBelow : β_l < 1/2`, `:399`) | aucune confrontation du contexte ne ferme | — | `:395` | MISSING (seul but ouvert ; `riemannHypothesis_terminal` conditionnel à lui) |
| — | RHV2 `dba166e1` 2026-09-02, `docs/RHV2_STRATEGIE_MATHEMATIQUE.md` | « T1/T2 fermés, RH_FOUND=TRUE » | contradiction terminale M20 (OFF : `d=0` et `d>0` sur le même passage) | **jamais en Lean** (document) | réfuté `47f9f340` (2026-09-08) par Conrey 1989, Riemann–von Mangoldt et TNP : « une arête première successive par passage de zéro » incompatible avec le comptage global | `633a7add` (contradiction déclarée conditionnelle à T1/T2-REL ouverts) | non | REFUTED |
| — | RHV4 `bec991cb` 2026-09-14, maîtres | « clôture locale M9, RH_FOUND=true » | dépend de l'identité de canal M9a | **jamais en Lean** ; `PM9aMidpointIdentity` nommée dans rhv3_lean, jamais prouvée | `1388debf` : ramené à « une seule prémisse scientifique » (le contrat M9a) | — | `PM9aMidpointIdentity` (def) | CONDITIONAL (M9a non dérivée) |

## 2. Focus (1) — E116 / HorizontalExclusion / GeometricEnergyRaccord : les deux égalités manquantes

Origine `03848069` + `098662cc` (2026-09-28). `energy_balance_two_primes_false` (compilé) dit : deux zéros de positions radiales
distinctes ne peuvent avoir des termes de même norme en deux abscisses distinctes. Pour exclure un passage OFF (nécessairement nul,
donc HMR : même hauteur, `β_e < β_l`), il fallait fournir ses deux hypothèses `h1`, `h2`. Après injection de tout le contexte (grammaire,
`EV+1`, `Occ(l) = p_min(e)`, `J = 0`, spans, phases, contacts, rigidité des contacts, rapport d'amplitude, `liaison_analytic`), le
compilateur laisse exactement (sondes P3c, P6) :

```
⊢ ↑(occurrence l) ^ β_e / ‖zeroPoint e‖ = ↑(occurrence l) ^ β_l / ‖zeroPoint l‖          -- q = Occ(l) = p_min(e)
⊢ ↑(expectedMinimumPrime l) ^ β_e / ‖zeroPoint e‖ = ↑(expectedMinimumPrime l) ^ β_l / ‖zeroPoint l‖   -- q = p_min(l)
```

Pourquoi manquantes : (a) ce sont précisément les égalités que le théorème déclare **incompatibles** entre elles pour `β_e ≠ β_l`
— les dériver revient à dériver `False`, donc RH (`energyBalance_iff_riemannHypothesis`) ; (b) `psiRecoveredFromZeros` est un `tsum`
sur tous les zéros, jamais un terme isolé : aucun fait du contexte ne parle de la norme d'UN terme à UN premier ; (c) objection de
l'auteur (`e07756e3`) : les premiers `Occ(l)`, `p_min(l)` ne sont pas des rayons des Tours (seuls les contacts annulent la partie
imaginaire), la prémisse comparait des normes à des abscisses sans statut géométrique. La correction (`GeometricEnergyRaccord`)
remplace l'égalité par l'encadrement entre les deux contacts propres de la cellule (`pivotCell_amplitude_brackets`) et la
trichotomie de cellule à même hauteur (0 / ±1 cran) — théorèmes vrais pour tout zéro, qui « ne forcent et ne peuvent forcer aucune
égalité ». Le résidu a ensuite été lu comme signe (P7, `PVerticalEnergyPush`, ⟺ RH, circulaire selon l'auteur), puis comme
`H ≤ V` (`PVerticalDominatesAtRaccord`, `EnergyIdentity`), retirés au ménage `fb8b2508`. Descendants actuels :
`TowerRaccord` (transport exact `M^{β_l−β_e}‖ρ_e‖/‖ρ_l‖`, renversé à même hauteur), `LocalRaccordCaptivity`
(`sameHeight_local_budget_refuted`). Les sondes E116 ont été supprimées du dépôt en `1a61a410` (récupérables par `git show 098662cc:…`).

## 3. Focus (2) — `PNoRegimeChange` ⟺ RH

`d313bbdd` (2026-09-30) remplace `PTowerRaccordOrientation` (⟺ RH modulo `PNoLowOffZero`) par `PNoRegimeChange` (aucune jonction
V→H ni H→V). Preuve de `→ RH` : `riemannHypothesis_iff_no_regimeEntry` exige (i) aucune jonction V→H (donné directement) et
(ii) aucun départ horizontal du membre le plus bas ; (ii) suit car sans changement de régime un passage le plus bas horizontal rend tous
les passages horizontaux (`allHorizontal_of_bottom_horizontal`), donc toutes les hauteurs égales, contredit par `exists_two_heights`
(théorème, formule explicite prolongée). `← RH` : sous RH aucun passage horizontal. Aucune condition annexe (l'amorce n'est plus
nécessaire : elle est remplacée par l'existence de deux hauteurs). Statut : prémisse ⟺RH, jamais dérivée ; c'est une reformulation,
pas une réduction.

## 4. Focus (3) — résultats ayant revendiqué la persistance ON sans hypothèse ⟺RH

- **RHV2 `dba166e1`** (doc, RH_FOUND=TRUE) : réfuté `47f9f340` par l'asymptotique globale du comptage (Conrey, RvM, TNP). Jamais compilé.
- **RHV4 `bec991cb`** (doc, RH_FOUND=true) : repose sur l'identité M9a, jamais prouvée ; ramené à une prémisse (`1388debf`).
- **`RegimeCapture` `43d5fbfd`** : « captivité par le premier inconditionnelle » — vraie mais aveugle à `β` (`regime_captive_of_prime`) ;
  la capture de régime elle-même est ⟺ RH mod amorce. Fichier retiré `fb8b2508`, partie inconditionnelle restaurée `30977990`.
- **`onLine_beta_eq_previous` sans prémisse `44f94103`** : EXIT=1 (un but). Rendu compilable seulement sous `hWind` puis `hDom` (⟺RH).
- **`riemannHypothesis_without_premise` `70a9a267`** : EXIT=1, `⊢ False`. Retiré `cb41cc61`.
- **Tentatives `1a61a410`, `4828bd07`, `d282a22b`, `6450e212`, `346bade3`, `d0d72420`, `ae719595`** : chacune laisse `False` ou des buts
  ⟺RH ; réfutations compilées associées : `conservation_not_structural` (monde témoin), `regimeWitness_regime_changes`,
  `sameHeight_satisfies_both_rigidities`, `parameter_model_twin_escapes`, `renewal_not_forced_by_parameters`.
- **Aucun** commit de l'historique ne contient de terme Lean compilé de type `RiemannHypothesis` ou de loi de persistance ON sans
  hypothèse équivalente à RH.

## 5. Point A de la note E212 (fibre mixte) — vérifié sur les signatures

`regime_probes_equivalent` porte `hHist : ∀ w, PZeroMemberPrecedes w.1 p.zLaterMember → β_w = 1/2`. L'ordre `PZeroMemberPrecedes` est
lexicographique (hauteur, puis `β` : `thm_zeroMemberPrecedes_iff_height_radial_lex`). Si `l` est ON, tout membre de la fibre `T_l` avec
`β < 1/2` précède `l` (donc ON par `hHist`, contradiction) et tout membre avec `β > 1/2` a un miroir de `β < 1/2` à la même hauteur, qui
précède `l` (même contradiction). Une fibre mixte « un ON + paire miroir OFF » est donc exclue **par `hHist` et la réflexion**, pas par
une hypothèse d'unicité de fibre. L'équivalence est correcte telle que compilée ; elle ne fournit pas l'invariant (⟺RH quantifié).

## 6. Dépendances entre modules (HEAD)

Imports réels : `AnchorStructure ← CanonicalEnumeration, MirrorPairExactSum` ; `CountingDeficit ← AnchorStructure, FirstGainPremise, RayCapture`
; `FirstGainPremise ← SymmetricWinding, FirstZeroField, …` ; `SymmetricWinding ← PersistentCapture, DoubleRigidity, …` ;
`OnRegimeInduction ← LineCountingDefect, AuthenticPassageProfile` ; `DemonstrationChain ← CountingDeficit, FirstGainPremise,
OnRegimeInduction, …` ; `HorizontalExclusion`, `GeometricEnergyRaccord`, `RegimeWindow` : importés par `RHV6Fresh.lean`, **non** utilisés
par la chaîne.

| Flèche | Contenu | Statut |
|---|---|---|
| AnchorStructure → DemonstrationChain | `anchor_of_count_one` + `N(15)=1` (rectangles de ζ en Lean) ⟹ premier zéro ON | proved |
| CountingDeficit → DemonstrationChain | `N = N₀ + 2W`, pas de comptage, trois premiers ON | proved (bandes finies) |
| CountingDeficit (prolongement) → RH | `riemannHypothesis_of_counting` | conditional (`CountingExtension` ⟺RH sous saturation) |
| SymmetricWinding → conservation | enroulement symétrique / entier ⟺ `β_l = 1/2` | ⟺RH (sur tout passage) ; antécédent missing |
| RegimeWindow → conservation | charge impaire, paire miroir paire en `d`, aveugle au 1er ordre | refuted comme mécanisme (aucune contradiction) ; observed (E158) |
| FirstGainPremise → RH | `hDom ⟹ RH` ; `hGain ⟹ hDom` | conditional ; raccord missing |
| HorizontalExclusion → RH | `PEnergyBalanceAtRaccords`, HME | ⟺RH (retirés) ; deux égalités missing |
| GeometricEnergyRaccord → HorizontalExclusion | encadrement par contacts, trichotomie de cellule | proved, ne ferme rien |
| OnRegimeInduction → DemonstrationChain | sondes équivalentes sous `hHist`, schéma d'induction | proved (équivalences) ; invariant ⟺RH |
| DemonstrationChain → RH | `radial_conservation_anchored` (`:399`, `⊢ False` sous `β_l < 1/2`) | missing |

## 7. Potentiel de réemploi

Réutilisables tels quels (présents, inconditionnels) : `energy_balance_two_primes_false`, `pivotCell_amplitude_brackets`,
`sameHeight_pivotCoordinate_dichotomy`, `passage_energy_sign_dichotomy`, `junction_vertical_vertical`, `whole_tower_inside_iff`,
`inside_iff_support`, `regime_captive_of_prime`, `horizontal_escape_at_prime`, `log_charge_eq`, `mirrorPairTerm_even`,
`upperCount_eq_on_add_two_low`, `lowCount_eq_zero_of_count_step`, `regime_probes_equivalent`, `first_off_level_has_mirror_pair`.
À ne pas réintroduire : toutes les `P…` retirées (chacune ⟺RH, éventuellement modulo amorce) et les égalités E116 (équivalentes à `False`
sous HMR). Aucun résultat historique ne fournit l'invariant indépendant exigé par le critère de découverte de la note E212.
