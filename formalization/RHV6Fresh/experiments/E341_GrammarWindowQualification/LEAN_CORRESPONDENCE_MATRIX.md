# E341 — Matrice de correspondance Lean (audit des énoncés compilés)

Date : 2026-10-18. Base : `formalization/RHV6Fresh/RHV6Fresh/` (chemins ci-dessous relatifs à ce répertoire).
Méthode : chaque nom a été cherché par `grep -rnE "^(theorem|lemma|def|structure) NOM"` puis l'énoncé (binders et
conclusion) a été lu dans la source. Aucun fichier Lean modifié, aucun `lake build` lancé. Les numéros de ligne sont ceux
de l'arbre au commit `8238f267`.

Légende « Nature » :
- IDENTITÉ : égalité ou réécriture exacte, vraie pour tout objet du type.
- CONSÉQUENCE INDÉPENDANTE : vraie pour toute position radiale, sans RH, et qui n'est pas une simple réécriture.
- CARACTÉRISATION de β = 1/2 : équivalence (ou implication) dont un côté est `β = 1/2` pour un zéro donné.
- ÉQUIVALENCE À RH : `… ↔ RiemannHypothesis`.
- CONDITIONNEL : conclusion sous une hypothèse nommée non dérivée.
- CERTIFICAT FINI : valeur de comptage démontrée dans Lean.

Usage dans E341 : « prémisse indépendante » signifie utilisable comme fait acquis sur ζ sans supposer ce qu'on veut
démontrer (la conservation radiale ou RH) et sans supposer l'arrivée ON.

Objets de référence (définitions lues) :
- `zeroTerm z q = q^ρ/ρ` (`Terminal/ExplicitFormulaLink.lean:67`) : terme BRUT du canal ψ, module `q^β/‖ρ‖`.
- `firstField z₁ x = ‖zeroTerm z₁ x‖`, `InsideField z₁ w := ∀ x ≥ 1, ‖zeroTerm w x‖ ≤ firstField z₁ x` (`Terminal/FirstZeroField.lean:38,41`).
- `pairAmplitude z x = 2 x^{β−1/2}/√(β²+T²)` (`Terminal/FirstGainPremise.lean:165`) : module normalisé par `√x`, coefficient `1/‖ρ‖` inclus.
- `countingModulationDensity z t = −2 t^{β−1} cos(T log t)/log t` (`Terminal/BackgroundModulation.lean:32`) : densité du canal de comptage, SANS facteur `1/ρ`.
- `cellModulation z a b = ∫_a^b countingModulationDensity z` (`Terminal/BackgroundModulation.lean:43`) : contribution SIGNÉE intégrée sur un écart.
- `nontrivialZeroResidueTerm x ρ = −m x^ρ/(ρ(ρ+1))` : terme LISSÉ ; `SpectralRepresentation` (`Terminal/SpectralUniqueness.lean:372`) : famille de points injective, `Re ≤ 1`, localement finie, poids `/(ρ(ρ+1))` absolument sommables, champ `represents : ∀ x > 1, Σ' weight·Perron.f x point = Σ' ρ, nontrivialZeroResidueTerm x ρ` (canal LISSÉ, famille infinie complète).
- `PrimeSignalRepresentation` (`Terminal/GeneratedFrequency.lean:77`) : mêmes champs, `reproduces : … = smoothedRemainder x`.

---

## 1. Unicité spectrale — `Terminal/SpectralUniqueness.lean` (+ `SpectralIdentity.lean`)

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| Unicité de la décomposition en profils, somme infinie | SpectralUniqueness.lean:130 | `cpow_series_fibre_sum_zero` | Séries `Σ' a_i x^{s_i}` (profils purs, aucune famille de zéros) | `(s a : ι → ℂ) (hre : ∀ i, (s i).re ≤ 1) (hfin : ∀ R, {i ∣ ‖s i‖ ≤ R}.Finite) (ha : Summable ‖a i‖) (h : ∀ x > 1, Σ' a_i x^{s_i} = 0) (p : ℂ)` | CONSÉQUENCE INDÉPENDANTE (lemme analytique : Mellin + lecture du pôle) | Oui comme lemme d'unicité ; ne fixe aucun exposant ; exige l'égalité sur tout `x > 1` et la famille entière. |
| Indépendance de profils en nombre fini | SpectralIdentity.lean:81 (PAS SpectralUniqueness) | `cpow_finite_independent` | Combinaison finie `Σ_{s∈S} c_s x^s` | `(S : Finset ℂ) (c : ℂ → ℂ) (h : ∀ x > 1, Σ c_s x^s = 0)` | CONSÉQUENCE INDÉPENDANTE | Oui ; ne parle que de combinaisons finies identiquement nulles sur `x > 1`. |
| Tout zéro figure avec sa multiplicité | SpectralUniqueness.lean:461 | `contains_member` | Points/poids d'une `SpectralRepresentation` (canal lissé) | `variable (Rep : SpectralRepresentation ι)` ; `(ρ : ExplicitIndex)` | CONSÉQUENCE INDÉPENDANTE (unicité appliquée) | Oui ; porte sur une représentation COMPLÈTE exacte, aucune position radiale fixée. |
| Aucun intrus | SpectralUniqueness.lean:483 | `no_intruder` | Poids d'un point non-zéro | `Rep` ; `(i : ι) (hi : ¬ IsNontrivialZetaZero (Rep.point i))` | CONSÉQUENCE INDÉPENDANTE | Oui ; exclut un point qui n'est pas un zéro, pas un zéro OFF authentique. |
| Identité (β, T, m) retrouvée | SpectralUniqueness.lean:494 | `recovers_member` | `(Re, Im, poids)` du point | `Rep` ; `(z : TrueZero)` | CONSÉQUENCE INDÉPENDANTE (identifiabilité) | Oui comme identifiabilité ; « retrouve β » ≠ « fixe β = 1/2 ». |
| RH ⟺ représentation sur la ligne | SpectralUniqueness.lean:522 | `riemannHypothesis_iff_onLine_representation` | Existence d'une `SpectralRepresentation` de poids non nuls en `Re = 1/2` | aucune | ÉQUIVALENCE À RH | Non (force de RH). |

## 2. Exclusion d'insertion — `Terminal/InsertionExclusion.lean`

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| Insertion de deux contributions de somme ≠ 0 ne reconstruit pas | InsertionExclusion.lean:99 | `insertTwo_not_reconstruct` | Limite des sommes partielles dans un espace préhilbertien `V` | `{c : ℕ → V} {R : V} (hRep : Σ_{j<N} c(j+1) → R) {p} (hp : 1 ≤ p) {d₁ d₂ : V} (hΔ : d₁ + d₂ ≠ 0)` | CONSÉQUENCE INDÉPENDANTE (unicité de la limite) | Oui pour exclure une INSERTION dans une famille complète ; ne dit rien d'un membre OFF authentique. |
| Même exclusion pour deux contributions ON | InsertionExclusion.lean:184 | `insertTwo_not_reconstruct_onLine_pair` | Canal lissé normalisé en une abscisse `x` | `{x} (hx : 1 < x) {p} (hp : 1 ≤ p) (z₁ z₂ : TrueZero) (_h₁ : β₁ = 1/2) (_h₂ : β₂ = 1/2) (hΔ : c̃(z₁,x) + c̃(z₂,x) ≠ 0)` | CONSÉQUENCE INDÉPENDANTE (témoin d'aveuglement radial) | Oui comme contrôle : l'exclusion est AVEUGLE à β (les hypothèses ON sont inutilisées, préfixe `_`). |
| Non-annulation d'un groupe fini de profils | InsertionExclusion.lean:245 | `grouped_profiles_not_identically_zero` | `Σ_i w_i·2 Re(κ_i x^{ρ_i})` | `(ρ : ι → ℂ) [Fintype ι] (hinj) (hre : Re ≤ 1) (him : 0 < Im) (κ) (hκ : κ_i ≠ 0) (w : ι → ℝ) (i₀) (hw : w i₀ ≠ 0)` | CONSÉQUENCE INDÉPENDANTE | Oui ; existence d'UN `x > 1` où la somme ≠ 0, sans borne quantitative. |
| Aucune représentation ne porte un intrus | InsertionExclusion.lean:434 | `no_representation_carries_intruder` | `SpectralRepresentation` | `{ρ : ℂ} (hρ : ¬ IsNontrivialZetaZero ρ)` | CONSÉQUENCE INDÉPENDANTE | Oui ; même portée que `no_intruder`. |
| Poids authentique rigide | InsertionExclusion.lean:441 | `authentic_weight_rigid` | Poids `−m` d'un vrai zéro | `(Rep : SpectralRepresentation ι) (z : TrueZero)` | CONSÉQUENCE INDÉPENDANTE | Oui ; fixe la multiplicité, pas la position. |

## 3. Verrou du couple — `Terminal/CoupleLock.lean`

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| Même espacement ⟹ même hauteur | CoupleLock.lean:55 | `frequency_of_spacing` | `log C_1 − log C_0` (contacts `contactMinusAt`) de deux vrais zéros | `(z w : TrueZero) (h : espacements égaux)` | CONSÉQUENCE INDÉPENDANTE (identité sur paramètres) | Oui, mais sur deux zéros DONNÉS ; lit `T`. |
| Espacement + rencontre commune ⟹ même (T, β) | CoupleLock.lean:148 | `couple_locked` | Contacts `C_0, C_1` | `(z w) (hS : espacements égaux) (hP : contactMinusAt w 0 = contactMinusAt z 0)` | CONSÉQUENCE INDÉPENDANTE (identifiabilité) | Oui ; l'égalité des contacts est en hypothèse : elle n'est pas fournie par les premiers. |
| Espacement + besoin constant ⟹ ligne | CoupleLock.lean:168 | `no_diagonal_solution` | `pairAmplitude` aux deux premiers contacts | `(z w) (hS) (hN : pairAmplitude w C_1(w) = pairAmplitude w C_0(w))` | CARACTÉRISATION de β = 1/2 (hN ⟺ ligne) | Non : `hN` est la conclusion déguisée. |
| Loi « besoin égal à deux rencontres » ⟺ RH | CoupleLock.lean:187 | `meeting_need_law_iff_riemannHypothesis` | `pairAmplitude` aux contacts, pour tout zéro | aucune | ÉQUIVALENCE À RH | Non. |

## 4. Synchronisation à amplitude stable — `Terminal/AmplitudeStableSynchronization.lean`

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| Contrat ⟺ même β | AmplitudeStableSynchronization.lean:59 | `amplitudeStableSync_iff` | `‖memberDensity‖ = ‖x^{ρ−1}‖` des deux membres d'un passage | `(p : TZeroPassage)` | CARACTÉRISATION (même partie réelle ; = β_l = 1/2 si départ ON) | Non comme prémisse : c'est le but. |
| Loi quantifiée ⟺ RH | AmplitudeStableSynchronization.lean:110 | `amplitudeStable_law_iff_riemannHypothesis` | idem sur tout passage vertical depuis ON | `(h₁ : β(canonicalZero 1) = 1/2)` | ÉQUIVALENCE À RH (sous l'ancre, démontrée ailleurs) | Non. |
| Aucun remplacement ne reconstruit | AmplitudeStableSynchronization.lean:177 | `replacement_not_reconstruct` | Canal lissé normalisé, famille complète avec un point remplacé | `{ρ ρ'} (hne : ρ' ≠ ρ) (hre, hre' : Re ≤ 1) (him, him' : 0 < Im) {m} (hm : 0 < m) {p} (hp : 1 ≤ p)` | CONSÉQUENCE INDÉPENDANTE | Oui pour exclure un REMPLACEMENT ; ne localise pas le vrai zéro. |
| La famille authentique reconstruit pour toute position | AmplitudeStableSynchronization.lean:218 | `authentic_family_reconstructs_any_radial` | `smoothedRemainder = Σ' terme lissé` ∧ trichotomie | `(p : TZeroPassage) {x} (hx : 1 < x)` | IDENTITÉ (réécriture + trichotomie triviale) | Oui comme rappel de portée : la représentation ne mentionne aucune position. |

## 5. Besoin constant — `Terminal/ConstantAmplitudeNeed.lean`

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| Définition | ConstantAmplitudeNeed.lean:42 | `ConstantNeed` (def) | `pairAmplitude z x = pairAmplitude z y`, `x, y ≥ 1` | — | définition | — |
| Besoin constant ⟺ ligne | ConstantAmplitudeNeed.lean:72 | `constantNeed_iff_onLine` | `pairAmplitude` | `(z : TrueZero)` | CARACTÉRISATION de β = 1/2 | Non. |
| Besoin égal en x = 1, 2 ⟹ ligne | ConstantAmplitudeNeed.lean:51 | `onLine_of_need_eq_one_two` | `pairAmplitude z 1 = pairAmplitude z 2` | `(z) (h)` | CARACTÉRISATION | Non. |
| Contacts consécutifs : besoin égal ⟺ ligne | ConstantAmplitudeNeed.lean:77 | `constantNeed_meeting_points` | `pairAmplitude` en `C_k, C_{k+1}` | `(z) (k : ℤ)` | CARACTÉRISATION | Non. |
| Rapport des besoins `e^{(β−1/2)π/T}` | ConstantAmplitudeNeed.lean:88 | `need_ratio_meeting_points` | rapport `pairAmplitude` | `(z) (k)` | IDENTITÉ | Oui (identité de lecture). |
| Entre deux besoins constants seule la fréquence change | ConstantAmplitudeNeed.lean:98 | `frequency_only_between_constant_needs` | pas, `pairAmplitude` | `(hz : ConstantNeed z) (hw : ConstantNeed w) (hT : T_z < T_w)` | CONDITIONNEL (à `ConstantNeed` des deux, i.e. ON) | Non pour un zéro dont on veut établir la position. |
| Fermeture par deux rencontres | ConstantAmplitudeNeed.lean:120 | `constantNeed_closes` | `pairAmplitude w` | `(hDecr : décroissance stricte) (hTwo : ∃ x<y, A(x) ≤ A(y))` | CONSÉQUENCE triviale (contradiction directe de deux hypothèses) | Non : `hTwo` est la contrainte manquante. |
| Loi ⟺ RH | ConstantAmplitudeNeed.lean:129 / :140 | `constantNeed_law_iff_riemannHypothesis`, `constantNeed_history_law_iff_riemannHypothesis` | `ConstantNeed` pour tout zéro / sur tout passage d'historique ON | aucune / `(h₁ : ancre)` | ÉQUIVALENCE À RH | Non. |

## 6. Fréquence engendrée — `Terminal/GeneratedFrequency.lean`

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| Fréquence côté premiers ⟺ zéro à cette hauteur | GeneratedFrequency.lean:325 | `arithmeticFrequency_iff` | `ArithmeticFrequency T` (toute `PrimeSignalRepresentation` porte un poids ≠ 0 à `|Im| = T`) vs `∃ z, T_z = T` | `(T : ℝ)` | CONSÉQUENCE INDÉPENDANTE (unicité) | Oui : identifie les fréquences ; aucun exposant fixé. |
| Rencontre arithmétique à la ligne ⟺ rencontre de ligne | GeneratedFrequency.lean:347 | `arithmeticMeeting_iff_meetingOnLine` | `meetingOf` vs `lineContact T 0` | `(T)` | CARACTÉRISATION (`MeetingOnLine T` ⟺ fibre ON, `meetingOnLine_iff_fiber_onLine`) | Non : un côté est la propriété cherchée. |
| Loi quantifiée ⟺ RH | GeneratedFrequency.lean:384 | `arithmeticMeeting_law_iff_riemannHypothesis` | idem pour tout `T` | aucune | ÉQUIVALENCE À RH | Non. |
| Contribution imposée unique | GeneratedFrequency.lean:910 | `imposed_contribution_unique` | Canal lissé normalisé, remplacement du point de `z` | `(z) {ρ'} (hne : ρ' ≠ ρ_z) (hre' : Re ρ' ≤ 1) (him' : 0 < Im ρ') {p} (hp : 1 ≤ p)` | CONSÉQUENCE INDÉPENDANTE (instance de `replacement_not_reconstruct`) | Oui : présence/unicité ; la VALEUR β n'est pas fixée. |
| Dérive par écart `e^{β L_r}` / `e^{(β−1/2)L_r}` | GeneratedFrequency.lean:954 | `imposed_contribution_drift` | `‖R − othersSum‖` (= module du terme lissé de `z`) et `pairAmplitude` entre `p_r` et `p_{r+1}` | `(z : TrueZero) (r : ℕ)` | IDENTITÉ (toute position radiale) | Oui comme identité ; muette sur β. |
| Compensation de la rencontre du départ réalisable | GeneratedFrequency.lean:757 | `meeting_compensation_realizable` | `meetingOf ⟨β, T'⟩` (fonction d'un point du plan, aucun zéro) | `{T T'} (hT : 0 < T) (hTT' : T < T') (hsmall : T'·arctan(2T)/T < π/2)` | CONSÉQUENCE INDÉPENDANTE (existence d'un β < 1/2) | Oui comme contre-modèle : conserver la rencontre du départ n'interdit pas β < 1/2. |

## 7. Ancre et trois arrivées — `Terminal/FirstArrivalsAnchor.lean` (tous les théorèmes)

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| N(15) = 1 | FirstArrivalsAnchor.lean:52 | `arrivals_count_fifteen` | `upperCountWithMultiplicity 15` | aucune | CERTIFICAT FINI | Oui. |
| N(22) = 2 | FirstArrivalsAnchor.lean:59 | `arrivals_count_twentytwo` | `upperCountWithMultiplicity 22` | aucune | CERTIFICAT FINI | Oui. |
| N(28) = 3 | FirstArrivalsAnchor.lean:67 | `arrivals_count_twentyeight` | `upperCountWithMultiplicity 28` | aucune | CERTIFICAT FINI | Oui. |
| Trois arrivées : bandes, ordre, ON, miroir annulé, tout zéro ≤ 28 ON | FirstArrivalsAnchor.lean:85 | `three_arrivals_certified` | hauteurs, `rZeroRadialPosition`, `mirrorMember` | aucune | CERTIFICAT FINI | Oui (borne de hauteur 28 seulement). |
| Régime initial `T₁<T₂<T₃`, `d = 0`, rigidité individuelle | FirstArrivalsAnchor.lean:108 | `initial_regime` | paramètres + `IndividualAmplitudeRigidity` (⟺ β = 1/2) | aucune | CERTIFICAT FINI | Oui pour les trois premiers zéros seulement. |
| Modes normalisés = `cos(T_j u)` | FirstArrivalsAnchor.lean:120 | `initial_normalized_modes` | densité de comptage × facteur `−u e^{−u/2}/2` | `{j} (hj : j < 3) {u} (hu : 0 < u)` | IDENTITÉ appliquée à des zéros certifiés ON | Oui. |
| Entrées de la matrice initiale ≤ enveloppe de ligne | FirstArrivalsAnchor.lean:133 | `initial_gap_entries_le` | `|cellModulation|` (comptage, signé intégré) ≤ `2 a^{−1/2} ∫_a^b dt/log t` | `{j} (hj : j < 3) {a b} (ha : 1 < a) (hab : a ≤ b)` | CONSÉQUENCE (borne d'enveloppe, β = 1/2 certifié) | Oui ; borne supérieure, pas une valeur. |
| Matrice ne lit pas la position radiale d'une arrivée | FirstArrivalsAnchor.lean:142 | `next_arrival_matrix_any_radial` | `gapComplement` avec/sans `z` | `[DecidableEq TrueZero] (s) (z) (hz : z ∉ s) (C F a b)` | IDENTITÉ (toute position radiale) | Oui comme rappel de portée. |
| Régime initial non transmis structurellement | FirstArrivalsAnchor.lean:152 | `initial_regime_not_structurally_transmitted` | zéros de `regimeWitness` | aucune | CONSÉQUENCE INDÉPENDANTE (contre-modèle structurel) | Oui comme contre-modèle (une loi doit lire les poids exacts). |
| Profil d'une première rupture hypothétique | FirstArrivalsAnchor.lean:173 | `first_rupture_profile` | hauteur > 28, `N ≥ 5`, déficit ≥ 2, `|cellModulation w|` ≤ enveloppe `2a^{β−1}Δli` ≤ enveloppe de ligne | `(w : TrueZero) (hβ : β_w < 1/2)` | CONDITIONNEL (à un zéro bas supposé) | Oui comme profil ; l'inégalité porte sur les ENVELOPPES, pas sur les contributions. |
| Interdire toute arrivée basse ⟺ RH | FirstArrivalsAnchor.lean:190 | `first_rupture_forbidden_iff` | `∀ w, ¬ β_w < 1/2` | aucune | ÉQUIVALENCE À RH | Non. |
| Exclu sur le champ complet / non exclu par la famille authentique | FirstArrivalsAnchor.lean:216 | `rupture_finite_vs_global` | (i) remplacement dans le canal lissé ; (ii) identité de représentation + trichotomie | binders de `replacement_not_reconstruct` + `(p : TZeroPassage) {x} (hx : 1 < x)` | CONSÉQUENCE INDÉPENDANTE (i) + IDENTITÉ (ii) | Oui ; (i) ne s'applique pas à un membre authentique. |

## 8. Matrice locale–globale — `Terminal/LocalGlobalGapMatrix.lean`

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| Atome normalisé signé `−½Λ(n)/√n` | LocalGlobalGapMatrix.lean:55 | `normalized_atom_signed` | `countingWeight n · normalizationFactor n` | `(n : ℕ)` | IDENTITÉ | Oui. |
| Appariement des modes normalisés | LocalGlobalGapMatrix.lean:154 | `normalized_modes_pairing` | `∫ g·Σ densité·φ = Σ ∫ e^{(β−1/2)u} cos(Tu) φ(e^u)` | `(s : Finset TrueZero) {φ} {a b} (ha : 1 < a) (hab : a ≤ b) (hφ : ContinuousOn φ [a,b])` | IDENTITÉ (famille finie, toute β) | Oui. |
| Identité de matrice `D_n = S + R` sur un écart premier | LocalGlobalGapMatrix.lean:180 | `gap_matrix_identity` | comptage : `1 + Σ internes − ΔF = Σ cellModulation + gapComplement` | `(s) {F} (Fb) {p q} (hp hq : Prime) (hpq : p < q) (hF : primitives de e^w/w)` | IDENTITÉ (complément = définition par différence) | Oui ; ne contraint rien. |
| Transitions = télescopage | LocalGlobalGapMatrix.lean:232 | `transitions_no_constraint_beyond_telescoping` | identité de matrice sur fenêtre de nœuds | `(s F Fb) (x : ℕ → ℝ) (m) (h1 : 1 < x 0) (hmono) (hgap : identité sur chaque écart)` | IDENTITÉ (conséquence linéaire) | Oui comme preuve d'absence de contrainte de fenêtre. |
| Repliement | LocalGlobalGapMatrix.lean:250 | `alias_mode_samples` | modes complexes sur grille uniforme | `(d T u₀ h) (hh : h ≠ 0) (k j : ℤ)` | IDENTITÉ | Oui (limite de résolution). |
| Résolution d'un écart | LocalGlobalGapMatrix.lean:270 | `resolution_of_gap_bound` | `T log(q/p) < π` | `{T p q} (hp : 0 < p) (hpq : p < q) (hT : 0 ≤ T) (hTr : T < πp/(q−p))` | CONSÉQUENCE INDÉPENDANTE (inégalité élémentaire) | Oui. |
| Moins d'un demi-tour | LocalGlobalGapMatrix.lean:283 | `halfTurns_lt_one_of_gap_bound` | `halfTurnsOnGap T p q < 1` | idem | CONSÉQUENCE INDÉPENDANTE | Oui. |
| Brut → densité de comptage | LocalGlobalGapMatrix.lean:315 | `raw_to_counting_density` | `d/dx pairContribution = countingModulationDensity · log x` | `(z) {x} (hx : 1 < x)` | IDENTITÉ | Oui ; relie le canal brut (avec `1/ρ`) à la densité J (sans `1/ρ`). |

## 9. Domination du premier zéro et objets associés

### 9a. `Terminal/FirstZeroField.lean`

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| Zéro ON plus haut dans le champ d'un ON | FirstZeroField.lean:48 | `inside_field_of_onLine` | `‖zeroTerm w x‖ ≤ ‖zeroTerm z₁ x‖`, `x ≥ 1` | `{z₁ w} (h₁ : β₁ = 1/2) (hw : β_w = 1/2) (hT : T₁ ≤ T_w)` | CONDITIONNEL (aux deux zéros ON) — conséquence de paramètres | Oui seulement entre zéros déjà ON. |
| Champ jamais dépassé ⟹ RH | FirstZeroField.lean:111 | `riemannHypothesis_of_first_field` | `InsideField z₁ w` pour tout `w` | `{z₁} (h₁ : β₁ = 1/2) (hField : ∀ w, InsideField z₁ w)` | CONDITIONNEL (hField ⟺ RH) | Non. |
| Pour le premier zéro ON, champ ⟺ RH | FirstZeroField.lean:120 | `first_field_iff_riemannHypothesis` | idem | `{z₁} (hFirst : sUpperZerosBelow z₁ = ∅) (h₁ : β₁ = 1/2)` | ÉQUIVALENCE À RH | Non. |

### 9b. `Terminal/FirstTowerHorizon.lean` (E166)

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| Comparer deux Tours ⟺ paramètres | FirstTowerHorizon.lean:53 | `tower_le_iff_parameters` | `‖zeroTerm w x‖ ≤ ‖zeroTerm z x‖ ⟺ x^{β_w−β_z}‖ρ_z‖ ≤ ‖ρ_w‖` | `(z w) {x} (hx : 0 < x)` | IDENTITÉ (réécriture des modules) | Oui ; muette sur la valeur de β. |
| Sur la ligne, ordre des énergies = ordre des hauteurs | FirstTowerHorizon.lean:85 | `onLine_energy_order_iff_height` | `‖zeroTerm‖` | `{z w} (hz : β_z = 1/2) (hw : β_w = 1/2) {x} (hx : 0 < x)` | CONDITIONNEL (deux zéros ON) | Oui entre zéros ON seulement. |
| Horizon garanti par la hauteur | FirstTowerHorizon.lean:124 | `tower_inside_of_height` | `‖zeroTerm w x‖ ≤ firstField z₁ x` | `{z₁ w} (h₁ : β₁ = 1/2) {x} (hx : 1 ≤ x) (hH : √x‖ρ₁‖ ≤ T_w)` | CONSÉQUENCE INDÉPENDANTE de β_w (pire cas β_w < 1), sous l'ancre | Oui, mais horizon fini en `x` (`x ≤ (T_w/‖ρ₁‖)²`). |
| Membre bas prisonnier (x ≥ 1) | FirstTowerHorizon.lean:145 | `lower_member_prisoner` | `InsideField z₁ w` | `{z₁ w} (h₁ : β₁ = 1/2) (hβ : β_w ≤ 1/2) (hρ : ‖ρ₁‖ ≤ ‖ρ_w‖)` | CONDITIONNEL (β_w ≤ 1/2 et support) | Oui comme fait : un membre BAS est dans le champ ; ne l'exclut donc pas. |
| Évasion du membre haut | FirstTowerHorizon.lean:163 | `upper_member_escapes_iff` | `firstField z₁ x < ‖zeroTerm w x‖ ⟺ ‖ρ_w‖/‖ρ₁‖ < x^δ` | `{z₁ w} (h₁) {δ} (hw : β_w = 1/2 + δ) {x} (hx : 0 < x)` | IDENTITÉ (réécriture) | Oui comme identité. |

### 9c. `Terminal/GlobalGapSignature.lean` (E218)

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| Hiérarchie des Tours ON | GlobalGapSignature.lean:207 | `onLine_amplitude_hierarchy` | `‖zeroTerm w x‖ < ‖zeroTerm z x‖`, rapport constant `‖ρ_z‖/‖ρ_w‖ < 1` | `{z w} (hz : β_z = 1/2) (hw : β_w = 1/2) (hT : T_z < T_w)` | CONDITIONNEL (deux zéros ON) | Oui entre zéros ON ; voir section « portée exacte ». |
| Compatibilité avec tous les écarts vide | GlobalGapSignature.lean:118 | `gap_signature_constraint_vacuous` | `signatureGap s a b = (b^s − a^s)/s` : non nul, enveloppe, télescopage | `{s : ℂ} (hs : 0 < Re s) (q : ℕ → ℝ) (hq0 : 0 < q 0) (hq : StrictMono q)` | CONSÉQUENCE INDÉPENDANTE (toute partie réelle > 0) | Oui comme contre-preuve : participer à tous les écarts ne contraint pas β. |
| Membre bas sous une Tour ON au-delà d'un seuil | GlobalGapSignature.lean:177 | `lower_member_below_iff` | `‖zeroTerm w x‖ ≤ ‖zeroTerm z x‖ ⟺ ‖ρ_z‖/‖ρ_w‖ ≤ x^δ` | `{z w} (hz : β_z = 1/2) {δ} (hw : β_w = 1/2 − δ) {x} (hx : 0 < x)` | IDENTITÉ (réécriture, z ON) | Oui. |
| Profil de croisement d'une paire miroir | GlobalGapSignature.lean:199 | `mirror_pair_crossing_profile` | membres `1/2 ± δ` contre une Tour ON | `{z w w'} (hz) {δ} (hδ : 0 < δ) (hw : β_w = 1/2+δ) (hw' : β_{w'} = 1/2−δ) {x} (hx : 0 < x)` | IDENTITÉ (réécriture) | Oui ; décrit, n'exclut rien. |

### 9d. `Terminal/RemainderRepresentation.lean` (items E170)

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| Reste lissé = Σ' termes lissés | RemainderRepresentation.lean:77 | `smoothedRemainder_eq_tsum_residueTerm` | `smoothedRemainder x = Σ' −m x^ρ/(ρ(ρ+1))` | `{x} (hx : 1 < x)` | IDENTITÉ (formule explicite lissée, démontrée) | Oui : c'est la seule entrée propre à ζ dans le canal lissé. |
| Reste = précédents + suivants | RemainderRepresentation.lean:216 | `remainder_eq_preceding_add_following` | `smoothedRemainder = precedingSum H + followingSum H` | `(H) {x} (hx : 1 < x)` | IDENTITÉ | Oui ; aucune borne. |
| Suivants sous `C√x` ⟺ suivants ≤ 1/2 | RemainderRepresentation.lean:202 | `followingSum_sqrt_iff_following_le_half` | `‖followingSum H x‖ ≤ C x^{1/2}` ⟺ `Re σ ≤ 1/2` au-dessus de `H` | `(H : ℝ)` | CARACTÉRISATION (forme locale de RH au-dessus de H) | Non. |

### 9e. `Terminal/PrimeGapLedger.lean`

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| Définition de l'enveloppe | PrimeGapLedger.lean:41 | `gapCountingEnvelope` (def) | `2 p_n^{β−1} g_n / log p_n` | — | définition | — |
| Contribution ≤ `2p^{β−1}Δli` | PrimeGapLedger.lean:47 | `gap_modulation_le_background` | `|cellModulation z p_n p_{n+1}|` | `(z) (n)` | CONSÉQUENCE INDÉPENDANTE (borne supérieure, toute β) | Oui (majoration seulement). |
| Contribution ≤ enveloppe | PrimeGapLedger.lean:55 | `gap_modulation_le_envelope` | idem ≤ `gapCountingEnvelope z n` | `(z) (n)` | CONSÉQUENCE INDÉPENDANTE | Oui (majoration). |
| Enveloppe lue par la grammaire | PrimeGapLedger.lean:67 | `gapCountingEnvelope_grammar` | `g_n = 6 m_n + a_n` | `(z) (n)` | IDENTITÉ | Oui. |
| Plancher grammatical de l'enveloppe | PrimeGapLedger.lean:77 | `gapCountingEnvelope_ge_classFloor` | enveloppe ≥ `2p^{β−1}·plancher(a_n)/log p` | `(z) (n) (h3 : 3 < p_n)` | CONSÉQUENCE INDÉPENDANTE | Oui ; minore l'ENVELOPPE, pas la contribution. |
| Sous la ligne, enveloppe ≤ celle de la ligne | PrimeGapLedger.lean:90 | `gap_envelope_le_onLine_of_low` | `gapCountingEnvelope z n ≤ 2 p^{−1/2} g/log p` | `(z) (n) (hlow : β ≤ 1/2)` | CONDITIONNEL (à β ≤ 1/2) | Oui ; un membre bas a une enveloppe plus faible, ce qui ne contredit rien. |
| Enveloppe indépendante de la hauteur | PrimeGapLedger.lean:106 | `gapCountingEnvelope_eq_of_radial` | `gapCountingEnvelope z n = gapCountingEnvelope w n` | `{z w} (h : β_z = β_w) (n)` | IDENTITÉ | Oui : tous les zéros ON ont la même enveloppe de comptage sur un écart. |
| Registre de l'écart (passé / fibre / futur) | PrimeGapLedger.lean:115 | `prime_gap_ledger` | incréments de `smoothedRemainder`, `precedingSum`, `nextFiberSum`, `followingSum` | `(He Hl) (n)` | IDENTITÉ | Oui. |
| Bornes acquises du registre (exposant 1) | PrimeGapLedger.lean:131 | `prime_gap_ledger_bounds` | `≤ budget·(p_n + p_{n+1})` | `(He Hl) (n)` | CONSÉQUENCE INDÉPENDANTE | Oui ; exposant 1, non discriminant. |
| Télescopage sur fenêtre | PrimeGapLedger.lean:142 | `prime_gap_ledger_window` | somme des incréments de fibre | `(He Hl) (n m)` | IDENTITÉ | Oui. |
| Déficit `π − li₂` encadré | PrimeGapLedger.lean:152 | `countingDeficit_gap_bounds` | `1 − g/log p_n ≤ Δ ≤ 1 − g/log p_{n+1}` | `(n)` | CONSÉQUENCE INDÉPENDANTE (premiers seuls) | Oui. |
| Registre complet | PrimeGapLedger.lean:164 | `prime_gap_full_ledger` | conjonction des précédents | `(z) (He Hl) (n)` | IDENTITÉ + majorations | Oui. |

### 9f. `Terminal/CountingFieldArchitecture.lean` (sélection)

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| Densité = mode pondéré | CountingFieldArchitecture.lean:94 | `countingDensity_eq_weightedMode` | `countingModulationDensity = −2/(√x log x)·e^{(β−1/2)log x} cos(T log x)` | `(z) {x} (hx : 1 < x)` | IDENTITÉ | Oui. |
| Majoration de la densité | CountingFieldArchitecture.lean:103 | `countingDensity_abs_le` | `|densité| ≤ 2x^{β−1}/log x` | `(z) {x} (hx : 1 < x)` | CONSÉQUENCE INDÉPENDANTE | Oui (majoration). |
| Majoration collective (triangle) | CountingFieldArchitecture.lean:126 | `collectiveDensity_abs_le` | `|Σ densités| ≤ Σ 2x^{β−1}/log x` | `(s : Finset) {x} (hx : 1 < x)` | CONSÉQUENCE INDÉPENDANTE | Oui ; pas de contrôle des compensations. |
| Complément discontinu en un saut | CountingFieldArchitecture.lean:268 | `complement_discontinuous_of_jump` | `gapComplement` en `p` | `(s) {F C p} (hp : 1 < p) (hF) (hC : ¬ ContinuousAt C p)` | CONSÉQUENCE INDÉPENDANTE | Oui : aucune somme finie ne porte un saut. |
| Formule explicite de comptage (nommée) | CountingFieldArchitecture.lean:386 | `CountingExplicitFormula` (def) | `countingSum (S N) → countingJHalf − F` | — | définition (NON démontrée) | Non comme fait ; hypothèse nommée. |
| Complément → 0 sous la formule nommée | CountingFieldArchitecture.lean:390 | `gapComplement_tendsto_zero` | `gapComplement → 0` | `(hEF : CountingExplicitFormula F S Fz) {a b} (ha hb)` | CONDITIONNEL (à `CountingExplicitFormula`) | Non : le canal J n'a pas de formule explicite démontrée. |

## 10. Grammaire

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| État mod 6 | Grammar/Mod6Rigidity.lean:39 | `state6` (def) | `n % 6 = 1` | — | définition | — |
| Classe d'écart mod 6 | Grammar/Mod6Rigidity.lean:42 | `gapClass6` (def) | `(n − m) % 6` | — | définition | — |
| Alternance 2/4 des transitions non nulles | Grammar/Mod6Rigidity.lean:99 | `gapClass6_alternates` | classes de deux transitions | `{m n r} (hm hn hr : GoodMod6) (hmn : m ≤ n) (hnr : n ≤ r) (h1 h2 : classe ≠ 0)` | CONSÉQUENCE INDÉPENDANTE (arithmétique mod 6, sans zéros) | Oui (premiers seuls, aveugle aux zéros). |
| Même alternance pour les premiers > 3 | Grammar/Mod6Rigidity.lean:111 | `primeGapClass6_alternates` | idem | `(hp hq hr : Prime) (h3p h3q h3r : > 3) (hpq hqr) (h1 h2)` | CONSÉQUENCE INDÉPENDANTE | Oui. |
| Deux changements consécutifs : `r − p = 6(a+a'+1)` | Terminal/GrammarWordLoad.lean:36 | `alternating_two_step_gap` | avance à deux pas | `{p q r} (hp hq hr : GoodMod6) (hpq hqr) (h1 h2 : classe ≠ 0)` | CONSÉQUENCE INDÉPENDANTE | Oui. |
| Retour d'état ⟺ avance ≡ 0 mod 6 | Terminal/GrammarWordLoad.lean:44 | `state_return_iff_two_step_mod6` | `state6 r = state6 p` | `{p r} (hp hr : GoodMod6) (hpr : p ≤ r)` | IDENTITÉ (équivalence arithmétique) | Oui. |
| Verrou des canaux AB − BA | Terminal/GrammarWordLoad.lean:63 | `ab_ba_channel_lock` | `Σ abMinusBa = indicateur(fin) − indicateur(début)` | `(s : ℕ → Bool) (m)` | IDENTITÉ (télescopage, toute suite booléenne) | Oui. |
| Verrou sur les premiers | Terminal/GrammarWordLoad.lean:76 | `prime_ab_ba_channel_lock` | `|Σ abMinusBa| ≤ 1` | `(n₀ m : ℕ)` | CONSÉQUENCE INDÉPENDANTE | Oui. |
| Deux écarts consécutifs ≥ 6 | Terminal/WindowProgression.lean:36 | `primeAtRank_gap_pair_ge_six` | `g_n + g_{n+1}` | `(n) (h3 : 3 < p_n)` | CONSÉQUENCE INDÉPENDANTE | Oui. |
| Fenêtre paire `p_{n+m} − p_n ≥ 3m` | Terminal/WindowProgression.lean:56 | `primeAtRank_window_ge_three_mul` | avance sur `m` écarts | `(n m) (hm : Even m) (h3 : 3 < p_n)` | CONSÉQUENCE INDÉPENDANTE | Oui. |
| Somme des log-rapports = télescopage | Terminal/WindowProgression.lean:87 | `primeGapLogRatio_window_sum` | `Σ log(p_{j+1}/p_j)` | `(n m)` | IDENTITÉ | Oui. |
| Abel à hauteur constante | Terminal/WindowProgression.lean:195 | `window_abel_all_sameHeight` | identité d'Abel avec `T_j = c` | `(c) (n m)` | IDENTITÉ | Oui comme contre-preuve : Abel + premiers n'exigent aucune progression de hauteur. |
| Classe ne détermine pas la magnitude | Terminal/TransitionRigidity.lean:151 | `magnitude_not_determined` | `29→31` et `113→127` | aucune | CERTIFICAT (calcul `decide`) | Oui. |
| Lecture de transition aveugle au radial | Terminal/TransitionRigidity.lean:209 | `reading_transition_radial_blind` | `readTransition z r = readTransition z' r` | `(z z') (r)` | IDENTITÉ (`rfl`) | Oui comme rappel : la transition ne dépend pas du zéro. |
| Décalage de cellule sous β ≤ 1/2 | Terminal/TransitionRigidity.lean:213 | `eventCellReading_shift` | indices de cellule ± 1 | `(z) (hβ : β ≤ 1/2) (r)` | CONDITIONNEL (β ≤ 1/2) | Oui ; écart d'au plus une cellule. |
| La rupture garde la rigidité des transitions | Terminal/TransitionRigidity.lean:240 | `rupture_keeps_transition_rigidity` | rang + 1, premier partagé, transition admissible, lecture décalée ≤ 1 | `(p) (hE) (hL) (hβ : β_l ≤ 1/2) (zRef)` | CONSÉQUENCE INDÉPENDANTE (vraie sous l'arrivée basse) | Oui comme contre-preuve : la grammaire n'exclut pas l'arrivée basse. |

## 11. Comptage local — `Zeta23Port/RvM/LocalCount.lean`

| Propriété | Fichier:ligne | Théorème | Grandeur comparée | Hypothèses | Nature | Usage E341 |
|---|---|---|---|---|---|---|
| `N(t, t+1] ≤ A₀ log(|t|+3)` | Zeta23Port/RvM/LocalCount.lean:266 | `zeta_local_zero_count` | `Ncount t (t+1)` (zéros comptés avec multiplicité, `Zeta23Port/Statement.lean:49`) | aucune ; conclusion `∃ A₀, 1 ≤ A₀ ∧ ∀ t, …` | CONSÉQUENCE INDÉPENDANTE (constante EXISTENTIELLE, non explicite) | Oui comme majoration qualitative ; inutilisable pour un seuil numérique (A₀ non donné). |

---

## Domination du premier zéro : portée exacte

1. Ce qui est compilé. `onLine_amplitude_hierarchy` (GlobalGapSignature.lean:207), `inside_field_of_onLine`
   (FirstZeroField.lean:48) et `onLine_energy_order_iff_height` (FirstTowerHorizon.lean:85) comparent le MODULE du
   terme brut du canal ψ, `‖zeroTerm z x‖ = x^β/‖ρ‖` (coefficient `1/ρ` inclus), entre deux zéros qui sont TOUS DEUX
   supposés ON par hypothèse (`hz`, `hw`, ou `h₁`, `hw`). Pour deux zéros ON, `x^{1/2}` se simplifie et la comparaison
   se réduit à `‖ρ_z‖ ≤ ‖ρ_w‖`, c'est-à-dire à l'ordre des hauteurs : c'est une conséquence des paramètres, pas une
   lecture des premiers.
2. Ce que ce n'est PAS :
   - (a) pas une domination des contributions SIGNÉES par écart (`cellModulation`, ou le terme lissé sur `[p_n, p_{n+1}]`) ;
     aucun théorème du dépôt n'énonce `|cellModulation w p_n p_{n+1}| ≤ |cellModulation z₁ p_n p_{n+1}|` ;
   - (b) pas une domination des contributions INTÉGRÉES sur un intervalle : les seules bornes sur `cellModulation` sont
     des MAJORATIONS par une enveloppe (`gap_modulation_le_envelope`, `initial_gap_entries_le`), sans minoration ;
   - (c) pas une domination de la SOMME : aucun énoncé ne compare `‖followingSum‖` ou `‖smoothedRemainder − …‖` au
     premier terme ; la forme « somme sous l'échelle de la ligne » est une caractérisation
     (`followingSum_sqrt_iff_following_le_half`) ;
   - (d) pas une domination sur un OFF authentique hypothétique : pour un membre bas, `lower_member_prisoner` donne au
     contraire qu'il EST dans le champ (sous `‖ρ₁‖ ≤ ‖ρ_w‖`, `x ≥ 1`), et pour un membre haut `upper_member_escapes_iff`
     donne l'évasion au-delà de `(‖ρ_w‖/‖ρ₁‖)^{1/δ}` ; « tout zéro dans le champ » est équivalent à RH
     (`first_field_iff_riemannHypothesis`).
3. Canal de comptage (vérifié, COMPILÉ). La densité d'un zéro est `countingModulationDensity z t = −2 t^{β−1} cos(T log t)/log t`
   (BackgroundModulation.lean:32), SANS facteur `1/ρ`. Son enveloppe sur l'écart `n` est
   `gapCountingEnvelope z n = 2 p_n^{β−1} g_n / log p_n` (PrimeGapLedger.lean:41), majorante de `|cellModulation|`
   (`gap_modulation_le_envelope`). `gapCountingEnvelope_eq_of_radial` (PrimeGapLedger.lean:106) démontre que l'enveloppe
   ne dépend que de β : tous les zéros ON ont la MÊME enveloppe `2 g_n p_n^{−1/2}/log p_n` sur un écart, quelle que soit
   leur hauteur. Il n'y a donc aucune hiérarchie « premier zéro dominant » dans le canal de comptage au niveau des
   enveloppes ; la hiérarchie de `zeroTerm` vient entièrement du coefficient `1/‖ρ‖` du canal brut. Sous la ligne,
   l'enveloppe est plus faible (`gap_envelope_le_onLine_of_low`) : un membre bas ne viole aucune enveloppe.
4. Conséquence pour E341 : la domination du premier zéro n'est utilisable comme prémisse indépendante qu'entre zéros
   ON donnés, dans le canal brut ; elle ne peut pas servir à exclure un membre OFF ni à borner une fenêtre d'écarts.

## Grammaire : notion de fenêtre complète

- Dans RHV6Fresh (périmètre d'autorité) : aucune définition d'une fenêtre grammaticale « complète » ou « fermée ». Recherche
  `^(def|structure) [A-Za-z]*(Closed|Complete|Window)` sur `RHV6Fresh/RHV6Fresh/` : seul résultat `AdmWindow`
  (`Zeta23Port/ThmD/WindowCore.lean:31`), fenêtre ANALYTIQUE (fonction test paire, positive, paramètres `L, w, c`), sans
  rapport avec la grammaire des écarts. Les objets voisins sont des fenêtres de longueur quelconque : `RegimeCell`
  (Terminal/RegimeCell.lean:216, quatre zéros consécutifs), les fenêtres `n, m` de `WindowProgression` (toute `m`), et
  `ab_ba_channel_lock` (toute suite, toute longueur). La seule condition de « retour » compilée est
  `state_return_iff_two_step_mod6` (état final = état initial ⟺ avance ≡ 0 mod 6), qui est une équivalence arithmétique,
  pas une définition de fenêtre canonique.
- Dans `formalization/rh_gap_criterion/` (HORS du périmètre d'import et d'autorité de RHV6Fresh, historique) :
  - `CompleteGrammarBlock (n k : ℕ)` (ZeroPrimeCompleteGrammarBridge.lean:108) est un ENREGISTREMENT de champs
    (positions, gaps, transitions, pattern, shape, famille mod 6, `entry`, `exitState`, successions, densités).
  - `completeGrammarBlockOf count pos gap n k` (ligne 125) le construit pour TOUT `(n, k)` et toute suite `pos`, avec
    `entry := pos n % 6` et `exitState := pos (n + k) % 6` : les états de bord sont simplement lus aux extrémités, aucune
    condition (retour d'état, longueur, classe) n'est imposée.
  - `MetaPatternView` (SemanticGrammarHierarchy.lean:84) et `metaPatternViewOfBlock` (ligne 93) sont une projection de ces
    champs.
  - `meta_pattern_grammar_finite` (Basic.lean:770) énonce que pour tout `n ≥ 2`, tout `k`, tout `i < k`, les états sont dans
    `{1, 5}`, la classe dans `{0, 2, 4}`, et classe ⟺ transition ; c'est la finitude de l'ALPHABET (grammaire à deux états),
    valable pour tout bloc.
  - Conclusion : « complet » y signifie « l'enregistrement a tous ses champs », pour n'importe quel bloc ; il n'existe aucune
    définition canonique d'une fenêtre finie complète ou fermée (ni dans rh_gap_criterion, ni dans RHV6Fresh). Toute notion
    de « fenêtre complète » utilisée dans E341 devra être définie explicitement et ne pourra s'appuyer sur aucun énoncé
    compilé autre que les identités et bornes ci-dessus.

## Résumé

- Audités : 103 lignes de table, dont 5 définitions (`ConstantNeed`, `gapCountingEnvelope`, `CountingExplicitFormula`,
  `state6`, `gapClass6`) et 98 lignes de théorèmes couvrant 99 théorèmes (une ligne réunit les deux lois `constantNeed_*`),
  plus 4 objets de rh_gap_criterion décrits hors table (`CompleteGrammarBlock`, `completeGrammarBlockOf`,
  `MetaPatternView`, `meta_pattern_grammar_finite`).
- Noms de la liste introuvables : aucun. Tous existent. Précision : `cpow_finite_independent` est dans
  `Terminal/SpectralIdentity.lean:81`, non dans `SpectralUniqueness.lean` ; `gapCountingEnvelope` est une `def`, non un
  théorème ; `state6` et `gapClass6` sont des `def`.
- Cinq constats de portée principaux :
  1. L'unicité spectrale (`cpow_series_fibre_sum_zero`, `contains_member`, `no_intruder`, `recovers_member`,
     `authentic_weight_rigid`) porte sur une représentation COMPLÈTE, infinie, exacte du canal LISSÉ sur tout `x > 1` ; elle
     identifie (β, T, m) de chaque membre mais ne fixe aucun exposant (`riemannHypothesis_iff_onLine_representation` ⟺ RH).
  2. Toutes les exclusions compilées (`insertTwo_not_reconstruct`, `replacement_not_reconstruct`,
     `imposed_contribution_unique`, `rupture_finite_vs_global` (i)) excluent une INSERTION ou un REMPLACEMENT dans la
     famille authentique ; elles sont aveugles à β (`insertTwo_not_reconstruct_onLine_pair`) et n'excluent pas un membre OFF
     authentique (`authentic_family_reconstructs_any_radial`).
  3. La domination du premier zéro est un énoncé sur `‖x^ρ/ρ‖` entre zéros tous deux ON ; elle ne porte ni sur les
     contributions signées par écart, ni sur leurs intégrales, ni sur la somme, ni sur un OFF ; dans le canal de comptage les
     zéros ON ont tous la même enveloppe (`gapCountingEnvelope_eq_of_radial`) et un membre bas a une enveloppe plus faible.
  4. Toutes les formes « besoin constant », « amplitude stable », « rencontre de ligne », « champ du premier », « interdiction
     de rupture » sont des caractérisations de β = 1/2 dont la forme quantifiée est compilée équivalente à RH
     (`constantNeed_law_iff_riemannHypothesis`, `amplitudeStable_law_iff_riemannHypothesis`,
     `arithmeticMeeting_law_iff_riemannHypothesis`, `first_field_iff_riemannHypothesis`, `first_rupture_forbidden_iff`,
     `meeting_need_law_iff_riemannHypothesis`) : aucune n'est une prémisse indépendante.
  5. La grammaire (mod 6, alternance, verrou AB/BA, fenêtres `≥ 3m`, Abel) et la matrice locale–globale sont des
     conséquences arithmétiques ou des identités vraies pour toute position radiale (`reading_transition_radial_blind`,
     `rupture_keeps_transition_rigidity`, `transitions_no_constraint_beyond_telescoping`, `window_abel_all_sameHeight`) ;
     aucune définition canonique de fenêtre finie « complète » ou « fermée » n'existe, ni dans RHV6Fresh ni dans
     rh_gap_criterion (où « complet » = enregistrement de tous les champs, pour tout bloc). Les certificats finis
     (N(15) = 1, N(22) = 2, N(28) = 3, tout zéro de hauteur ≤ 28 ON) sont les seuls énoncés de position démontrés sans
     hypothèse ; `zeta_local_zero_count` a une constante existentielle non explicite.
