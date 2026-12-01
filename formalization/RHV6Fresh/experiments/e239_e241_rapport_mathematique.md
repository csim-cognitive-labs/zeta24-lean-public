# E239–E241 — causalité harmonique, premier zéro et transmission du régime ON : rapport mathématique (2026-10-13)

Question : les contacts et l'enroulement des Tours authentiques imposent-ils une interaction harmonique qui transmet la
croissance radiale du premier zéro aux suivants ? Réponse du compilateur : non. Toutes les relations trouvées sont des identités
vraies pour toute profondeur, des détecteurs, ou des caractérisations du but `:399`. Les acquis E158–E238 sont conservés ; aucune
fermeture E224–E238 n'est reprise sous un autre nom (contrôle explicite au §4).

Notations : `t = log x`, `d = β − 1/2`, mode normalisé `u(t) = x^ρ/√x = e^{dt + iTt}` (`zeroTerm_normalized_mode`).

## 1. Partie A — E239 : premier zéro

| Objet | Résultat | Statut |
|---|---|---|
| `Ξ(t) = ξ(1/2 + it)` | réelle ; trois changements de signe sur `]0, 30]` aux trois premiers zéros | mesuré |
| Fourier | `Ξ(t) = 4∫_0^∞ Φ(u)cos(tu)du`, `Φ > 0` (1e−12) | mesuré ; positivité ≠ zéros réels (E226) |
| Argument | `θ(T₁)/π + 1 = 0,4497`, `|S| < 1` sur `[1, 30]` | observation, aucune borne générale |
| Comptage | `N(15) = 1`, `N(22) = 2`, `N(28) = 3` | DÉMONTRÉ dans Lean (rectangles de ζ) |
| Structure | premier zéro simple, `Z'(T₁) = 0,79316` | mesuré ; simple et ON démontrés dans Lean |
| Homogénéité | `2/|ρ_n|` strictement décroissant ; part de `1/|ρ₁|²` = 0,2186 des 5000 | démontré (hiérarchie ON) / mesuré |
| Part dans le canal `J` | zéro 1 > zéro 2 en absolu sur 6/9 fenêtres ; retrait : RMS +0,742 / +0,497 / +0,400 | mesuré, dépend de la fenêtre |
| Relation à `li` | `|b₁|/li` : 1,4·10⁻² → 1,1·10⁻³ | mesuré |

Aucun pourcentage universel n'est établi. La cause de l'unicité du premier événement est la fonction `Ξ` entière : le
comptage démontré et le changement de signe localisent le zéro, aucune donnée locale ne le produit. Ses propriétés (ON, simple,
mode borné, courant réduit plat, aucun prédécesseur) sont INDIVIDUELLES : aucune n'est un invariant transmissible (§2, test E).

## 2. Partie B — E240 : courant individuel (Lean `Terminal/HarmonicCurrentTransport.lean`, 18 théorèmes, 5 objets)

DÉMONTRÉ : `u' = (d + iT)u` ; `J = Im(ū u') = T e^{2dt}` ; `K = J/T = e^{2dt} = ‖u‖²` ; `Q = K₂/K₁ = e^{2(d₂ − d₁)t}`.

| Test | Énoncé | Lean | Statut |
|---|---|---|---|
| A | enroulement et phase seuls | `winding_admissible_current_free` | REFUTED : grille admissible pour toute `β ∈ ]0, 1/2[`, `Q ≠ 1` au contact |
| B | `Q(t) = 1` en un `t ≠ 0` | `currentRatio_eq_one_iff` | caractérisation `⟺ d₁ = d₂` |
| C | `Q(t₁) = Q(t₂)`, `t₁ ≠ t₂` | `currentRatio_two_points_iff` | caractérisation `⟺ d₁ = d₂` |
| D | `Q` constant | `currentRatio_const_iff` | caractérisation `⟺ d₁ = d₂` |
| E | passage authentique, départ ON | `two_point_current_transport_iff_radialFactor`, `contact_current_transport_iff` | `⟺ radialFactor l = 1` : le but lui-même |

Implications conditionnelles prouvables : `d_l = d_e ⟹` B, C, D (et réciproquement). Obligation indépendante qui imposerait
l'égalité : AUCUNE dans le dépôt. Le rapport `Q` est strictement monotone dès `d₁ ≠ d₂` (`currentRatio_strictMono`) ; entre deux
contacts consécutifs du départ, sa variation relative vaut exactement `1 − e^{−2dπ/T_e}` (E240) : détecteur.

## 3. Parties C et D — E240 bis et E241 : courant croisé et couplage (Lean `Terminal/HarmonicCrossCurrent.lean`, 15 théorèmes, 1 objet)

DÉMONTRÉ :
- `W₁₂ = Im(ū₁ u₂') = e^{(d₁+d₂)t}[T₂ cos((T₂ − T₁)t) + d₂ sin((T₂ − T₁)t)]` (`crossCurrent_eq`) ;
- partie symétrique `e^{(d₁+d₂)t}[(T₁ + T₂)cos + (d₂ − d₁)sin]` (`crossCurrent_symm_eq`) ;
- courant collectif d'une famille finie `= Σ_nΣ_m W_{nm}`, diagonale = courants individuels (`collectiveCurrent_eq_sum`,
  `collectiveCurrent_pair`) ;
- deux ON : battement pur `(T₁ + T₂)cos(ΔT t)` ; ON → OFF : enveloppe `e^{dt}` ;
- paire miroir de même hauteur : partie croisée `2T` POUR TOUTE `d` (`mirror_cross_current_blind`), courant total
  `4T cosh²(dt)` (`mirror_pair_current_eq`), égal à `4T` (double ON) en `t ≠ 0` ⟺ `d = 0` ;
- même partie croisée que le double ON (`cross_current_mirror_eq_double`) ;
- zéros de `W` : `T₂ cos + d₂ sin = 0`, phase `arctan(T₂/d₂)` déjà lue par les contacts (`crossCurrent_eq_zero_iff`) ;
- `Q(log x) = (‖Z_l(x)‖/‖Z_e(x)‖ · ‖ρ_l‖/‖ρ_e‖)²` (`currentRatio_eq_tower_ratio_sq`) et transport à deux abscisses ⟺ égalité des
  rapports de normes d'E216 (`two_point_current_iff_norm_ratio`).

Mesuré (E241) : la différence des fenêtres ON–OFF–OFF–ON et ON–double ON–ON est PAIRE en `d` (aucun terme d'ordre 1) ; lectures
aux contacts, au raccord et sur les deux écarts : détecteurs seulement ; la formule explicite ne fixe que la partie réelle
(linéaire) de la somme des modes, le courant est quadratique et lit la partie conjuguée : double ON et paire + complément réel
ont la même partie réelle et des courants différents (écart 38).

Inventaire de 23 théorèmes de couplage (`e241_tower_coupling/e241_inventory.md`, signatures exactes) : chacun est une identité
vraie pour toute `β`, un détecteur, ou porte « même `β` » / « ON » en hypothèse. Ce qui relie réellement deux Tours : le premier
partagé `M`, l'ordre des contacts, le rapport d'enveloppes `x^{β_l − β_e}` ; aucun ne fixe `β_l`.

## 4. Partie E — contrôle contre E158–E238

| Objet nouveau | Équivalent déjà classé | Conclusion |
|---|---|---|
| `Q(t₁) = Q(t₂)` | égalité des rapports de normes en deux raccords (E216, `transport_ratio_eq_at_two_points_iff`) | réécriture exacte (démontrée) |
| courant total de la paire `4T cosh²` | `pair_modulus_sum`, `mirrorMode_add_norm` (E224, E233) | même fonction `cosh`, paire en `d` |
| partie croisée miroir `2T` | `mirror_beat_modulus` (exposant 1 pour toute `d`, E233) | même aveuglement |
| énergie `J/T = ‖u‖²` | `harmonicEnergy_eq` (E224) | `K = 2E/T²` |
| verrou de phase croisé | `horizontal_term_phase_lock` (RegimeCell) | seulement à même hauteur ; la paire le satisfait |
| charge, déterminant, six battements | E232, E235, E233 | inchangés, non reformulés |

Le courant croisé n'apporte AUCUNE relation nouvelle : toute sa dépendance en `d` passe par `e^{(d₁+d₂)t}` (enveloppe, déjà
lue) et par `(d₂ − d₁) sin(ΔT t)` (phase, déjà lue par les contacts), et à même hauteur par la somme seule. Les contre-modèles
historiques CM1–CM9 restent valides ; quatre nouveaux sont dans `e239_e241_countermodels.md` (CM10–CM13).

## 5. Partie F — force de confinement

- **F1, verrouillage de phase** : aucune équation démontrée ne relie la phase de l'arrivée à celle du départ hors de la même
  hauteur ; à même hauteur, la paire miroir satisfait le verrou. REFUTED comme fermeture.
- **F2, verrouillage d'amplitude** : `successive_tower_ratio`, `central_amplitude_readings` sont vraies pour toute `β` ;
  l'égalité en deux raccords ⟺ même `β`. CIRCULAR.
- **F3, confinement harmonique** : F1 ∧ F2 ∧ grammaire (données sans `d`, E232) laissent le contre-modèle CM10 (grille
  admissible, courant libre). REFUTED.

Aucun système d'oscillateurs couplés n'est dérivé des objets de ζ : les modes `u_n` sont découplés (chacun satisfait sa propre
équation, `zero_mode_ode_all_beta`) ; le seul couplage authentique est la somme dans la formule explicite, linéaire, qui ne voit
que la partie réelle.

## 6. Partie G — but 399

`radial_conservation_anchored` est conservé sans modification. Les trois sondes (`ProbeE239_FirstZero`,
`ProbeE240_TwoContactCurrent`, `ProbeE241_Coupling`) laissent exactement le but ; celle d'E240 le réécrit en
`Q(log C_0) = Q(log C_1)`. `d_arrivée = d_départ` n'est dérivé d'aucune identité de courant ou de couplage.

## 7. Verdicts

| Ligne | Valeur |
|---|---|
| FIRST_ZERO_CAUSE | `Ξ` entière : comptage démontré `N(15) = 1` et changement de signe ; aucune cause locale |
| FIRST_ZERO_ARITHMETIC_SHARE | dépendante de la fenêtre (zéro 1 > zéro 2 en absolu sur 6/9 fenêtres ; part 0,5–2,7 %) ; aucun pourcentage universel |
| HARMONIC_CURRENT_IDENTITY | PROVED (`harmonicCurrent_eq`, `currentRatio_eq`) |
| CROSS_CURRENT_IDENTITY | PROVED (`crossCurrent_eq`, `crossCurrent_symm_eq`, `collectiveCurrent_eq_sum`) |
| CONTACT_PHASE_LOCK | REFUTED (F1 ; CM11) |
| CONTACT_AMPLITUDE_LOCK | CIRCULAR (F2 ⟺ E216 ⟺ même `β`) |
| TWO_CONTACT_CURRENT_TRANSPORT | CIRCULAR (⟺ `radialFactor = 1`, ⟺ E216) |
| AUTHENTIC_TOWER_COUPLING | aucun couplage qui fixe `β_l` (23 théorèmes inventoriés) |
| FIRST_OFF_EXCLUDED | FALSE |
| GOAL_399_CLOSED | FALSE |
| FIRST_UNPROVED_ARROW | une borne, indépendante des zéros, du complément collectif d'exposant `< 1/2 + d` (bande sans zéro) ; aucune forme de courant ne la remplace |


## 8. Correction rétroactive (audit radial total, E242, 2026-10-13)

Les parties B, C et D ont été écrites sur le mode unitaire `u = e^{(d+iT)t}`, sans le coefficient `1/ρ`. Le signal exact
(`Terminal/ExactSignalArchitecture.lean`) donne :
- `J = T e^{2βt}/‖ρ‖²`, multiple réel positif de `J^{unit}` : tests B à E inchangés ;
- `W₁₂ = e^{(β₁+β₂)t}/(‖ρ₁‖‖ρ₂‖)[T₂cos ΔΦ + β₂ sin ΔΦ]` avec `ΔΦ = (T₂−T₁)t + θ₁ − θ₂` ;
- partie croisée miroir exacte `< ` double ON dès `d ≠ 0`. La ligne « partie croisée `2T` pour toute `d` » est donc propre au
  mode unitaire.

Verdicts inchangés : AUTHENTIC_TOWER_COUPLING = aucun, GOAL_399_CLOSED = FALSE.
