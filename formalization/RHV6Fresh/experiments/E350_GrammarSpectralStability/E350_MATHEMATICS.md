# E350 — Mathématiques : définitions, équations, démonstrations, hypothèses explicites

Tout ce qui suit distingue trois statuts : **[C]** compilé en Lean (`RHV6Fresh/Terminal/SpectralWindowProjection.lean`,
axiomes standard), **[A]** identité analytique vérifiée numériquement mais non formalisée, **[M]** mesure finie.

## 1. Signal arithmétique et normalisation

Canal lissé compilé (`smoothedRemainder`) : R(x) = Σ_{n<x} Λ(n)(1 − n/x) − x/2 + log 2π − ζ'(−1)/ζ(−1)·x⁻¹ − termes triviaux,
exact pour tout x > 1, et R(x) = Σ_ρ −m_ρ x^ρ/(ρ(ρ+1)) (`smoothedRemainder_eq_tsum_residueTerm`, compilé).

Normalisation analytique explicite (jamais une modification du signal) : g(u) = R(e^u)·e^{−u/2} (`normalizedSignal`, [C]).
Pour un zéro ρ = β + iT, la contribution normalisée est −2 Re(e^{ρu}/(ρ(ρ+1)))·e^{−u/2} = (2/|ρ(ρ+1)|) e^{(β−1/2)u} cos(Tu − φ_s),
φ_s = arg ρ(ρ+1) + π. La hauteur T gouverne la fréquence ; β gouverne la croissance radiale e^{(β−1/2)u}.

Monde témoin : ζ(s−δ)ζ(s+δ), poids Λ(n)(n^δ + n^{−δ}), fond adapté, δ = 0,1 ; même pipeline.

## 2. Projection sur fenêtre logarithmique (D1)

P_T(U, L) = ∫_U^{U+L} g(u) e^{−iTu} du (`windowProjection`, [C]). Quadratures : grille dense Δu = 10⁻³ (trapèzes) ;
variante « événements premiers » (extrémités des écarts seulement).

Mode isolé idéal f(u) = A e^{(β−1/2)u} e^{iTu} (`isolatedMode`) : P_T(U, L) = A ∫_U^{U+L} e^{(β−1/2)u} du
(`isolatedMode_projection`, [C]).

## 3. Identité de translation et inversion (D2)

**Théorème [C]** (`isolatedMode_projection_translate`) : P_T(U+H, L) = e^{(β−1/2)H} P_T(U, L), toute position radiale.

**Corollaire [C]** (`isolatedMode_radial_inversion`) : si P_T(U, L) ≠ 0 et H ≠ 0,
β = 1/2 + (1/H) log(|P_T(U+H, L)| / |P_T(U, L)|).

Estimateurs numériques : β̂_trans (deux fenêtres, L = H) ; β̂_env (pente de log|P_T| sur huit fenêtres glissantes).

## 4. Décomposition de la projection collective (D3)

P_T^arith = P_T^cible + P_T^autres + P_T^conj + P_T^résidu, où « cible » est le terme e^{+iT₁u} du zéro visé, « conj » son
terme e^{−iT₁u}, « autres » la somme des deux termes de tous les autres zéros, « résidu » = reste (queue + numérique).
**[C]** : linéarité sur une famille finie (`windowProjection_finset_sum`) et cible + complément
(`windowProjection_target_add_complement`), sous intégrabilité. Le complément est par définition la différence : l'identité ne
borne rien.

## 5. Borne de perturbation de l'estimateur (D4)

**Théorème [C]** (`log_ratio_perturbation`, `radial_estimator_perturbation_bound`) : si les modules des deux projections sont
lus avec une erreur relative ε < 1 (hypothèse quantitative EXPLICITE), alors |β̂ − β| ≤ (1/H) log((1+ε)/(1−ε)).
Avec ε = |P^autres + P^conj + P^résidu| / |P^cible| : pour un mode voisin plat de fréquence T' sur une fenêtre rectangulaire de
longueur L, |P^autres|/|P^cible| ≤ 2|A'|/(|A| L |T − T'|) [A], d'où |β̂ − β| = O(1/(H L |T − T'|)) : pour L = H = K
demi-tours, erreur ∝ 1/K². C'est l'explication analytique de la décroissance mesurée (pente log-log −3,9 pour le mode 1 avec
fenêtre de Hann, −1,1 à −1,5 pour les modes 2 et 3 où l'interférence est portée par plusieurs voisins proches).
Rien ici ne fournit ε : la seule borne démontrée du complément est d'exposant 1 (§7).

## 6. Annulation exacte au battement (D6 bis)

**Théorème [C]** (`beat_window_interference_vanishes`) : si (T' − T) L = 2πk, k ∈ ℤ, la projection sur [U, U+L] (fenêtre
rectangulaire) d'un mode voisin plat de fréquence T' est nulle, pour toute phase et toute position U. Identité analytique de
la fenêtre ; elle ne lit aucun premier et ne fixe aucune position radiale. Mesure [M] : la fenêtre de longueur
2π/|T̂₂ − T̂₁| = 0,912 donne une marge médiane 0,047–0,059 contre 0,065–0,072 pour 4 demi-tours (0,889) et 0,94 pour la fenêtre
du battement 1–3 (0,578, qui ne tue que le mode 3).

## 7. Identités arithmétiques des fenêtres grammaticales (D5)

Premiers > 3 : état s = p mod 6 ∈ {1, 5}, écart g = 6a + c, classe c ∈ {0, 2, 4}, transitions τ55, τ51, τ15, τ11 ;
classe ⟺ transition (compilé : `gapClass6_eq_*_iff`, `transitionOf_cls`).

**[C]** `window_gap_sum` : Σ_{i<m} (p_{n+i+1} − p_{n+i}) = p_{n+m} − p_n. **[C]** `window_return_iff_gap_sum_mod6` :
p_{n+m} ≡ p_n (mod 6) ⟺ 6 | Σ écarts. **[C]** `complete_window_criteria_agree` : Σ (AB − BA) = 0 ⟺ s_m = s_0
(verrou de canal `ab_ba_channel_lock`). **[C]** `state6_eq_iff_mod6`. Donc les trois critères de « fenêtre complète »
(retour d'état, Σ g ≡ 0 (6), #τ15 = #τ51) sont UN SEUL critère ; vérifié sur 3520/3520 fenêtres [M].

## 8. Seule inégalité indépendante démontrée (D6)

**[C]** `windowProjection_norm_le` : ‖P_T(U, L)‖ ≤ C·L si ‖g‖ ≤ C sur la fenêtre. **[C]** `normalizedSignal_envelope` :
‖g(u)‖ ≤ C e^{u/2} depuis Λ ≥ 0 et Chebyshev (`smoothedRemainder_linear_growth`). **[C]**
`normalizedSignal_projection_le_exponent_one` : ‖P_T(U, L)‖ ≤ C e^{(U+L)/2} L. Exposant 1 ; aucun exposant < 1 dans le dépôt.

## 9. Transport = caractérisation (D7)

**[C]** `stableProjection_iff_onLine` : « même module de projection sur toute fenêtre translatée » ⟺ β = 1/2 (A ≠ 0).
C'est la réécriture du but ouvert en termes de projections (identité de translation lue à l'envers), pas un transport
démontré entre deux passages canoniques ; quantifiée sur tous les zéros, elle est équivalente à RH.

## 10. Correction arithmétique d'une fenêtre (B4)

D(W) = R(b) − R(a) sur W = [a, b] (bornes = premiers) ; d_ρ(W) = −2 Re(b^ρ − a^ρ)/(ρ(ρ+1)) (canal lissé ; la forme de comptage
−2 Re ∫ t^{ρ−1}/log t dt est l'intégrale de la densité de `LocalPrimeGapSynchronization`, non formalisée au-delà de la densité) ;
D(W) = Σ_ρ d_ρ(W) (`localSynchronization`, compilé, toute position radiale). Télescopage Σ_W D(W) = R(fin) − R(début) [C/M].

## 11. Hypothèses explicites et ce qu'elles ne donnent pas

* L'erreur relative ε de D4 n'est fournie par aucun théorème : la borne du complément est d'exposant 1 (§8).
* La stabilité d'enveloppe (projection stable) EST le but (§9) ; la mesurer (β̂ ≈ 1/2) l'identifie, ne la force pas.
* Les fenêtres grammaticales n'entrent dans aucune des équations spectrales : les projections dépendent de g et de la
  longueur en u, jamais des classes mod 6 (§7 ne relie les classes qu'aux bornes de la fenêtre).
