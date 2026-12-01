# GRAPHICS_AUDIT — erreurs de représentation dans E345 et E346 (2026-10-20)

## Le graphique fourni (« Trois Tours ON — amplitudes fixes, fréquences différentes et fins d'écarts premiers »)
Il n'existe sous ce titre dans aucun producteur du dépôt (recherche sur tous les scripts et rapports) ; il a été REPRODUIT
(`figures/fig0_reproduction_three_towers_x_vs_u.png`) : trois modes `H_i(u) = A_i cos(T_i u + φ_i)` à amplitude fixe, tracés
contre `x` avec les fins d'écarts premiers. Les oscillations se dilatent vers la droite parce que la période apparente en `x`
vaut `x(e^{2π/T_i} − 1) ≈ 2πx/T_i` : entre `x = 2` et `x = 727` elle est multipliée par 133 (Z1), 217 (Z2), 251 (Z3), exactement
le rapport des abscisses ; en `u = log x` la période est `2π/T_i` constante (mesurée à 1e−3 près par passage par zéro). La
déformation provient uniquement du passage `u → x` ; aucune hauteur n'a été modifiée.

## E345 (producteur `e345_collaboration.py`)
| Figure | Abscisse | Ordonnée | Facteurs | Défaut |
|---|---|---|---|---|
| fig1 courbes cumulées | `x` | `F_k − li` (contribution exacte cumulée) | aucun | objet C correct ; légende « autour de li » correcte |
| fig2 contributions individuelles | `x` | `S_i(x)` (objet C) ; traits = contacts `C_k` (objet B') ; points = extrema de `S` | aucun | mélange C et B' sur un même axe sans dire que les contacts sont ceux de `Q` (phase `−arg ρ`), pas de `S` (phase nulle) ; légende « contacts et extrema synchronisés aux écarts » suggère une propriété de C aux contacts de B |
| fig3 matrice `d_ij` | rang `j` | `d_ij` | aucun | correct (objet C) |
| fig4 sommes partielles | rang `j` | `Σ d_ij`, `D_j` | aucun | correct (C) |
| fig5 balayage inverse | `T` | réduction relative | poids `√du · log x · x^{−1/2}` (quadrature × échelle, règle E343) | correct ; poids à déclarer comme pondération de moindres carrés, non normalisation du signal |
| fig6 remplacement hypothétique | rang `j` | défaut | aucun | configuration fabriquée ; reclassée contrôle |
Texte d'E345 : « signe de `d_ij` = −signe cos(T_i log √(p_j p_{j+1})) (hauteur et position seules) » : vrai (623/640) mais la phase
lue est celle de la DENSITÉ exacte (objet C), pas celle de la Tour `Q` (objet B) : avec la phase de `Q` on obtient 327/640
(`sign_from_density_phase_at_midpoint`). Le rapport parlait de « contacts synchronisés » comme s'il s'agissait d'une propriété
commune : les deux objets ont des phases différentes (décalage `arctan(β/T)/T`).

## E346 (producteur `e346_bilateral_raccord.py`)
| Figure | Abscisse | Ordonnée | Défaut |
|---|---|---|---|
| figA champ des cinq contributions | `x` | `S_i`, complément, fenêtres | objet C contre `x` : fréquence VISUELLE variable (dilatation `2πx/T`), non signalée ; une « variation d'amplitude » visible est l'enveloppe `2x^β/(|ρ| log x)` de C, pas `A_i` |
| figB matrice | rang | `d_ij` | correct |
| figC domaine admissible | `T`, `β` | coût | correct (contributions exactes) |
| figD complément | rang, fenêtres | complément | correct |
Section A : « les apports sont 3609 fois plus sensibles à β que les contacts » compare `∂d/∂β` (objet C, croissance en `log x`)
à `∂log C_k/∂β` (objet B') : deux objets différents ; la « variation d'amplitude » de 44 % sous `δβ = −0,1` est la variation de
l'ENVELOPPE `x^{δβ}` de C (`A_variation_is_envelope_not_mode` : 0,437 sur 0,438), et non une variation d'amplitude intrinsèque ; le
mode normalisé est invariant (module 1, fréquence T), seule sa phase constante bouge de `T/(β²+T²)·δβ`.
Section B : la régression `d_center ≈ a d_prev + b d_next` était faite sur l'objet C seul ; aucun test n'avait été fait dans le
système stable (A/B). Section F : la paire miroir était comparée par ses apports exacts (C) seulement ; la fréquence commune et le
module 1 des deux membres (B) n'étaient pas vérifiés séparément.

## Normalisations et transformations implicites
- Aucune normalisation `/√x` dans E345/E346 (abscisses brutes), conformément à la règle de l'auteur ; la seule pondération est celle
  des moindres carrés de l'inverse (déclarée).
- La seule transformation produisant une fréquence visuelle variable est l'abscisse `x` (figA d'E346, fig1/fig2 d'E345, graphique fourni).
- Aucune figure n'annonçait « amplitude fixe » pour une courbe de C ; le graphique fourni le faisait pour des modes A tracés en `x`,
  ce qui est exact pour l'amplitude et trompeur pour la fréquence.
