# E218 — domination des Tours ON et croisement d'une Tour OFF

Script : `../e218_global_tower_dominance.py` (2 s ; mpmath 50, 60 et 100 chiffres). Sorties : `e218_output.md` (9 PASS, 0 FAIL,
tableau complet des seuils), `e218_seuils_croisement.csv`, `e218_hierarchie_on.csv` (4999 passages), `e218_frontiere.csv`,
`e218_metrics.json`. Zéros : 5000 publiés (Odlyzko). Les trois premiers sont démontrés ON dans Lean (coupures 15, 22, 28) ; les
300 premiers sont certifiés hors Lean (E174) ; les autres sont numériques. Profils OFF : **hypothétiques**, étiquetés « hyp »,
toujours en quartet (le module ne dépend pas du signe de `T`).

## Formules exactes (Lean)

| Énoncé | Formule | Théorème |
|---|---|---|
| Hiérarchie ON, `T_n < T_{n+1}` | `A_{n+1}(x)/A_n(x) = √(T_n²+1/4)/√(T_{n+1}²+1/4) < 1`, constant en `x > 0` | `onLine_amplitude_hierarchy` |
| Membre haut `1/2 + d` contre une Tour ON `z` | `A_w(x) ≤ A_z(x) ⟺ x ≤ (‖ρ_w‖/‖ρ_z‖)^{1/d}` | `upper_member_exact_horizon` |
| Membre bas `1/2 − d` contre une Tour ON `z` | `A_{w'}(x) ≤ A_z(x) ⟺ ‖ρ_z‖/‖ρ_{w'}‖ ≤ x^d` | `lower_member_below_iff` (nouveau) |
| Les deux ensemble | croisement des deux côtés de `x = 1` | `mirror_pair_crossing_profile` (nouveau) |

Frontière : `d · log x_cross = log(‖ρ_w‖/‖ρ_z‖)`. À gauche l'atténuation par la hauteur (`log ‖ρ‖`, environ `log T`), à droite
l'amplification par la partie réelle (`d log x`). Mesuré : `d·log x_cross − log(T/T_1)` vaut moins de `6,3·10⁻⁴` au-delà de `T_100`.

## Figures

![seuils et rapports](e218_fig_croisements.png)

À gauche, `log10 x_cross` contre la première Tour, pour `d = 0,001 … 0,1`. Il est tracé sans troncature jusqu'à `T = 10²⁰`
(hauteur hypothétique). À droite, `log10 A_ρ/A_1` en fonction de `log10 x`. Pour `T_10`, les deux croisements (haut et bas)
sont dans le domaine tracé ; la Tour ON est constante.

![hiérarchie ON](e218_fig_hierarchie.png)

## Extraits du tableau (`log10 x_cross`)

| hauteur | d | contre la première Tour | contre la Tour ON précédente | membre bas (contre la première) |
|---|---|---|---|---|
| T_2 | 0,1 | 1,72 | 1,72 | −1,72 |
| T_10 | 0,01 | 54,65 | 1,571 | −54,65 |
| T_10 | 0,1 | 5,46 | 0,157 | −5,46 |
| T_5000 | 0,001 | 2585,7 | 0,0874 | −2585,7 |
| hyp 10²⁰ | 0,1 | 188,5 | 1,1·10⁻¹⁹ | −188,5 |

## Conclusions

- **Hiérarchie ON : DÉMONTRÉE.** Identité ; vérifiée sur les 4999 passages à 50 chiffres (écart `< 10⁻⁵⁰` de `x = 10⁻³⁰` à `10³⁰`).
- **Croisement OFF : DÉMONTRÉ, conditionnellement à l'existence d'un tel membre.**
  - Le membre haut croise toute Tour ON en `x_cross > 1` (zone des premiers).
  - Le membre bas croise en `x < 1` (zone sans premier).
  - Contre la Tour ON précédente, le seuil tend vers 1 : `log10 x ≈ 10⁻¹⁹` à `10²⁰`. Seule la première Tour offre un horizon long,
    qui ne croît que comme `log T / d`.
- **Nécessité d'interdire le croisement : NON établie.** Rien n'interdit le croisement. L'interdire pour tout membre, c'est la
  captivité universelle (`captivity_iff_insideField`), qui est ⟺ RH sous l'ancre.

Limites : les seuils sont exacts, mais un seuil n'est pas une contradiction ; les hauteurs au-delà de `T_5000` sont hypothétiques.
