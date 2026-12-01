# E134 — `stateCoboundary_loop_forces_critical` face à `PTowerRaccordOrientation`

Lecture des sources compilées (rh_gap_criterion/Round26DTRankOneScalarCollapse.lean). Aucune simulation, aucun Lean modifié.
Références d'audit : voir CLAUDE.md §6 (deux audits publiés).

## Ce que dit la soudure
* `IsStateCoboundary h z s t := ‖z‖² · h t = h s` : la forme hermitienne positive de poids d'état h est préservée par la transition (rang 1).
* `stateCoboundary_loop_forces_unit` : sur une boucle (t = s) avec h s > 0, ‖z‖ = 1.
* `stateCoboundary_loop_forces_critical` : avec z = χ_N(ρ)/χ_M(ρ) (cocycle tordu), ‖z‖ = 1 ⟺ Re ρ = 1/2
  (`norm_twistedTower_ratio_eq_one_iff`, M < N).
* Le fichier le dit lui-même : `scalarBlock_partialIsometry_iff_critical` — la condition « bloc = isométrie partielle » est
  ÉQUIVALENTE à Re ρ = 1/2 (« TARGET_STRENGTH ») ; H4/H5/H13 (cobord d'état) se réduisent à H2 sur une boucle.
  Donc `IsStateCoboundary` sur un bloc-boucle EST β = 1/2, pas un pont indépendant.

## Comparaison avec le raccord
| | prémisse | force |
|---|---|---|
| E134 (cocycle tordu) | `IsStateCoboundary` sur un bloc-boucle de la vraie suite | ⟺ Re ρ = 1/2 pour ce ρ |
| raccord | `PTowerRaccordOrientation` | ⟺ RH (mod PNoLowOffZero) |
Les deux sont de force cible. Aucune ne se déduit des premiers : la boucle de la vraie suite (p_n mod 6 revient à
son état) est un fait grammatical ; l'égalité ‖z‖ = 1 est un fait sur Re ρ ; le lien est l'hypothèse.

## Ce que le cocycle tordu ne voit pas, et que le raccord voit
`twistedTower_radii_eq_of_re` : les rayons ‖χ_n(ρ)‖ = p_n^{−(β−1/2)} ne dépendent que de Re ρ (cécité verticale,
V158/V159). Le raccord, lui, lit ‖ρ_e‖/‖ρ_l‖ (donc T) et M^{Δβ}. Le cocycle tordu et la grammaire peuvent détecter
β ≠ 1/2 (exposant), mais seulement par une prémisse de conservation ; le sens (T progresse ou non) n'y est pas.
Au OFF : Δβ > 0, ΔT = 0 : le rapport des rayons du cocycle est déjà ≠ 1 (β ≠ 1/2), sans lecture de l'ordre.

## Verdict
Aucune contradiction dérivée. La seule soudure compilée est de force RH ; la poser serait la prémisse interdite.
RH_FOUND=FALSE
