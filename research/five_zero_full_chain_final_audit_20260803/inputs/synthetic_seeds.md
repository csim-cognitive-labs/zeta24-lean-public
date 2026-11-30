# Campagne S — germes synthétiques (adversariaux)

**AUCUN de ces points n'est un zéro de zêta.** Ils réutilisent uniquement les hauteurs réelles
`gamma_j` (campagne R) pour isoler l'effet de la partie réelle sur le mécanisme de collision de
hauteur (`RhGap.reflect_conj_eq_self_iff`, Part II).

| j | delta_j | gamma_j (= partie imaginaire du j-ième zéro réel) | seed sigma_j = 1/2+delta_j+i*gamma_j |
|---|---------|-----------------------------------------------------|----------------------------------------|
| 1 | 1e-4    | 14.134725141734693790457251983562470270784257115699  | 0.5001 + 14.1347...i |
| 2 | 1e-3    | 21.022039638771554992628479593896902777334340524903  | 0.501 + 21.0220...i |
| 3 | 1e-2    | 25.010857580145688763213790992562821818659549672558  | 0.51 + 25.0109...i |
| 4 | 5e-2    | 30.424876125859513210311897530584091320181560023715  | 0.55 + 30.4249...i |
| 5 | 2e-1    | 32.935061587739189690662368964074903488812715603517  | 0.7 + 32.9351...i |

Orbite complète par germe (4 points) : `sigma_j`, `conj(sigma_j)`, `1-sigma_j`, `1-conj(sigma_j)`.
En représentants positifs (hauteur `>0`) cela donne exactement 2 points par germe :
`(1/2+delta_j)+i*gamma_j` et `(1/2-delta_j)+i*gamma_j` — MÊME hauteur `gamma_j`, d'où la
collision de hauteur testée dans `results/constellation_gaps.csv`.

`BROKEN_SYMMETRY_CONTROL` : les 5 germes `sigma_j` SEULS (sans partenaire réfléchi), pour montrer
que la détection de collision dépend de la symétrie fonctionnelle, pas d'un artefact de tri.
