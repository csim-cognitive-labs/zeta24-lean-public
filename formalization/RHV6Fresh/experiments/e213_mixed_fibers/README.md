# E213 — fibres mixtes et premier défaut (modèle fini de cohérence logique)

Script : `../e213_mixed_fibers.py` (< 2 s). Sorties : `e213_output.md` (42 PASS, 0 FAIL), `e213_passages.csv` (chaque passage
lexicographique de chaque configuration : extrémités, régime, propositions A/B/C, `ΔN`, `ΔN₀`, `ΔD`, fibre basse, historique),
`e213_configurations.json`. **Ce ne sont pas des zéros de ζ** : ce sont des ensembles finis de points stables par le miroir
`β ↦ 1 − β`, ordonnés comme dans `rhv3_lean` (hauteur, puis partie réelle), qui testent la cohérence des définitions et des
théorèmes, jamais une propriété de ζ.

Configurations à la hauteur 20 (entre deux membres ON simples à 10 et 30) : A ON simple ; B ON double ; C paire OFF ; D fibre mixte
(ON + paire miroir) ; E deux paires OFF ; E2 ON double + deux paires.

![configurations](e213_fig_configurations.png)

Bleu : passage où la hauteur monte ; rouge : passage de même hauteur. Dans toute fibre, le passage vertical arrive sur le membre de
partie réelle MINIMALE.

![fibre mixte, gros plan](e213_fig_zoom_fibre_mixte.png)

## Résultats

| Question de la mission | Réponse | Porteur |
|---|---|---|
| Le modèle exclut-il la fibre mixte (D, E2) ? | **Non.** Aucune définition n'exclut plusieurs zéros à même hauteur ; la clé d'ordre est injective | `thm_zeroOrderKey_injective`, `exists_fiberSuccessor` |
| Dans D, le membre ON est-il l'arrivée d'un passage vertical ? | **Jamais** : l'arrivée verticale est le membre bas (`β = 0,4`) ; le membre ON est atteint à même hauteur | `arrival_radial_le_fiber`, `mixed_fiber_arrival_low` (nouveaux) |
| A (arrivée ON), B (fibre ON), C (aucun OFF dans `]T_e, T_l]`), `ΔD = 0` | **équivalents sur tout passage vertical, SANS historique ON** (42/42) | `arrival_fiber_interval_equivalent` (nouveau) |
| « membre ON ⇒ fibre ON » pour un membre quelconque (sonde C′) | **faux** dans D et E2 | sonde C′ d'E217 (but non fermé) |
| B (ON double) contre C (paire OFF) | même pas `ΔN = 2` ; `ΔD = 0` contre `2` : le pas `< 2` est plus fort que ON | `onLine_double_breaks_count_step` |

**Verdict sur l'équivalence de Fable (`regime_probes_equivalent`)** : correcte, et même vraie sans l'historique ON. Elle ne prétend pas
qu'un membre ON fixe sa fibre ; elle porte sur l'ARRIVÉE, qui est par construction de l'ordre le membre de partie réelle minimale de sa
fibre. L'hypothèse cachée est le classement lexicographique ; fidèle aux vrais zéros (aucune fibre exclue, ordre total), sans contenu
analytique. MIXED_FIBER_MODEL = ACCEPTED : le système de passages admet la fibre mixte ; il la classe.
