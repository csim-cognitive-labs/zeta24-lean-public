# E217 — sondes Lean de la propriété manquante (hors graphe de build)

- `MissingPropertyProbes.lean` : module EXPÉRIMENTAL, non importé par `RHV6Fresh.lean`, hors du glob du lakefile ; compilé seul par
  `lake env lean experiments/e217_missing_property_probes/MissingPropertyProbes.lean`. Aucun `sorry`, `admit`, axiome : les buts non
  fermés sont volontaires. `probe_raw.log` : sortie brute (contexte complet et but de chaque sonde).
- Théorèmes réellement démontrés : module permanent `RHV6Fresh/Terminal/RegimeTransportAudit.lean` (13 théorèmes, axiomes standard),
  importé par la bibliothèque ; `DemonstrationChain.lean` n'est pas modifié.

| Sonde | Énoncé | Réduction composée | But résiduel | Suffisant ? | Contre-modèle du système réduit |
|---|---|---|---|---|---|
| A inclusion globale | Tour suivante sous la précédente, tout `x > 0` | `whole_winding_iff_onLine`, `passage_inclusion_split` : `x ≥ 1` = support, `0 < x ≤ 1` = arrivée ON | `β_l = 1/2` | oui (c'est la conclusion) | toute `β_l < 1/2` satisfait la moitié `x ≥ 1` dès le support (E214, 1495/1495 cas : 299 passages × 5 profondeurs) |
| B saturation du comptage | `ΔD(T_e, T_l) = 0` | `passage_lineDefect_eq_fiber`, parité, `lowFiberCount_eq_zero_iff` | tout membre de la fibre `T_l` est ON | oui | fibre `C` ou `D` d'E213 |
| C fibre entière | arrivée ON ⟹ fibre ON | **FERMÉE** (`arrival_onLine_iff_fiber_onLine`) | — | — | — (vrai) |
| C′ `arrival_on_implies_entire_fiber_on` | membre ON quelconque ⟹ fibre ON | aucune (sans classement) | `β_w = 1/2` pour `w` de même hauteur | — | fibre mixte `D` d'E213 (le membre ON n'y est pas une arrivée) |
| D raccord énergétique | conservation radiale depuis les identités de transport en `M₁ < M₂` | `transport_ratio_eq_at_two_points_iff` | égalité des rapports de normes en `M₁` et `M₂` | oui | toute `d > 0` (E214, E216) |
| E fenêtre E158 | contrainte sur `d` autre que `d = 0` | charge, lecture paire, rang, hauteurs | `False` | — | toute `d ∈ ]0, 1/2[` satisfait (I1)–(I5) (E215) |

Lecture : la sonde C se ferme par la seule convention de CLASSEMENT (ordre lexicographique hauteur puis partie réelle, consécutivité) ;
c'est l'hypothèse cachée demandée par la mission, rendue explicite par `arrival_radial_le_fiber` (l'arrivée est le membre de partie
réelle minimale de sa fibre). Elle est fidèle aux vrais zéros (clé d'ordre injective, aucune fibre exclue) et n'a aucun contenu
analytique. Les sondes A, B, D se réduisent toutes au même but, `β_l = 1/2` (équivalences démontrées) ; la sonde E demande `False`
sur une cellule hypothétique dont toutes les identités sont satisfaites pour toute profondeur. Une erreur Lean n'établit l'existence
d'aucun invariant : elle nomme l'obligation.
