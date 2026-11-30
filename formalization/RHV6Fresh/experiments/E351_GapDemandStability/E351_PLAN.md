# E351 — Plan : de « un OFF est incompatible » à « les écarts premiers réclament la stabilité du régime engagé » (2026-10-21)

Demande de l'auteur : changer la forme de la fermeture. Le but n'est plus de prouver qu'un zéro hors ligne est incompatible,
mais que les écarts premiers réclament la stabilité de la ligne critique et rien d'autre. Ce document analyse ce que E345–E350
fournissent, écrit la demande des écarts comme objet Lean, propose cinq formes positives de la stabilité avec leurs théorèmes
(module `Terminal/GapDemandStability.lean`, 35 théorèmes, 6 objets, axiomes standard, importé, chaîne non modifiée), et donne
pour chacune le but résiduel exact laissé par une tentative directe (sonde hors build `lean/ProbeE351_GapDemand.lean`).

## 1. Ce que E345–E350 ont établi et qui entre dans la nouvelle forme

| Source | Acquis repris | Objet Lean |
|---|---|---|
| E345 | les apports par écart ont un signe fixé par la phase (`−cos(T log √(p p'))`, 623/640) ; aucune association mod 6 | `drift_channel_independent` (la dérive ne lit que `β` et le budget) |
| E346 (verdict corrigé) | la position radiale est fortement visible dans les apports exacts, faiblement dans les contacts ; aucune marge de contact ne ferme | `coherent_peak_any_radial` (un pic existe pour toute `β`), `translated_ratio_one_iff` |
| rebuild Tours stables | dérive de phase linéaire = seule relation exacte ; enveloppe ≠ amplitude intrinsèque | `window_drift_telescopes` (dérive = `(β−1/2)·budget`) |
| E348 | cible ⟺ RH sous toutes ses formes ; la grammaire compte des membres | `window_stability_law_iff_riemannHypothesis` et les deux autres lois |
| E349 | la longueur pertinente est l'horizon logarithmique, pas le nombre d'écarts ; marge en `1/K` | `gapBudget`, `window_drift_depends_on_budget_only` |
| E350 | identité de translation `P(U+H) = e^{(β−1/2)H}P(U)` ; huit fréquences ; aucune fenêtre grammaticale ne gagne ; aucune grandeur conservée | `projection_ratio_eq_window_drift` (le rapport de projections et la dérive de fenêtre lisent le MÊME nombre) |

Identité de propagation de la dérive (texte de l'auteur) : compilée, `windowDrift z a m = (β_z − 1/2)·log(p_{a+m}/p_a)`
(`window_drift_telescopes`), nulle sur une fenêtre non vide ⟺ `β_z = 1/2` (`window_drift_zero_iff`). Vérification du
collé : `mirror_word_energy_debt` est bien une identité télescopique pour toute suite positive (`mirror_debt_is_telescoping`).

## 2. Les deux phénomènes d'une projection (point 2 de l'auteur), compilés

* Cohérence de phase : `P_T(U,L) = A∫e^{(β−1/2)u}du ≠ 0` pour toute `β` (`coherent_peak_any_radial`). Un mode sous un demi
  donne un pic aussi net qu'un mode de la ligne : l'existence d'un pic révèle une fréquence, pas sa stabilité.
* Évolution de l'amplitude : `|P(U+H)|/|P(U)| = 1` pour une translation `H ≠ 0` ⟺ `β = 1/2` (`translated_ratio_one_iff`).
  La comparaison mesure l'exposant ; elle ne le force pas.
* Les deux lectures coïncident avec la dérive d'écarts : `log` du rapport sur `H = log(p_{a+m}/p_a)` = `windowDrift`
  (`projection_ratio_eq_window_drift`). Point 4 de l'auteur : l'accumulation logarithmique exacte est cette identité.

## 3. Canal commun / canal différentiel (point 5 de l'auteur)

Compilé : découpage exact par classes mod 3 pour tout poids (`common_channel_split`), restitution des deux classes depuis les
deux canaux (`differential_channel_recovers_classes`). Vérifié dans E350 (tableau des familles de fenêtres, E048/E052/E056) :
le canal différentiel `Λ(n)χ₃(n)` a ses pics aux zéros de `L(χ₃)` (8,03 ; 11,30 ; 15,67 ; 20,44) et rien à `T̂₁` (0,64 contre
41,6) : les deux canaux sont indépendants, les identités d'E052–E053 portent sur le découpage des états (regroupement
combinatoire), pas sur une relation entre les séries de Dirichlet complètes. Aucune équation ne relie `β − 1/2` d'un zéro de
`ζ` au canal différentiel ; aucune formule explicite de `L(χ₃)` n'est dans les bases. Cette piste n'est pas un candidat de
fermeture sans un ingrédient extérieur (formule explicite de `L(s, χ₃)` et un lien entre ses zéros et ceux de `ζ`, inexistant).

## 4. La demande des écarts, écrite côté premiers

* `gapBudget a m = log(p_{a+m}/p_a)` : quantité d'évolution logarithmique que les écarts mettent à disposition d'une fenêtre ;
  `> 0` dès un écart (`gapBudget_pos`) ; somme des `log(1 + g/p)` (`gapBudget_eq_sum`).
* `gapDemand I = R(b) − R(a)` : demande exacte de l'écart, objet des seuls premiers ; égale à la somme des contributions locales
  de tous les vrais zéros (`gapDemand_eq_sum`, C126).
* Ce que les écarts fixent sans la position : la QUANTITÉ `gapBudget` ; le signe de la dérive est fixé par `β − 1/2` seul
  (`windowDrift_eq`). Une paire miroir a des dérives opposées (`mirror_pair_drift_sum`).

## 5. Cinq hypothèses de fermeture positive, leurs théorèmes et leur but résiduel

Toutes prennent la stabilité réclamée comme HYPOTHÈSE et concluent « arrivée ON ∧ le pas sortant monte » (la cascade continue
par la hauteur), jamais « OFF impossible ». Les buts résiduels sont ceux de la sonde hors build (`lean/probe_output.txt`).

| | Forme de la stabilité réclamée | Théorème de fermeture (compilé) | Caractérisation | But résiduel de la tentative directe |
|---|---|---|---|---|
| H1 | `WindowStable z` : dérive nulle sur toute fenêtre | `regime_stable_of_window` (UNE fenêtre non vide suffit) | `windowStable_iff_onLine` | `⊢ windowDrift ⟨l⟩ r 1 = 0` |
| H2 | `DemandTransported p` : dérive de l'arrivée = dérive du départ | `regime_stable_of_transport` | `demandTransported_iff_of_onLine` | `⊢ windowDrift ⟨l⟩ a m = 0` (départ ON retiré) |
| H3 | `ImposedScaleStable z` : la contribution imposée suit `√p` d'un premier au suivant | `regime_stable_of_imposed_scale` (UN écart) | `imposedScaleStable_iff_onLine` | `⊢ exp(β_l L_r) = exp(L_r/2)` |
| H4 | la dérive de l'arrivée ne DESCEND pas (côté haut déjà exclu : `arrival_drift_nonpos`) | `arrival_onLine_iff_drift_nonneg` | — | `⊢ 0 ≤ (β_l − 1/2)·gapBudget r 1` |
| H5 | forme collective : demande de l'écart = somme des contributions, résidu = queue | — (identités `gapDemand_eq_sum`, `localResidual_eq_tail`) | — | `⊢ (β_l − 1/2)·gapBudget = 0` |

Lecture des buts résiduels : H1, H2, H3, H5 laissent `β_l = 1/2` écrit sur la dérive ou sur l'échelle ; H4 est la forme la plus
faible (une inégalité large, le côté haut étant déjà fermé par `passage_entry_radial_le_half`). Force exacte, compilée : sous
l'ancre, chacune des lois H1–H3 quantifiée sur les passages qui montent depuis un membre ON est équivalente à RH
(`window_stability_law_iff_riemannHypothesis`, `transport_law_iff_riemannHypothesis`,
`imposed_scale_law_iff_riemannHypothesis`). Les trois formes coïncident (`stability_forms_agree`).

## 6. Proposition de changement de la chaîne (sur instruction de l'auteur)

Remplacer le théorème ouvert `authentic_engaged_cascade_forbids_insertion : ¬ HorizontalMirrorRealization p` (forme
« incompatibilité ») par un théorème ouvert de forme positive, à choisir parmi :

* (H4, recommandée : la plus faible) `gap_demand_keeps_regime (p) (hE hV hOn hHist hL) (r) : 0 ≤ windowDrift ⟨p.zLaterMember, hL⟩ r 1`
  — « sur un écart, la dérive réclamée par les écarts ne descend pas » ; fermeture `arrival_onLine_iff_drift_nonneg` puis
  `engaged_regime_kept` : arrivée ON et le pas sortant monte ; `radius_premise` et `riemannHypothesis_terminal` inchangés en aval.
* (H1) `gap_demand_window_stable … : windowDrift ⟨l⟩ r 1 = 0` ; fermeture `regime_stable_of_window`.
* (H3) `gap_demand_imposed_scale … : ‖R − others_l‖(p_{r+1})/‖·‖(p_r) = e^{L_r/2}` ; fermeture `regime_stable_of_imposed_scale`.

Le changement est un changement de FORME du but (positive, sur les écarts), pas une réduction : les équivalences du §5 le
disent. Ce qui manque reste une identité démontrée, lue sur les écarts exacts, qui impose `β_l − 1/2 = 0` ; aucune des
identités compilées (télescopage, synchronisation, imposition, projection) ne contient cette information, chacune étant vraie
pour toute `β` (E301, E305, E350). La chaîne n'est pas modifiée dans cette livraison : le choix de la forme est à l'auteur.

## 7. Schéma de généralisation (point 6 de l'auteur), statut par étape

écarts exacts → horizon logarithmique exact (`gapBudget`, compilé) → séparation des fréquences (E350, mesuré ; cohérence pour
toute `β`, compilé) → mesure de la dérive radiale (`translated_ratio_one_iff`, `window_drift_telescopes`, compilé) → identité
entre canaux imposant sa nullité (NON démontrée ; le canal différentiel est indépendant, §3). Rien dans cette livraison ne
démontre la stabilité ; RH reste non démontrée.
