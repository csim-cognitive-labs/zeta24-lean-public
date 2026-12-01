# E348 — cible fixée en une phrase et vérifiée contre le compilé (étape 2 du plan fusionné, 2026-10-20)

## La phrase
À la hauteur de la première rupture, le pas canonique qui la quitte est figé : il garde la hauteur et ses décalages
d'entrelacement sont constants (compilé, `low_arrival_freezes_cascade`, en contexte du but `:854` sous `hFreeze`, `hFrozen`).
Un pas figé relie deux membres authentiques de même fréquence. La reconstruction exacte impose la contribution de chacun
(`imposed_contribution_eq`, en contexte sous `hImposedBreak`, `hImposedNext`) et la somme de tous les zéros sur chaque écart
(`localSynchronization`, `hGapSync`). Ce qui manque : une inégalité lue sur les seuls premiers qui interdise que la courbe des
premiers alimente deux signaux authentiques de même fréquence.

## Vérification : cette forme, quantifiée, est déjà classée équivalente à RH
| Forme | Théorème compilé | Classement |
|---|---|---|
| un seul signal par fréquence | `oneSignalPerFrequency_iff_riemannHypothesis` (`Terminal/OccupiedFrequency.lean`) | ⟺ RH |
| fréquence du suivant prise par un signal de ligne | `frequencyTaken_law_iff_riemannHypothesis` | ⟺ RH |
| aucun passage de même hauteur | `no_sameHeight_iff_riemannHypothesis` (`Terminal/DoubleRigidity.lean`) | ⟺ RH |
| pas de comptage < 2 à l'arrivée | `passage_count_step_lt_two_iff`, `count_step_iff_on_unique_simple` | ⟺ ON ∧ unique ∧ simple (plus fort que RH) |
| accroissement de comptage nul hors ligne | `counting_increment_eq_iff_noOffInInterval`, `lineDefect_invariant_iff_riemannHypothesis` | ⟺ RH |
| exclusion horizontale (énoncé du théorème ouvert) | `horizontalExclusion_iff_riemannHypothesis` | ⟺ RH |

## Ce que la grammaire compte (objection de ChatGPT, tranchée par le code)
`rank_step_counts_members_not_heights` (`Terminal/ArrivalFiberHypotheses.lean`) : sur le passage de même hauteur parti d'un
membre bas, le rang avance d'un et le premier partagé existe exactement comme sur un passage qui monte. La grammaire compte des
MEMBRES, une unité par membre, aveugle à la hauteur ; une paire miroir produit deux événements premiers à une seule hauteur sans
violer aucune règle grammaticale. L'accroissement unitaire du comptage ne peut donc venir d'aucune lecture de la grammaire ; il ne
peut venir que de l'analyse (principe de l'argument à une hauteur donnée, certifié à 15, 22, 28 seulement).

## Conséquence pour les étapes 3–5
Toute identité vraie pour toute position radiale ne peut pas fournir le chaînon. L'inégalité cherchée doit : (i) être lue sur
les poids exacts des premiers ; (ii) ne pas résulter d'une soustraction des zéros ; (iii) être fausse dans le monde témoin
ζ(s−δ)ζ(s+δ) ; (iv) n'être ni une borne du reste à exposant fixé ni un accroissement de comptage ; (v) ne pas être ⟺ RH une fois
quantifiée. Les candidats sont les seules quantités déjà mesurées qui séparent zêta du témoin ; leur classement est dans
`e348_inequality_candidates.py` et `e348_output.md`.
