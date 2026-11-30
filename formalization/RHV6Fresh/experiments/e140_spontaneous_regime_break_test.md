# E140 — Test de rupture spontanée du régime engagé (auteur, 2026-10-01)

Compilé : `RHV6Fresh/Terminal/SpontaneousRegimeBreak.lean`. Aucune simulation. Aucun membre hors ligne posé.
Question : depuis un état engagé `β = 1/2`, quelle transformation déjà définie a une composante radiale non nulle ?

| Mécanisme | Entrée | Composante radiale au point `β = 1/2` | Théorème |
|---|---|---|---|
| miroir | départ | `0` (miroir = membre) | `engaged_departure_radial_zero` |
| poussée horizontale | départ | `0` à tout `q` | idem |
| facteur radial, contacts, phase | départ | `log r = 0`, Tour de ligne | idem |
| pas du membre `(Occ/p_min)^{β−1/2}` | départ | `1` | idem |
| fonction réelle de la hauteur | départ | s'annule à `T` | idem |
| grammaire, rang + 1, `p_n → p_{n+1}`, `M^Z = M` | rang | aucune position radiale n'y figure | `grammar_event_reads_no_radial` |
| contacts de l'arrivée | arrivée | `r'`, neutre ⟺ `β' = 1/2` | `arrival_radial_readings` |
| registre (excès − part de hauteur) | arrivée | `−T'·log r'`, nul ⟺ `β' = 1/2` | idem |
| transport au raccord, énergie | arrivée | `M^{β'−1/2}`, `= 1` ⟺ `β' = 1/2` | idem |
| générateur `G(T) = (T', β')` | hauteur de départ | existe ; valeur non calculée par les lignes ci-dessus | `engaged_successor_function` |

Verdict : toutes les transformations portées par le départ préservent le zéro radial ; aucune ne sort du départ. Celles qui
traversent le passage lisent `β'` sur l'arrivée. Le générateur existe (zêta l'écrit) ; « sa composante radiale est nulle sur les
hauteurs engagées » ⟺ « seule la hauteur évolue » (`radial_generator_test`), et la récurrence de l'auteur est compilée sous cette
loi (`line_invariant_of_radial_preserving_law`). La loi n'est pas dérivée.

Contrôles : `ζ(s−δ)ζ(s+δ)` n'a aucun état engagé (ne teste pas la cible) ; `regimeWitness` (sans premiers) : en ligne puis
jumeaux ; `engagedBreakWorld` (mêmes premiers, poids `Λ(n)·n^c`) : membre en ligne à `T`, jumeaux à `T + τ`. Une loi candidate
« en ligne ⟹ en ligne » doit lire le poids exact `Λ(n)`.
