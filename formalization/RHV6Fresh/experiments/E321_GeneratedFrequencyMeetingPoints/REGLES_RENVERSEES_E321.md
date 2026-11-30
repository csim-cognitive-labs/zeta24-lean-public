# E321 — règles mathématiques renversées : des écarts exacts vers les fréquences engendrées et leurs points de rencontre

Auteur (2026-10-16) : « la seule flèche manquante est celle des écarts exacts vers les fréquences engendrées et leurs points de
rencontre (aucune en dessous d'une demi) » ; « écrire, côté premiers, que les écarts exacts n'engendrent aucune fréquence à
rencontre sous une demi » ; « dériver les 136 rigidités dans l'autre sens : premiers vers zéro ».

Sens unique de toute règle ci-dessous : courbe des écarts exacts ⟶ signal engendré ⟶ (fréquence, point de rencontre, besoin)
⟶ position radiale forcée. Aucune règle ne part d'un zéro supposé. Aucun zéro n'est fabriqué.

## 0. L'objet côté premiers

La courbe des écarts exacts est `R(x) = Σ_{n<x} Λ(n)(1 − n/x) − x/2 + log 2π` (canal lissé, démontré en Lean), lue en `u = log x`.
Elle est la somme de ses signaux : `R(x) = Σ_ρ (−m_ρ) x^ρ/(ρ(ρ+1))` sur tous les vrais zéros (identité compilée). Un **signal
engendré** à la fréquence `T` est la part de cette somme portée par les zéros de hauteur `T` ; son **point de rencontre** d'indice
`k` est l'abscisse `C_k` où la Tour normalisée coupe l'axe algébrique (extremum du signal réel) ; son **besoin** à une rencontre
est son amplitude à l'échelle de la ligne.

Phase du canal lissé d'un signal `(β, T)` : `θ_s(β, T) = arctan(T/β) + arctan(T/(β+1))` ; positions de la ligne :
`θ_s(1/2, T)`. Sensibilité : `∂θ_s/∂β = −T/(β²+T²) − T/((β+1)²+T²) ≈ −2/T`.

## 1. Règles renversées (identités et caractérisations ; chacune compilée dans `Terminal/GeneratedFrequency.lean` ou dans le
module cité ; vraies pour toute position radiale)

| n° | règle, sens premiers ⟶ zéro | compilé |
|---|---|---|
| R1' | l'espacement logarithmique de deux rencontres consécutives d'un signal engendré impose sa fréquence : `T = π/(log C_{k+1} − log C_k)` | `frequency_of_spacing` (CoupleLock) |
| R2' | la position d'une rencontre impose la position radiale : `β = T·cot(T log C_k)` | `radial_from_meeting` |
| R3' | le rapport des besoins à deux rencontres consécutives impose la position radiale : `β = 1/2 + (T/π)·log(A(C_{k+1})/A(C_k))` | `radial_from_need_ratio` |
| R4' | les deux lectures R2' et R3' donnent la même valeur (verrou du couple) | `two_radial_readings_agree` |
| R5' | rencontre à la position de la ligne ⟺ signal sur la ligne | `meeting_on_line_iff` |
| R6' | rencontre au-delà de la position de la ligne (translation `λ > 1`) ⟺ signal en dessous d'une demi : forme côté premiers de « fréquence à rencontre sous une demi » | `meeting_below_iff_low` |
| R7' | un seul signal à une fréquence engendrée ⟺ rencontre sur la ligne ⟺ toute la fibre sur la ligne (le miroir d'un signal engendré est engendré à la même fréquence ; une rencontre commune force `β = 1 − β`) | `singleSignal_iff_meetingOnLine`, `meetingOnLine_iff_fiber_onLine` |
| R8' | une translation de rencontre lue à la précision `ε` détecte tout signal de position `≤ 1/2 − ε(T² + 1/4)` et ne voit aucun signal de position `≥ 1/2 − εT²` | `meeting_shift_detects`, `meeting_shift_blind` |
| R9' | la suite des rangs seule (classes, transitions, alternance, planchers) admet toute position radiale : elle n'engendre ni fréquence ni rencontre | `grammar_contacts_admit_any_radial` |
| R10' | la fréquence du zéro suivant est prise dès que la rencontre du signal engendré à cette fréquence est à la position de la ligne | `frequencyTaken_of_meeting_on_line` |
| R11' | « aucune fréquence engendrée n'a de rencontre sous une demi » ⟺ RH ; « un seul signal à toute fréquence engendrée » ⟺ RH | `noMeetingBelow_iff_riemannHypothesis`, `singleSignal_law_iff_riemannHypothesis` |

Méthode de renversement : chacune des 217 identités de l'inventaire C126 (graphe E301) relie un paramètre du zéro `(β, T)` à une
quantité de son signal (espacement, position, besoin, phase, courant). Une identité est inversible dès que la quantité est strictement
monotone en le paramètre : l'espacement en `T` (R1'), la position de rencontre en `β` à `T` fixé (`contactOffset_strictMonoOn`, R2'),
le rapport des besoins en `β` (R3'). Les 19 identifiabilités de C126 sont déjà des règles renversées ; les 19 caractérisations de
`β = 1/2` deviennent les règles R5'–R7' ; les 15 équivalences avec RH deviennent R11'. Les règles renversées IDENTIFIENT la position
radiale depuis la courbe ; aucune ne la FIXE : la fixer est la flèche manquante (R11').

## 2. La règle mesurée (E321, premiers seuls, `X = 10⁸`, vingt fréquences ; valeurs dans `e321_output.md`)

À chaque fréquence que la courbe des écarts exacts engendre :
1. la fréquence est une hauteur de zêta (validation après coup) ;
2. le point de rencontre est à la position de la ligne : translation `log λ̂` compatible avec zéro à la résolution de la phase ;
3. le besoin est constant : pente d'amplitude `1/2` à la résolution de l'enveloppe ;
4. les deux lectures de `β` concordent (R4') ;
5. il n'y a qu'un signal : le paquet à paire miroir libre revient à `d̂ = 0`, sans gain de résidu ; le monde témoin
   `ζ(s−δ)ζ(s+δ)` donne `d̂ ≈ δ` et un gain (séparation) ;
6. le porteur dans les écarts est la suite des TAILLES EXACTES dans leur ordre : la suite des rangs seule (planchers 6/2/4), les
   tailles permutées dans chaque classe, les tailles permutées par blocs n'engendrent aucune des fréquences de zêta ; la part de
   chaque classe d'écart, de chaque transition, dans le signal d'une fréquence est mesurée (toutes contribuent, aucune ne porte seule).

## 3. Ce que l'expérience établit et ce qu'elle laisse

Établi : la forme exacte de la règle manquante, écrite côté premiers (« à chaque fréquence engendrée, un seul signal, rencontre
à la position de la ligne, besoin constant »), son porteur (tailles exactes et ordre), sa séparation du monde témoin, et sa
résolution par fréquence (R8' : la mesure exclut `β ≤ 1/2 − ε(T² + 1/4)`, rien au-dessus).

Laissé : la règle sur tout l'horizon, à la fréquence du zéro suivant (`contactMinusAt w 0 = lineContact T_w 0`, but de la chaîne,
`Terminal/DemonstrationChain.lean`). Quantifiée sur toutes les fréquences engendrées elle a la force de RH (R11', compilé). Aucune
mesure finie ne la démontre ; sa démonstration depuis les poids exacts `Λ(n)` est l'étape restante.
