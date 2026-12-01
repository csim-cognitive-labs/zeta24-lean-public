# E238 — canal de comptage exact

![E238 — canal de comptage exact](e238_fig_H_I.png)

Script : `../e238_exact_counting_closure.py` (5 s) ; sorties : `e238_output.md`, métriques JSON, données CSV. Paires hors ligne : HYPOTHÉTIQUES, jamais des zéros de ζ.

**Objet.** Formule explicite de Riemann pour `J` (comptage pondéré, saut 1 en chaque premier comme `π`) aux milieux entre
premiers `≤ 3000`. Elle comprend le fond `li`, 5000 contributions ON `−2Re Ei(ρ log x)`, une paire hypothétique remplaçant le zéro
`j`, et la troncature.

**Mesures.**
- Formule tronquée : `|J − J_N| ≤ 0,25`.
- `T₁` : déformation de la paire jusqu'à 20,8 (`d = 0,4`), au-dessus du reste observé.
- `T₁₀₀₀` : déformation `≤ 0,22`, sous le reste observé.

**Lecture.** La « détection » ne compare qu'à une troncature NON certifiée. Aucune borne certifiée de la queue n'existe dans le
canal `J` (sa formule explicite est absente du build). Les détections basses sont déjà exclues par le comptage certifié. `J`
exact ne dépend pas des zéros. Verdict : `E238_COUNTING=DIAGNOSTIC`.
