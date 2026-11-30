# E232 — charge radiale et deux écarts

![E232 — charge radiale et deux écarts](e232_fig_C_D.png)

Script : `../e232_two_gap_charge_closure.py` (1 s) ; sorties : `e232_output.md`, métriques JSON, données CSV. Paires hors ligne : HYPOTHÉTIQUES, jamais des zéros de ζ.

**Objet.** Charge de la fenêtre `log(charge) = d·L`, avec `L = log(q²/(pr))` (Lean `log_charge_eq`, `fibre_charge_eq_one_iff`),
et deux corrections exactes du canal de comptage `c₁ = 1 − ∫_p^q dt/log t` et `c₂ = 1 − ∫_q^r dt/log t`.

**Démontré (Lean).** `L ≠ 0` pour trois premiers distincts, par factorisation unique (`windowChargeLog_ne_zero`). La charge est
nulle ⟺ `d = 0` (`windowCharge_log_eq_zero_iff`).

**Mesures.**
- `q² ≠ pr` sur les 148 931 triplets `≤ 2·10⁶` (entiers exacts).
- `L > 0` sur 0,5185 des triplets.
- `L` est lu par les deux corrections : `L ≈ (c₂ − c₁) log q / q`, corrélation 0,99995, écart relatif médian 3,3·10⁻⁵.
- `c₁` et `c₂` sont des fonctions de `p, q, r` seuls.

**Lecture.** La grammaire fixe `L ≠ 0` exactement, mais elle ne contient pas `d`. L'implication « grammaire ⟹ `d·L = 0` » a un
contre-modèle immédiat : mêmes données, toute profondeur. Verdict : `E232_CHARGE_CLOSURE=REFUTED` (la première flèche est
fausse ; la seconde, charge nulle ⟹ `d = 0`, est démontrée).
