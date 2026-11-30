# E235 — déterminant de deux écarts

![E235 — déterminant de deux écarts](e235_fig_det.png)

Script : `../e235_two_gap_determinant.py` (7 s) ; sorties : `e235_output.md`, métriques JSON, données CSV. Paires hors ligne : HYPOTHÉTIQUES, jamais des zéros de ζ.

**Objet.** `M_d = [[Δ_{ρe}(p,q), Δ_{ρl}(p,q)], [Δ_{ρe}(q,r), Δ_{ρl}(q,r)]]`, avec `Δ_ρ(a, b) = (b^ρ − a^ρ)/ρ`.

**Démontré (Lean).** `det = 0` si `ρ_e = ρ_l` (`twoGapDet_self`). Le déterminant est antisymétrique par l'échange `e ↔ l`
(`twoGapDet_swap`). La lecture de la formule explicite (somme des colonnes) est invariante par cet échange
(`twoGap_reading_swap_blind`).

**Mesures (précision 40 chiffres).**
- `det M_0 = 0`.
- Impair en `d`, d'ordre 1 (rapport 5,000).
- Non nul sur 240/240 fenêtres ; ce point n'est pas démontré en général, car les poids sont complexes oscillants.
- Représentation `∬ (xy)^{ρ₀−1} 2 sinh(d log(y/x))` vérifiée.
- Rang 2 dès `d ≠ 0` pour 2, 3 et 4 écarts.

Contre-modèle : `(d = 0,1 ; C)` et `(d = 0,3 ; C')` donnent les mêmes sommes observées.

**Lecture.** Le déterminant identifie `d` à partir des colonnes, que la formule explicite ne sépare jamais : l'observation est de
rang 1. Identifier `d` n'est pas l'exclure. Verdict : `E235_DETERMINANT=DIAGNOSTIC`.
