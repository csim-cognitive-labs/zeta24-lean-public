# E237 — première rupture et compensation minimale

![E237 — première rupture et compensation minimale](e237_fig_compensation.png)

Script : `../e237_first_off_minimal_compensation.py` (4 s) ; sorties : `e237_output.md`, métriques JSON, données CSV. Paires hors ligne : HYPOTHÉTIQUES, jamais des zéros de ζ.

**Objet.** Canal lissé ; défaut `m = paire − simple` au zéro `j`. Compensation par les zéros ULTÉRIEURS (hauteurs `> T_j`) dans
un modèle linéaire à poids libres, ajusté par moindres carrés sur une fenêtre `u = log x ∈ [log 2, log 2 + U]`.

**Mesures.**
- `j = 100`, `U = 2` : résidu `1·10⁻⁶`, avec des coefficients de norme `6·10⁶` (problème mal posé).
- `j = 10` : `1,5·10⁻²`. `j = 2` : `0,18`.
- `U ≥ 4` : échec avec `K ≤ 200` modes.
- Hors de la fenêtre : résidu `≥ 1` partout.

**Lecture.**
- Sur une fenêtre finie, une compensation existe dans le modèle à poids libres. Ce modèle surestime la liberté : dans la formule
  explicite, les poids sont fixés par des multiplicités entières.
- Globalement, l'unicité des exposants exclut toute compensation (démontré). La paire est alors simplement un terme du reste `R`,
  qui croît comme `x^{1/2+d}` ; l'interdire exige une borne de croissance de `R` d'exposant `< 1/2 + d`, c'est-à-dire une bande
  sans zéro.
- L'historique ON n'entre pas dans le défaut.

Verdict : `E237_FIRST_OFF=REFUTED` sur fenêtre finie, `CIRCULAR` globalement.
