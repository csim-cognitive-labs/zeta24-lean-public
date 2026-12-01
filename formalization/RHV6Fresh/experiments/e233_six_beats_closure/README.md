# E233 — six battements

![E233 — six battements](e233_fig_A_B.png)

Script : `../e233_six_beats_closure.py` (1 s) ; sorties : `e233_output.md`, métriques JSON, données CSV. Paires hors ligne : HYPOTHÉTIQUES, jamais des zéros de ζ.

**Objet.** `|S|² = Σ|u_k|² + 2Σ_{i<k} Re(u_i ū_k)` pour `u_k = x^{ρ_k}/ρ_k`, sur la fenêtre `a` (ON), `e`, `l` (paire
hypothétique), `b` (ON). Six battements : fréquence `T_i − T_k`, exposant `β_i + β_k`, amplitude `1/(|ρ_i||ρ_k|)`.

**Démontré (Lean).**
- Battement miroir d'exposant 1 pour toute profondeur : `‖x^ρ‖‖x^{1−ρ̄}‖ = x` (`mirror_beat_modulus`).
- Somme des modules de la paire : `2√x cosh(d log x)` (`pair_modulus_sum`).

**Mesures.**
- Décomposition à 1,4·10⁻¹³.
- Parité exacte `E(d) = E(−d)`.
- Écart à la configuration double d'ordre `d²` (rapport 4,003).
- Rang des six battements : 6.
- Signe sur une fenêtre fixé par la phase de départ.

Contrôle « paire + compensation libre » : restitution exacte. Contrôle « paire + complément authentique » : NON VÉRIFIÉ, car
aucune borne rigoureuse du complément n'existe dans le canal brut.

**Lecture.** Toute dépendance de l'énergie en `d` est paire et passe par `cosh`. Aucune loi de conservation des battements
n'est démontrée ni supposée. L'énergie quadratique n'est pas la formule explicite. Verdict : `E233_BEATS_CLOSURE=DIAGNOSTIC`.
