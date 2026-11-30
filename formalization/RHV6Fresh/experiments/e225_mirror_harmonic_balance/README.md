# E225 — paire miroir et équilibre collectif

![E225 — paire miroir et équilibre collectif](e225_fig_mirror.png)

Script : `../e225_mirror_harmonic_balance.py` (1 s). Lean : `mirrorMode_add`, `mirrorMode_sub`, `mirrorMode_add_norm`,
`mirrorMode_add_norm_eq_two_iff`, `mirrorMode_add_norm_ge`.

**Objet.** Paire HYPOTHÉTIQUE `ρ± = 1/2 ± d + iT`. Exponentielles normalisées : somme `2cosh(dt)e^{iTt}`, différence
`2sinh(dt)e^{iTt}` (Lean). Avec les vrais dénominateurs `1/ρ±` (différents) : `|paire|² = |u₊|² + |u₋|² + 2Re(u₊ ū₋)`, le terme
croisé est CONSTANT en `t` et `> 0` (même fréquence) : aucune compensation interne à la paire ; en `t → +∞` le membre haut
domine, en `t → −∞` (`x → 0⁺`) le membre bas : croissance `cosh` des deux côtés.

**Compensation collective** (300 modes ON, 600 coefficients réels libres, ajustés sur une fenêtre de `u`) :
- insertion à une fréquence nouvelle `T'` : résidu 0,971 dans la fenêtre — non compensable par des modes de fréquences fixées
  (séparation des fréquences = unicité spectrale, déjà compilée : `cpow_series_fibre_sum_zero`) ;
- remplacement du zéro 10 par la paire (défaut d'ordre `d²`) : résidu 0,17–0,21 dans la fenêtre, 0,52–0,56 dehors : absorbé
  localement, non transporté.

**Lecture.** La croissance `cosh` est réelle et lisible ; aucune identité de ξ démontrée ne l'interdit pour un membre de la
famille AUTHENTIQUE. L'exclusion d'une insertion est relative à la famille (unicité de la limite). Verdict :
MIRROR_COLLECTIVE_BALANCE = identités prouvées, compensation locale ni exclue ni transportée, aucune contrainte sur `d`.

Sorties : `e225_output.md`, `e225_metrics.json`.
