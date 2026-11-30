# E227 — restauration radiale par l'équation fonctionnelle

![E227 — restauration radiale par l'équation fonctionnelle](e227_fig_restoring.png)

Script : `../e227_functional_equation_restoring_constraint.py` (7 s). Lean : `shiftedCompleted_one_sub`,
`shiftedCompleted_zero_shift` (contre-modèle), `completedRiemannZeta_one_sub` (Mathlib).

**Objet.** `F(d, T) = ξ(1/2 + d + iT)` : `F(d, T) = F(−d, −T)`, `conj F(d, T) = F(d, −T)`, donc `|F(d, T)| = |F(−d, T)|`.
Force radiale `R(d, T) = ∂_d log|F| = Re ξ'/ξ = Σ_ρ (σ − β)/|s − ρ|²` (Hadamard, vérifiée à `10⁻⁴` avec 5000 zéros).

**Mesures.** ζ : `R > 0` sur la grille `d ∈ [0,02 ; 0,75]`, `T ∈ [5 ; 60]`, et `|ξ|` croissante en `σ` ; contre-modèle
`F_δ = ξ(s − δ)ξ(s + δ)` : MÊME équation fonctionnelle, réel sur la ligne, et `R_δ = −17,8 < 0` juste sous le zéro décalé.

**Lecture.** La « restauration » (`R > 0` sur `Re s > 1/2`) est le critère de Lagarias (1999), ÉQUIVALENT à RH ; la monotonie
de `|ξ|` (Sondow–Dumitrescu 2010) aussi. L'équation fonctionnelle seule ne la donne pas (contre-modèle minimal `F_δ`).
Verdict : FUNCTIONAL_RESTORATION = identité de restauration trouvée, ⟺ RH ; non démontrée ; contre-modèle conservé.

Sorties : `e227_output.md`, `e227_metrics.json`.
