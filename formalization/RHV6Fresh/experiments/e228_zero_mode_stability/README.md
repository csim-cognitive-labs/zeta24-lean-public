# E228 — stabilité des modes et théorème spectral

![E228 — stabilité des modes et théorème spectral](e228_fig_modes.png)

Script : `../e228_zero_mode_stability.py` (< 1 s). Lean : `complexMode_bounded_iff`, `zero_mode_bounded_iff_radialFactor`.

**Contrôles.** A autoadjoint : spectre réel. B/C générateur compagnon de l'équation harmonique : valeurs propres `d ± iT`.
D symétrique complexe (`A = Aᵀ`, non autoadjoint) : spectre complexe. E fonction entière paire, réelle sur ℝ, à zéros `±w, ±w̄`
non réels. F construction de Hilbert–Pólya : `diag(γ_n)` (ou toute conjugaison orthogonale) est autoadjoint PARCE QUE les
`γ_n` sont réels — construction circulaire.

**Lecture.** Symétrie, parité, réalité sur l'axe ne suffisent pas ; seule l'autoadjonction pour un produit scalaire défini
positif exclut les modes instables. Dans Lean : un mode est borné sur toute la droite `t = log x` ⟺ `d = 0` (démontré), donc
« mode stable » ⟺ `radialFactor = 1` (caractérisation). Aucun opérateur défini sans les zéros n'est construit. Verdict :
SPECTRAL_MODE_STABILITY = caractérisation démontrée ; aucun opérateur autoadjoint authentique ; fermeture E impossible en l'état.

Sorties : `e228_output.md`, `e228_metrics.json`.
