# E224 — loi harmonique des Tours (HarmonicRestoringLaw)

![E224 — loi harmonique des Tours (HarmonicRestoringLaw)](e224_fig_energy.png)

Script : `../e224_harmonic_restoring_law.py` (3 s). Lean : `RHV6Fresh/Terminal/HarmonicRestoringLaw.lean` (FERMÉ, importé).

**Objet.** En coordonnée `t = log x` (abscisse logarithmique, pas un temps), le terme d'un zéro ramené à `√x` est le mode
`e^{dt}e^{iTt}`, `d = β − 1/2`. Démontré dans Lean pour TOUT `(d, T, φ)` : `y'' − 2dy' + (T² + d²)y = 0`, énergie adaptée
`E = (T²/2)e^{2dt}`, `E' = 2dE`, `E' = 0 ⟺ d = 0` ; pour un vrai zéro, `E' = 0 ⟺ radialFactor = 1` (caractérisation).

**Mesures.**
- M1 : équation et énergie vérifiées sur 300 vrais zéros × 5 phases × `d ∈ {0, ±0,1}` (énergie à `8·10⁻¹⁶`).
- M2 : énergie du signal arithmétique EXACT `(ψ(e^t) − e^t)/e^{t/2}` à la fréquence `T_n`, fenêtres glissantes : pente nulle
  (`|d| ≤ 2·10⁻⁴`) aux cinq premières fréquences, `x ≤ 10⁷` (observation).
- M3 : même mesure dans le monde témoin `W_{0,1}` (poids `Λ(n)(n^δ + n^{−δ})`) : `d_mesuré ≈ 0,0714 = δ⟨tanh δu⟩`, la pente
  de la paire miroir `2cosh(δu)`.

**Lecture.** L'énergie harmonique DÉTECTE le déplacement radial (M3) ; dans ζ elle est observée stationnaire (M2) ; aucune
propriété démontrée de ζ ne l'IMPOSE stationnaire. Sa stationnarité pour l'arrivée est le but `:399` lui-même.
Verdict : HARMONIC_ODE_PROVED = TRUE, HARMONIC_ENERGY_IDENTITY_PROVED = TRUE, loi de restauration amont : non trouvée.

Sorties : `e224_output.md`, `e224_metrics.json`.
