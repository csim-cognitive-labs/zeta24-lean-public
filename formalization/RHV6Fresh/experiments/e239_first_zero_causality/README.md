# E239 — premier zéro et engagement initial

![E239 — Ξ, noyau de Fourier, comptage, contributions des trois premiers zéros](e239_fig.png)

Script : `e239_first_zero_causality.py` (29 s) ; sorties : `e239_output.md`, `e239_metrics.json`, `e239_windows.csv` (27 lignes :
fenêtres début / milieu / fin × 12 / 24 / 36 premiers × zéros 1, 2, 3). Sonde Lean hors build : `ProbeE239_FirstZero.lean`
(journal `ProbeE239_FirstZero.out.txt`).

**Mesuré (13 PASS).**
- `Ξ(t) = ξ(1/2 + it)` est réelle ; trois changements de signe sur `]0, 30]`, aux trois premiers zéros (écart < 1e−9).
- Représentation de Fourier `Ξ(t) = 4∫_0^∞ Φ(u)cos(tu)du` vérifiée à 1e−12 ; noyau `Φ > 0`. La positivité d'un noyau n'impose
  pas des zéros réels (E226), elle ne donne aucune cause locale.
- `θ(t)/π + 1 < 1/2` sur `[1,5 ; 14]`, `= 0,4497` en `T₁` ; `|S(T)| < 1` sur `[1, 30]` (observation, aucune borne générale).
- Premier zéro simple : `Z'(T₁) = 0,79316`. Comptage démontré dans Lean : `N(15) = 1`, `N(22) = 2`, `N(28) = 3`.
- Amplitudes ON `2/|ρ_n|` strictement décroissantes (5000 zéros) ; part du premier dans `Σ_{n≤5000} 1/|ρ|²` : 0,2186.
- Canal `J` (5000 zéros, `x ≤ 10⁴`) : résidu max 0,250, RMS 0,0428 (troncature non certifiée).
- Trois mesures par fenêtre (signée, absolue, réduction de l'erreur) : le zéro 1 dépasse le zéro 2 en contribution absolue sur
  6 fenêtres sur 9 seulement ; chacun des trois premiers zéros réduit l'erreur sur les 27 cas ; sur tout `x ≤ 10⁴` le retrait du
  zéro 1 dégrade le RMS de 0,742, du zéro 2 de 0,497, du zéro 3 de 0,400. Part absolue du zéro 1 parmi les 5000 : 0,5 % à 2,7 %
  selon la fenêtre. `|b₁|/li` décroît de 1,4·10⁻² à 1,1·10⁻³.

**Lecture.** Aucun pourcentage universel : la part du premier zéro dépend de la fenêtre. La position du premier zéro est fixée
par `Ξ` entière (comptage et changement de signe), sans cause locale isolée. Les propriétés du premier événement (ON, simple,
mode borné, courant réduit plat, aucun prédécesseur) sont individuelles ; leur transmission au zéro suivant est le test C/E
d'E240, une caractérisation du but. Contre-modèles : `regimeWitness`, `Λ(s − δ)Λ(s + δ)`.

Verdict : `FIRST_ZERO_CAUSE = Ξ entière (comptage certifié), aucune cause locale ; FIRST_ZERO_ARITHMETIC_SHARE = dépendante de la
fenêtre ; invariant transmissible : aucun`.
