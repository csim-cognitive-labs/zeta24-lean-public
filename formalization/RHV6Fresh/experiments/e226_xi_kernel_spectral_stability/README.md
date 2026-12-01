# E226 — noyau de Fourier de Ξ

![E226 — noyau de Fourier de Ξ](e226_fig_kernel.png)

Script : `../e226_xi_kernel_spectral_stability.py` (18 s, mpmath 30 chiffres).

**Noyau** (Riemann ; Titchmarsh, *The Theory of the Riemann Zeta-Function*, §2.16) : `Ξ(z) = 2∫_0^∞ Φ(u)cos(zu)du`,
`Φ(u) = 2Σ_n (2π²n⁴e^{9u/2} − 3πn²e^{5u/2})exp(−πn²e^{2u})`. Normalisation VÉRIFIÉE contre `½s(s−1)π^{−s/2}Γ(s/2)ζ(s)` à
`3·10⁻³¹` près ; la transformée s'annule aux hauteurs publiées.

**P1 (positivité, parité, décroissance)** : vraies (grille). **Contre-modèles** ayant ces trois propriétés et des zéros NON
réels :
- `e^{−u²}(1 + ½cos 6u)` : transformée `√π e^{−z²/4}(1 + a e^{−b²/4}cosh(bz/2))`, `> 0` sur ℝ, zéros exacts
  `(2/b)(±arccosh C + iπ(2k+1))` ;
- `K_δ = (Φe^{δu}) ∗ (Φe^{−δu})` (monde `W_δ`) : `> 0`, pair, transformée `Ξ(z − iδ)Ξ(z + iδ)`, zéros `γ ± iδ` (côté `s` :
  `1/2 ∓ δ + iγ`) ;
- de Bruijn–Newman `e^{tu²}Φ`, `t < 0` : `> 0`, pair, zéros non réels pour tout `t < 0` (Rodgers–Tao 2018, `Λ ≥ 0` ; cité).

**P2 (opérateur symétrique)** : aucun opérateur explicitement défini, de domaine et produit scalaire précis, dont le spectre
serait démontré égal aux `γ_n` n'est connu (voir E228). **P3 (stabilité des fréquences)** : la seule forme connue qui la
donnerait (hyperbolicité de tous les polynômes de Jensen de Ξ, Pólya ; démontrée pour chaque degré à partir d'un rang,
Griffin–Ono–Rolen–Zagier 2019) est ÉQUIVALENTE à RH. Verdict : XI_KERNEL_PROPERTY = positivité/parité/décroissance prouvées
numériquement et insuffisantes (contre-modèles) ; aucune propriété du noyau démontrée n'implique des fréquences réelles.

Sorties : `e226_output.md`, `e226_metrics.json`.
