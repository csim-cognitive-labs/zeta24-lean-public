# Route IV — identités du produit eulérien

![Route IV — identités du produit eulérien](euler_fig.png)

Script : `../e231_e238_euler_product_route.py` (44 s) ; sorties : `euler_route_output.md`, métriques JSON, données CSV. Paires hors ligne : HYPOTHÉTIQUES, jamais des zéros de ζ.

**Objet.** Pour `Re s > 1`, `−ζ'/ζ = Σ Λ(n) n^{−s}`. Pour `σ > 1`, le noyau `t ↦ −ζ'/ζ(σ + it)` est de type positif
(Bochner), et toute somme de Gram à poids positifs est positive (Lean `weighted_gram_nonneg`).

**Mesures.**
- Gram tronqué semi-défini positif pour `Λ` et pour les poids du monde témoin `Λ(n)(n^δ + n^{−δ})`, dont les zéros sont hors
  ligne.
- Matrice exacte `[−ζ'/ζ(σ + i(t_j − t_k))]` semi-définie positive à `σ = 2` et `1,2`, mais avec des valeurs propres NÉGATIVES
  à `σ = 0,75` (−12,8) et `0,55` (−30,1).
- `Re(−ζ'/ζ(0,75 + it))` descend jusqu'à −4,63.

**Lecture.** La positivité eulérienne est vraie pour `W_δ` et ne se transporte pas par prolongement analytique. Ses formes
transportables connues (Weil, Li) sont équivalentes à RH. Verdict : `EULER_PRODUCT_ROUTE=REFUTED`.
