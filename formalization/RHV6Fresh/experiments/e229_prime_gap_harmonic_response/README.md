# E229 — réponse harmonique sur les écarts premiers

![E229 — réponse harmonique sur les écarts premiers](e229_fig_gaps.png)

Script : `../e229_prime_gap_harmonic_response.py` (1 s), 78 497 écarts `p ≤ 10⁶`.

**Objet.** `Δ_{ρ,n} = (p_{n+1}^ρ − p_n^ρ)/ρ = ∫ t^{ρ−1}` (Lean `gapVariation_eq_integral`), canal de comptage
`b_ρ = −2Re Ei(ρ log x)` (conventions d'E204/E220). Modes à la hauteur `T_1` : ON, amplifié `d = +0,1`, amorti `d = −0,1`
(HYPOTHÉTIQUES), paire miroir.

**Mesures.** Identité intégrale à `3·10⁻¹⁰` ; pente de `log(|Δ|√p/g)` contre `log p` : `+0,0001`, `+0,1000`, `−0,0999` ; paire :
`2cosh(d log p)` exactement (médiane `< 10⁻⁴`) ; canal de comptage dans l'enveloppe `2p^{β−1}g/log p` sur 1000 écarts (0
dépassement) ; rapport OFF/ON croissant comme `p^d`.

**Lecture.** La réponse sur les écarts est un DÉTECTEUR exact de `d`, signal aval ; elle ne contredit aucune propriété amont
démontrée (il n'y en a pas). L'incrément d'un écart est collectif (E220) : un mode isolé ne le porte pas. Verdict :
PRIME_GAP_RESPONSE = détecteur exact, aucune contrainte.

Sorties : `e229_output.md`, `e229_metrics.json`.
