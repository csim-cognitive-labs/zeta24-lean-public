# E229 — sortie

- Δ_{ρ,n} = ∫ t^{ρ−1} sur 20 écarts (quadrature) : PASS — 2.7e-10
- pente de log(|Δ|√p/g) contre log p (p > 1000) : ON d = 0 +0.0001, amplifié d = +0,1 +0.1000, amorti d = −0,1 -0.0999
- réponse par écart = détecteur exact de d (pentes 0, +0,1, −0,1 à 0,005 près) : PASS — 
- paire miroir : réponse normalisée ≈ 2cosh(d log p) (écart relatif médian < 2 %, p > 10⁴) : PASS — 0.0000
- canal de comptage : |Δb_{ρ,n}| ≤ 2 max(p_n^{β−1}, p_{n+1}^{β−1}) g_n / log p_n (enveloppe de PrimeGapLedger) sur 1000 écarts : PASS — 0 dépassement(s)
- canal de comptage : rapport OFF/ON des enveloppes croît comme p^d (observation sur l'enveloppe, pas sur chaque écart) : PASS — 
