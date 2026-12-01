# E214 — sortie

8 PASS, 0 FAIL

fraction support ordonné : 1.0000

- PASS ON consécutifs : A_{n+1}/A_n indépendant de x (299 passages, x ∈ [1e−12, 1e12])
- PASS ON consécutifs : |ρ_n|/|ρ_{n+1}| < 1 (la hauteur monte)
- PASS arrivées basses : inclusion sur x ≥ 1 (donc sur tous les premiers) vraie dès le support ordonné
- PASS arrivées basses : support ordonné sur la quasi-totalité des cas (lecture de hauteur)
- PASS arrivées basses : x* < 1 partout où le support est ordonné (l'évasion vit dans 0 < x < 1, sans premier)
- PASS arrivées basses : captivité au raccord vraie pour toute d (aveugle)
- PASS arrivées basses : égalité des rapports aux deux raccords fausse pour toute d > 0 (⟺ d = 0)
- PASS x → 0+ : le rapport d'une arrivée basse diverge (1e−30 : > 1e2)

## Candidats

- enroulement des contacts k ≥ 1 : aveugle
- captivité au raccord (énergie au premier partagé) : aveugle
- orientation du raccord : aveugle
- charge de la grammaire (rang + 1, mod 6) : aveugle
- progression du premier partagé : aveugle
- inclusion sur x ≥ 1 / sur les premiers : aveugle
- invariance d'amplitude (rapport constant en x) : ⟺ d = 0
- égalité des rapports en deux raccords : ⟺ d = 0
- inclusion sur 0 < x ≤ 1 : ⟺ d = 0
