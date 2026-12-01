# E236 — rigidité des raccords

![E236 — rigidité des raccords](e236_fig_raccords.png)

Script : `../e236_raccord_additive_rigidity.py` (1 s) ; sorties : `e236_output.md`, métriques JSON, données CSV. Paires hors ligne : HYPOTHÉTIQUES, jamais des zéros de ζ.

**Objet.** Transports `τ(M) = M^{β_l−β_e}‖ρ_e‖/‖ρ_l‖` aux trois raccords de la fenêtre (premiers `M₁ < M₂ < M₃`
consécutifs). Résultats historiques repris : E44, E115, E116, E158, E203, E207, E216.

**Mesures.**
- Chaîne authentique de 300 zéros : `τ < 1` partout (maximum 0,9992).
- Produit des transports = `Π M_i^{Δβ_i}‖ρ_a‖/‖ρ_b‖` à 7·10⁻¹⁶.
- Raccord central de même hauteur : renversé (`τ > 1`) ; raccords d'entrée et de sortie orientés.
- Répartition du défaut additif entre les deux écarts : de −3,4 à 1,4, sans loi.
- Transport de signe : 0,512 sur la chaîne ON, 1,000 à même hauteur (lecture de hauteur, vraie aussi pour un double en ligne).
- Monotonie : 0,500.

**Lecture.** Le renversement du raccord central EST la caractérisation du passage de même hauteur ; l'interdire sur tout passage
⟺ RH (`no_sameHeight_iff_riemannHypothesis`). Les égalités de normes d'E116 sont fausses (compilé). Aucune conséquence plus faible
testée ne sépare. Verdict : `E236_RACCORD=CIRCULAR`.
