# E233 — sortie

- décomposition |S|² = Σ|u_k|² + six battements (identité, précision machine) : PASS — 1.4e-13
- battement miroir e–l : ‖x^{ρ_e}‖‖x^{ρ_l}‖ = x pour toute d (mirror_beat_modulus) : PASS — 2.2e-15
- somme des modules de la paire = 2√x cosh(d log x) (pair_modulus_sum) : PASS — 1.7e-15
- énergie paire en la profondeur : E(d) = E(−d) (échange e ↔ l) : PASS — 1.7e-15
- écart à la configuration double d'ordre d² : ΔE(0,01)/ΔE(0,005) ∈ [3,5 ; 4,5] : PASS — médiane 4.003
- battement e–l : fréquence nulle, exposant 1, pour toute profondeur (aucune lecture radiale) : PASS — 
- battements de fréquence non nulle : changements de signe sur une fenêtre de deux écarts : médiane 0, max 4 ; le signe sur la fenêtre est celui de la phase de départ (fonction de T, pas de d)
- rang de la matrice des six battements sur [p, r] (p = 547) : 6 (sur 6 ; e–l constant à x près)
- contrôle « paire + compensation libre » : restitution exacte des deux écarts (par construction) : PASS — 
- contrôle « paire + complément authentique » : NON VÉRIFIÉ — le complément des autres Tours n'est ni calculé exactement (somme infinie) ni borné rigoureusement dans le canal brut (aucune borne compilée ; seule la borne linéaire lissée existe) ; aucune conclusion n'est tirée de ce cas
