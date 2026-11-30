# E225 — sortie

- identités cosh / sinh (exponentielles normalisées) : PASS — 8.7e-16
- |paire|² = |u+|² + |u−|² + 2 Re(u+ conj u−) (dénominateurs exacts) : PASS — 
- terme croisé constant en t, = 2 Re(1/(ρ+ conj ρ−)) > 0 : aucune compensation INTERNE à la paire : PASS — 7.578e-04
- t → ±∞ : |paire| ~ cosh(dt)·2/|ρ| des DEUX côtés (le membre bas domine en x → 0⁺) : PASS — rapports 1.0000, 1.0000
- parties réelle et imaginaire : même enveloppe que le module (oscillation à la fréquence T) : PASS — 0.9871
- compensation libre (300 modes ON, coefficients réels libres, 600 paramètres), paire d = 0,1 : insertion à T', u ∈ [2.3,9.2] : résidu relatif dedans 0.971, dehors 1.013; insertion à T', u ∈ [6.9,13.8] : résidu relatif dedans 0.971, dehors 1.118; remplacement du zéro 10, u ∈ [2.3,9.2] : résidu relatif dedans 0.168, dehors 0.555; remplacement du zéro 10, u ∈ [6.9,13.8] : résidu relatif dedans 0.207, dehors 0.523
- insertion à une fréquence nouvelle : non compensée par les modes ON de fréquences fixées (résidu dedans > 0,9 ; séparation des fréquences = unicité spectrale, déjà compilée) : PASS — 
- remplacement à la même hauteur : défaut d'ordre d² largement absorbé sur la fenêtre (dedans < 0,5), dégradé hors de la fenêtre (dehors > dedans) : compensation locale ni exclue ni transportée : PASS — 
