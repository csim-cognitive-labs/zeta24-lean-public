# E228 — sortie

- A : H = Hᵀ réel ⟹ spectre réel : PASS — 
- B amorti d = −0,1 : générateur compagnon, valeurs propres d ± iT : PASS — -0.1000+14.1347j, -0.1000-14.1347j
- C amplifié d = +0,1 : générateur compagnon, valeurs propres d ± iT : PASS — 0.1000+14.1347j, 0.1000-14.1347j
- ON d = 0 : générateur compagnon, valeurs propres d ± iT : PASS — 0.0000+14.1347j, 0.0000-14.1347j
- D : A = Aᵀ complexe (symétrique, non autoadjoint) : spectre complexe : PASS — max |Im λ| 15.67
- E : f(z) = (z² − w²)(z² − w̄²) e^{−z²} : paire, réelle sur ℝ, zéros ±w, ±w̄ non réels : PASS — coefficients [  1.       0.     -17.68     0.      83.9056]
- F : diag(γ_n) autoadjoint et de spectre {γ_n} ; avec un γ complexe il cesse de l'être (construction circulaire) : PASS — 
- F : toute famille réelle finie est le spectre d'une matrice symétrique réelle (conjugaison orthogonale) : l'existence d'un opérateur de spectre {γ_n} ne démontre rien tant qu'il n'est pas défini sans les γ_n : PASS — 
