# EULER_ROUTE — sortie

- Gram eulérien tronqué (N = 20000), σ = 1.5, poids Λ : semi-défini positif : PASS — valeur propre min 1.639e-01
- Gram eulérien tronqué (N = 20000), σ = 1.6, poids Λ(n)(n^δ + n^−δ), δ = 0.1 (monde témoin, zéros hors ligne) : semi-défini positif : PASS — valeur propre min 2.072e-01
- Gram eulérien tronqué (N = 20000), σ = 1.75, poids Λ(n)(n^δ + n^−δ), δ = 0.25 (monde témoin, zéros hors ligne) : semi-défini positif : PASS — valeur propre min 1.704e-01
- σ = 2 et σ = 1,2 : matrice [−ζ'/ζ(σ + i(t_j − t_k))] hermitienne semi-définie positive (Bochner, domaine de convergence) : PASS — min 5.73e-03 ; 1.93e+00
- σ = 0,75 et 0,55 (bande critique, prolongement) : la matrice a des valeurs propres NÉGATIVES — la positivité ne se transporte pas par prolongement analytique : PASS — min -1.28e+01 ; -3.01e+01
- Re(−ζ'/ζ(0,75 + it)) prend des valeurs négatives sur [0, 50] (le pôle et les zéros dominent) : PASS — min -4.628
- monde témoin W_δ = ζ(s−δ)ζ(s+δ) : −W'/W = Σ Λ(n)(n^δ + n^{−δ}) n^{−s} à poids positifs (shiftedWorld_weight_ge) : même positivité de Gram pour σ > 1 + δ, zéros hors ligne : la positivité eulérienne ne sépare pas (E153)
- formes de positivité équivalentes à RH (Weil, Li, Lagarias) : non réintroduites
