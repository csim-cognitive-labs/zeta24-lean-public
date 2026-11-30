# E207 — sortie

- Ei vectorisé = mpmath.ei (branche principale) : PASS — écart 2.8e-17
- fond F = li + C coïncide avec mpmath (li, quad) en x = 2, 100, 1e5 : PASS — écart < 1e-9
- canal pi : sum mu(m)/m J0(x^(1/m)) = pi0(x) (identité de Möbius, arithmétique exacte) : PASS — écart max 1.8e-12 sur 3000 points
- canal J : RMS(R_J - S_N) décroît de N = 3 à 300 à 5000 (observation, aucune borne de queue) : PASS — 1.544 > 0.505 > 0.190
- canal pi : RMS(pi0 - Pi_N) décroît de N = 3 à 300 à 5000 (observation) : PASS — 1.553 > 0.506 > 0.191
- zéro 1 : C_k < D_k < C_(k+1) à tout étage (Lean modulationExtremum_mem_cell) : PASS — 49 étages
- zéro 1 : X_k distinct de C_k (|log X_k - log C_k| > 0 à tout étage) : PASS — min 1.04e-01, max 1.11e-01 (pas pi/T = 0.222) ; 49 intersections X_k
- zéro 2 : C_k < D_k < C_(k+1) à tout étage (Lean modulationExtremum_mem_cell) : PASS — 72 étages
- zéro 2 : X_k distinct de C_k (|log X_k - log C_k| > 0 à tout étage) : PASS — min 7.17e-02, max 7.45e-02 (pas pi/T = 0.149) ; 72 intersections X_k
- zéro 3 : C_k < D_k < C_(k+1) à tout étage (Lean modulationExtremum_mem_cell) : PASS — 86 étages
- zéro 3 : X_k distinct de C_k (|log X_k - log C_k| > 0 à tout étage) : PASS — min 6.07e-02, max 6.27e-02 (pas pi/T = 0.126) ; 86 intersections X_k
- b_ρ = −2Re(x^ρ/(ρ log x)) + O(√x/(|ρ|² log² x)) (développement asymptotique de Ei, contrôle) : PASS — max |b − terme principal|·log x/√x = 1.357e-02
- zéro 1 : contacts individuels X_k retrouvés dans le champ collectif (escalier exact, tol 0,1·π/T) (observation) : PASS — 40/49 ; témoin décalé d'un demi-étage 29/49 ; 400 changements de signe du reste propagé dont 311 non appariés
- zéro 2 : contacts individuels X_k retrouvés dans le champ collectif (escalier exact, tol 0,1·π/T) (observation) : PASS — 50/72 ; témoin décalé d'un demi-étage 44/72 ; 450 changements de signe du reste propagé dont 362 non appariés
- zéro 3 : contacts individuels X_k retrouvés dans le champ collectif (escalier exact, tol 0,1·π/T) (observation) : PASS — 66/86 ; témoin décalé d'un demi-étage 56/86 ; 470 changements de signe du reste propagé dont 361 non appariés
- β = 0.3 (synthétique) : déplacement log de C_k constant = (arctan(T/β) − arctan 2T)/T = −log λ : PASS — 1.000e-03 à tout étage
- β = 0.3 : |log λ| dans l'encadrement Lean [|β − 1/2|/(T² + B²), |β − 1/2|/T²] (ContactSensitivity) : PASS — 9.998e-04 ≤ 1.000e-03 ≤ 1.001e-03
- β = 0.7 (synthétique) : déplacement log de C_k constant = (arctan(T/β) − arctan 2T)/T = −log λ : PASS — -9.992e-04 à tout étage
- β = 0.7 : |log λ| dans l'encadrement Lean [|β − 1/2|/(T² + B²), |β − 1/2|/T²] (ContactSensitivity) : PASS — 9.961e-04 ≤ 9.992e-04 ≤ 1.001e-03
- paire OFF − double ON est d'ordre d² (courbure) : rapport rms(d = 0,2)/rms(d = 0,1) ≈ 4 : PASS — rapport 5.06
- Test 1 : restitution exacte de (β, T) par deux contacts consécutifs (ε = 0) : PASS — identité vérifiée sur les trois zéros
- Test 1 : sensibilité — erreur ε (relative au pas π/T) sur log C_(k+1) : amplification |Δβ|/ε croissante avec T (observation) : PASS — |Δβ|/ε à ε = 1e-6 : 1177.2, 2675.2, 3811.4 (zéros 1, 2, 3)
- Test 2 : restitution aveugle séquentielle des trois premières hauteurs depuis le seul comptage (observation) : PASS — T̂ = 14.1360 (err 1.3e-03), β̂ = 0.497; T̂ = 21.0256 (err 3.6e-03), β̂ = 0.504; T̂ = 25.0116 (err 7.7e-04), β̂ = 0.501
- Test 3 : l'erreur sur β du zéro 1 décroît quand le complément retiré passe de 0 à 4999 zéros (numérique, queue non bornée) : PASS — N = 1 : β̂ = 0.4968; N = 3 : β̂ = 0.4986; N = 300 : β̂ = 0.4985; N = 5000 : β̂ = 0.4999
- Test 4a : relabel k → k+1 : l'ensemble des contacts est le même (l'indice d'étage n'est lu que par un ancrage) : PASS — identité ; le numéro d'étage n'est pas une donnée de la courbe
- Test 4b : contacts non consécutifs pris pour consécutifs : hauteur repliée T/2 : PASS — T lu = 7.067363 = T/2
- Test 4c : paramètres compatibles avec les 48 contacts C_k du zéro 1 à la tolérance ε en log (grille, observation) : PASS — ε = 0.001 : β ∈ [0.2750000000000001, 0.7250000000000002]; ε = 0.01 : β ∈ [0.02, 0.9800000000000002]; ε = 0.05 : β ∈ [0.02, 0.9800000000000002]
- Test 5 : transitions grammaticales (classes mod 6 des écarts) identiques — elles ne lisent que les premiers : PASS — 0 modification par construction (fonction du rang seul, Lean pointed_primes_rank_only)
- Test 5 : seuls changent les lectures dépendant de la paire substituée (comptage +1 vs simple, = double ; cellules) : PASS — d = 0.05 : 9 premiers changent de cellule (membre bas), rms ΔJ paire−double 1.57e-02; d = 0.1 : 20 premiers changent de cellule (membre bas), rms ΔJ paire−double 6.66e-02; d = 0.2 : 37 premiers changent de cellule (membre bas), rms ΔJ paire−double 3.37e-01
- Test 6 : le facteur de phase |cos(T log p_n)| est non corrélé à l'écart et à sa classe (information de position, pas d'écart) : PASS — zéro 1 : corr -0.007; zéro 2 : corr +0.006; zéro 3 : corr -0.013
- Test 6 : un déplacement β = 1/2 → 0,3 (synthétique) change le statut « contient un contact X » de peu d'écarts : PASS — zéro 1 : 26/9591; zéro 2 : 32/9591; zéro 3 : 28/9591
- Test 7 : contre-modèle du système réduit — une paire 1/2 ± d remplaçant ρ₁ avec complément redéfini reproduit J₀ et respecte la seule borne d'exposant 1 : PASS — d = 0.1 : complément redéfini rms 0.243 contre réel 0.184; d = 0.25 : complément redéfini rms 0.728 contre réel 0.184
- Test 7 : contre-modèle Lean du système réduit des contacts (reducedContactSystem_not_identifying, ContactSensitivity) : PASS — toute β ∈ ]0, 1/2] satisfait fenêtre de phase, λ ∈ [1, e^(1/(2T²))[, décalage et enveloppe sous la ligne

33 PASS, 0 FAIL, 366 s
