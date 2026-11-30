# E240 — sortie

- J = Im(ū u') = T e^{2dt} (dérivée numérique, 200 tirages) : PASS — erreur relative max 6.75e-09
- Q = K₂/K₁ = e^{2(d₂ − d₁)t} : PASS — 
- A — pour toute profondeur d ∈ {0,01 … 0,4} et tout passage testé, la grille d'arrivée est admissible (contacts = ligne × λ, 1 ≤ λ < e^{1/(2T²)}) : enroulement et phase n'imposent rien au courant : PASS — 20 cas
- B — Q = 1 en un contact C_k > 1 du départ ⟺ d = 0 : Q(C_0) ≠ 1 dans tous les cas hors ligne : PASS — 
- C — Q(C_0) ≠ Q(C_1) dès d ≠ 0 ; variation relative = 1 − e^{−2dπ/T_e} exactement : PASS — d = 0,1 : ['4.35e-02', '1.25e-02', '2.65e-03', '1.16e-03']
- D — Q non constant pour d ≠ 0 : strictement décroissant en t (currentRatio_strictMono, d₂ < d₁) : PASS — 
- lisibilité : entre deux contacts consécutifs la variation relative de Q est ≈ 2dπ/T_e (T₃₀₀ ≈ 541 : 1,2·10⁻³ à d = 0,1) ; le test C est un détecteur, il ne fournit pas l'égalité
- E — passages authentiques (299, données ON) : Q(C_0) = Q(C_1) = 1 : PASS — 
- E est CIRCULAIRE comme fermeture : l'égalité observée découle de d = 0 sur les données (comptage certifié), et contact_current_transport_iff montre qu'elle ÉQUIVAUT au but radialFactor = 1 ; aucun théorème ne la fournit avant l'arrivée
- sonde ProbeE240_TwoContactCurrent : le but :399 est réécrit exactement en currentRatio(d_e, d_l)(log C_0) = currentRatio(d_e, d_l)(log C_1) ; aucune hypothèse du contexte ne le ferme
