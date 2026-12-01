# E334 -- journal des controles

Duree : reconstruction 307 s, validation 1 s.

**23 PASS, 6 FAIL** sur 29 controles.

| id | statut | detail |
|---|---|---|
| I1 | PASS | aucune occurrence de odlyzko / zetazero / zeta / ζ dans common.py, reconstruct.py |
| I2 | PASS | aucune fonction mpmath interdite appelee (9 piegees) |
| I3 | PASS | aucun fichier de donnees ouvert pendant la reconstruction (771 ouvertures, aucune interdite) |
| I4 | PASS | empreintes des entrees enregistrees : sha256(premiers<=1e8)=a7eead5377c738f5... |
| A0 | PASS | moteur de Taylor contre somme directe (X=1e5, 41 tau) : erreur relative 9.92e-14 |
| A1 | PASS | modele de pics gaussiens exacts : residu relatif median des amas 2.74e-07 |
| A2 | PASS | phase des coefficients mediane |psi|=1.30e-07, |m-1|=1.50e-07 (normalisation cos(Tu), signe -1/2 coherents) |
| A3 | PASS | Hann contre gaussienne (30 premieres) : ecart median 3.82e-04 (< sigma_tau/10) |
| J1 | FAIL | tau_1..10 stables : max|tau(1e6)-tau(1e8)|=1.58e-08, max|tau(1e7)-tau(1e8)|=2.21e-08 |
| J2 | PASS | [a posteriori] plancher de precision atteint des X=1e6 : max|dtau| 1e4:6.6e-05, 1e5:1.1e-07, 1e6:1.6e-08, 1e7:2.2e-08 |
| E1 | PASS | pente d'amplitude par fenetres nulle a 3 ecarts-types (max |d|=6.94e-10) |
| E2 | PASS | accord des deux estimateurs de d (pente multi-fenetres / pente de phase fenetre pleine) |
| B1 | PASS | sigma=0.6, pole soustrait : 37/37 frequences de A retrouvees a 0.4 pres |
| C1 | FAIL | [v1] 4/10 premieres frequences de A parmi les 10 modes, ecart max 4.67e-02 |
| C2 | FAIL | [v1] |gamma-1/2| median 0.064 |
| C3 | FAIL | [v1] coherence par fenetres : etendue mediane tau 0.591, gamma 0.592 |
| C4 | FAIL | [v2, a posteriori] modes extraits sur des frequences de A : 9/10 a 0.05 pres (ecart median 1.7e-03) |
| C5 | PASS | [v2] |gamma-1/2| median 0.000, max 0.093 |
| C6 | FAIL | [v2] coherence par 3 fenetres : etendue mediane tau 0.117, gamma 0.039 |
| D1 | PASS | inversion T = pi/log(C+/C-) restitue tau_hat (identite) : ecart 5.3e-13 |
| D2 | PASS | le mode brut reconstruit touche son enveloppe aux contacts (identite) : 2.8e-16 |
| D3 | PASS | phase brute mesuree -> beta par inversion, 10 premieres : max|beta-1/2|=2.60e-05 |
| D4 | PASS | contacts distincts des zeros de densite, decalage = -arctan(beta/T)/T : ecart max 3.9e-08 |
| H1 | PASS | residu par ecart decroissant avec K : K=0:0.753, K=1:0.752, K=3:0.752, K=10:0.750, K=30:0.747, K=50:0.743, K=100:0.737, K=106:0.736 |
| G1 | PASS | convergence : sup ecarts 0.212 -> 0.071, aux evenements (demi-saut) 0.041 -> 0.008 |
| V0 | PASS | signe/normalisation : max|N_reconstruit - N_predit(hauteurs publiees, beta=1/2)| = 1.73e-07 |
| V1 | PASS | 3 premieres : 3/3 (err max 1.3e-08) ; 10 : 10/10 (err max 1.3e-08) ; 100 : 100/100 (err mediane 1.3e-08) |
| V2 | PASS | composantes parasites (|ecart|>0.5) : 0 ; hauteurs publiees manquees dans la plage : 0/105 |
| V3 | PASS | beta_hat - 1/2 : 10 premieres max 1.4e-08, mediane (bien appariees) 1.6e-08 |
