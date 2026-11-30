# E221 — sortie

- (P) paire − double ON est d'ordre 2 en d (x = 1e+03) : rapport 2d/d ≈ 4 (correction d²log²x) : PASS — rapport 4.00478
- (P) paire − double ON est d'ordre 2 en d (x = 1e+05) : rapport 2d/d ≈ 4 (correction d²log²x) : PASS — rapport 4.01328
- horizon (P) où l'enveloppe du défaut paire − double dépasse le RMS de troncature C_5000 d'E220 : d=0.01: 10^7.71, d=0.05: 10^5.22, d=0.1: 10^4.18, d=0.25: 10^2.81
- compensation libre (300 coefficients réels, fenêtre [10^3, 2·10^4]) : I insertion d=0.01 : résidu 0.654 dedans, 1.549 dehors ; R remplacement d=0.01 : résidu 0.001 dedans, 0.004 dehors ; I insertion d=0.05 : résidu 0.647 dedans, 1.522 dehors ; R remplacement d=0.05 : résidu 0.016 dedans, 0.080 dehors ; I insertion d=0.1 : résidu 0.629 dedans, 1.463 dehors ; R remplacement d=0.1 : résidu 0.045 dedans, 0.202 dehors ; I insertion d=0.25 : résidu 0.572 dedans, 1.330 dehors ; R remplacement d=0.25 : résidu 0.103 dedans, 0.411 dehors
- H2 sur fenêtre : une compensation libre réduit le défaut dans la fenêtre d'ajustement (résidu < 1) : PASS — 
- H2 non transportée : hors de la fenêtre le résidu reste d'ordre 1 ou plus (> 0,5) pour l'insertion : PASS — 
- annulation par écart (300 zéros, 2999 premiers écarts) : |Σ Δb_j| / Σ |Δb_j| médiane 0.043, quantiles 10/90 % 0.009 / 0.111 — compensations fortes et variables
- signes individuels par écart : fraction positive médiane 0.507 (min 0.417, max 0.603)
- la somme collective compense fortement écart par écart (annulation médiane < 0,3) : PASS — 
