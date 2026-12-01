# E349 — validation a posteriori

- non_circularite_statique : PASS — le producteur ne contient aucune référence aux zéros publiés
- frequences_zeta_5000_au_moins_cinq : PASS — 5/5 fréquences à moins de 0,05 d'une hauteur publiée : m1→z1 |Δ|=0.0001; m2→z2 |Δ|=0.0023; m3→z3 |Δ|=0.0046; m4→z4 |Δ|=0.0049; m5→z5 |Δ|=0.0090
- beta_ajustement : MESURE — écart |β̂ − 1/2| de l'ajustement par mode : 0.0016, 0.0049, 0.0069, 0.0074, 0.0015
- beta_deux_rencontres : MESURE — écart |médiane(β̂_k) − 1/2| par mode : 0.3663, 0.5322, 0.2743, 0.9706, 0.0828
- marge_par_mode : MESURE — marge médiane |β̂_k − 1/2| (modes identifiés) : 1.2119, 4.3311, 3.5946, 7.9065, 9.7464 ; q90 : 2.1427, 20.0225, 12.9442, 22.0834, 24.4158
- avenir_sur_un_demi_tour : MESURE — rapport médian |Δavenir|/|propre| par demi-tour (modes identifiés) : 0.284, 0.379, 0.581, 1.039, 0.918
- alternance_des_rencontres : MESURE — fraction de demi-tours à signes alternés : 1.00, 0.91, 0.77, 0.70, 0.72
- convergence_marge : MESURE — 128 écarts : m1 1.3922, m2 3.6081, m3 5.0249 | 500 écarts : m1 2.4758, m2 4.1132, m3 3.7012 | 1000 écarts : m1 1.5207, m2 5.5219, m3 4.6692 | 2000 écarts : m1 1.1653, m2 4.0432, m3 3.3354 | 5000 écarts : m1 1.2119, m2 4.3311, m3 3.5946
- marge_mode1_contre_horizon : MESURE — décroissance (facteur 1,5 toléré) : False ; marge médiane du mode 1 ne croît pas (facteur 1,5 toléré) de 128 à 5000 écarts
- temoin_deux_signaux_par_frequence : MESURE — 7 fréquence(s) extraite(s) deux fois dans le témoin (paire miroir attendue) ; zêta : 0 (doublons parasites près de 25 : ce test n'est PAS discriminant tel qu'implémenté)
- derive_du_rapport_par_demi_tour : MESURE — pente médiane |dβ̂_k/du| : zêta 0.1413, témoin 0.0850 ; β̂ témoin (ajustement) : 0.612, 0.619, 0.619, 0.621, 0.373, 0.374, 0.365, 0.610, 0.319, 0.354
- portee : MESURE — l'inversion exacte à deux rencontres sur 5000 écarts est une MESURE finie : elle identifie β de chaque signal authentique à la marge près ; elle ne démontre pas que cette valeur est un demi ; la marge est bornée par la différence de l'avenir (signaux non extraits + queue) sur un demi-tour, dont aucune borne démontrée d'exposant < 1 n'existe (identification ≠ exclusion)

TOTAL {'PASS': 2, 'FAIL': 0, 'MESURE': 10}
