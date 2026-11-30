# E349 — validation a posteriori

- non_circularite_statique : PASS — le producteur ne contient aucune référence aux zéros publiés
- frequences_zeta_5000_au_moins_cinq : PASS — 7/12 fréquences à moins de 0,05 d'une hauteur publiée : m1→z1 |Δ|=0.0009; m2→z2 |Δ|=0.0013; m3→z3 |Δ|=0.0277; m4→z4 |Δ|=0.0021; m5→z5 |Δ|=0.0033; m6→z3 |Δ|=0.4364; m7→z3 |Δ|=0.0044; m8→z6 |Δ|=0.0155; m9→z3 |Δ|=0.5059; m10→z3 |Δ|=0.8450; m11→z3 |Δ|=0.3385; m12→z3 |Δ|=0.1909
- beta_ajustement : MESURE — écart |β̂ − 1/2| de l'ajustement par mode : 0.0009, 0.0046, 0.0199, 0.0049, 0.0019, 0.1235, 0.1301, 0.0125, 0.1571, 0.0814, 0.1347, 0.1310
- beta_deux_rencontres : MESURE — écart |médiane(β̂_k) − 1/2| par mode : 0.1723, 1.7587, 0.1466, 0.0394, 0.6949, 1.7204, 2.0489, 0.4794, 2.6565, 1.0464, 0.7750, 1.4489
- marge_par_mode : MESURE — marge médiane |β̂_k − 1/2| (modes identifiés) : 0.7393, 4.7267, 4.4001, 6.9967, 10.8465, 6.5628, 10.6994 ; q90 : 2.2990, 17.3093, 15.1893, 28.5609, 27.2207, 13.4924, 39.4825
- avenir_sur_un_demi_tour : MESURE — rapport médian |Δavenir|/|propre| par demi-tour (modes identifiés) : 0.250, 0.321, 0.461, 0.815, 1.097, 1.461, 1.878
- alternance_des_rencontres : MESURE — fraction de demi-tours à signes alternés : 1.00, 0.87, 0.81, 0.73, 0.77, 0.58, 0.61
- convergence_marge : MESURE — 128 écarts : m1 1.3922, m2 3.6081, m3 5.0249 | 500 écarts : m1 2.4758, m2 4.1132, m3 3.7012 | 1000 écarts : m1 1.5207, m2 5.5219, m3 4.6692 | 2000 écarts : m1 1.1653, m2 4.0432, m3 3.3354 | 5000 écarts : m1 0.7393, m2 4.7267, m3 4.4001
- marge_mode1_contre_horizon : MESURE — décroissance (facteur 1,5 toléré) : False ; marge médiane du mode 1 ne croît pas (facteur 1,5 toléré) de 128 à 5000 écarts
- temoin_deux_signaux_par_frequence : MESURE — 10 fréquence(s) extraite(s) deux fois dans le témoin (paire miroir attendue) ; zêta : 6 (doublons parasites près de 25 : ce test n'est PAS discriminant tel qu'implémenté)
- derive_du_rapport_par_demi_tour : MESURE — pente médiane |dβ̂_k/du| : zêta 0.0433, témoin 0.0830 ; β̂ témoin (ajustement) : 0.619, 0.619, 0.619, 0.621, 0.351, 0.354, 0.329, 0.610, 0.299, 0.365, 0.335, 0.290
- portee : MESURE — l'inversion exacte à deux rencontres sur 5000 écarts est une MESURE finie : elle identifie β de chaque signal authentique à la marge près ; elle ne démontre pas que cette valeur est un demi ; la marge est bornée par la différence de l'avenir (signaux non extraits + queue) sur un demi-tour, dont aucune borne démontrée d'exposant < 1 n'existe (identification ≠ exclusion)

TOTAL {'PASS': 2, 'FAIL': 0, 'MESURE': 10}
