# E237 — sortie

- meilleur résidu relatif dans la fenêtre (K ≤ 200) : j=2 d=0.1 U=2: 1.9e-01; j=2 d=0.1 U=4: 9.9e-01; j=2 d=0.1 U=8: 1.0e+00; j=2 d=0.25 U=2: 1.8e-01; j=2 d=0.25 U=4: 9.9e-01; j=2 d=0.25 U=8: 1.0e+00; j=10 d=0.1 U=2: 1.6e-02; j=10 d=0.1 U=4: 1.0e+00; j=10 d=0.1 U=8: 1.0e+00; j=10 d=0.25 U=2: 1.5e-02; j=10 d=0.25 U=4: 9.9e-01; j=10 d=0.25 U=8: 9.9e-01; j=100 d=0.1 U=2: 1.1e-06; j=100 d=0.1 U=4: 9.3e-01; j=100 d=0.1 U=8: 9.7e-01; j=100 d=0.25 U=2: 1.0e-06; j=100 d=0.25 U=4: 9.1e-01; j=100 d=0.25 U=8: 9.7e-01
- compensation sur fenêtre finie par les seuls zéros ultérieurs (poids libres) : résidu < 10⁻⁴ pour j = 100, U = 2 : PASS — 
- coefficients de compensation qui explosent là où elle réussit (norme > 10⁶, problème mal posé) : PASS — 6.41e+06
- fenêtre longue : échec avec K ≤ 200 modes ultérieurs (résidu > 0,9 pour U = 8) : PASS — 
- hors de la fenêtre la compensation échoue : résidu relatif > 0,5 au-delà de la fenêtre (K = 200, tous cas) : PASS — min 1.00, médiane 1.02
- portée : modèle LINÉAIRE à poids libres ; dans la formule explicite les poids sont fixés (multiplicités entières, m/(ρ(ρ+1))) et seule la position des zéros ultérieurs varie : le modèle surestime la liberté. La densité des zéros croît comme log(T/2π)/2π : avec tous les zéros ultérieurs, toute fenêtre finie devient compensable à poids libres (E137bis ; heuristique de densité, non démontrée ici), jamais tout l'horizon
- norme des coefficients de compensation (j = 10, d = 0,25, K = 50) selon U : U=2: 2.29e+10, U=4: 1.05e+00, U=8: 1.70e+00
- global : la compensation exacte sur tout x > 1 est exclue par l'unicité des exposants (démontré : cpow_series_fibre_sum_zero, insertTwo_not_reconstruct) ; mais alors la paire est simplement un terme du reste R, qui croît comme x^{1/2+d} : l'interdire exige une borne de croissance de R d'exposant < 1/2 + d (bande sans zéro, ⟺ RH)
- caractère de première rupture : l'historique ON (zéros 1..j−1) n'entre pas dans le défaut m = paire − simple ; les modes ultérieurs disponibles ne dépendent pas de l'historique : PASS — aucune obstruction locale lue
