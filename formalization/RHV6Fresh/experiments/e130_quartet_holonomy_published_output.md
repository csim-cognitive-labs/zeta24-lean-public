# E130 — holonomie du quartet OFF

- 20000 quartets tirés (β∈]0,½[, T∈[2,2000], M premier ou 2..10007).
- |holonomie énergétique − 1| max = 8.882e-16 ; |holonomie de phase| max = 1.819e-12  (bruit flottant : cocycle exact).
- V conserve l'énergie : |ratio_V − 1| max = 0.000e+00 ; V envoie x → −x (écarts > 1e-9 : 0/20000).
- Exemple β=.3, T=14.1347, M=101 : ratios H haut=6.328407, H bas=0.158018 (inverse du haut, produit=1.000000000000 : l'arête basse est parcourue en sens inverse), V=1.000,1.000.
  Δx par arête : [0.008996, -40.560338, 0.008996, 40.542346] ; somme=0.00e+00.
- ON (β=½) : H=Id, ratios H = 1 exactement ; le cycle se réduit à V,V.

## Lecture
- Tout transport défini comme rapport (ou différence) d'une fonction d'état est un cobord : son holonomie est 1 (0) identiquement, pour OFF comme pour ON. C'est une identité, pas un résultat : le produit télescope.
- V conserve ‖ρ‖ et envoie φ→−φ, T→−T : contact T log C − φ = kπ invariant (k→−k). Les deux arêtes verticales sont conjuguées, l'arête H basse, parcourue en sens inverse, a le rapport inverse de la haute (A(β)/A(1−β) contre A(1−β)/A(β)) : c'est ce qui fait télescoper le cycle, et aucune donnée nouvelle n'apparaît en bas.
- L'énergie horizontale du quartet est celle de E127 ; la moitié inférieure la répète. Une holonomie non triviale exigerait un transport qui ne soit pas un rapport d'états (dépendant du chemin), donc une donnée que ni le raccord ni la formule explicite ne fournissent.
- Orientation : V existe pour ON (ρ, ρ̄ — explicitSum_index_has_opposite_height) ; le flux −∞ n'est pas propre à OFF. Ce que OFF ajoute est H, déjà épuisé (E127/E128, towerRaccord_reverses_of_sameHeight).
