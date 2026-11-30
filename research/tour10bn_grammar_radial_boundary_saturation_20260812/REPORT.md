# E041 / Tour 10BN — saturation de bord grammaticale par la rigidité radiale

## Fonctionnelle

F_gamma(n,K)=sum_{k<K} w(n,k) [A_gamma(log p(n+k+1))-M_gamma].

La loi de bord donne exactement:
F = sum w A_gamma(log p_right) - M_gamma (state_out-state_in).

## Résultat

Prime changes utilisés: 11851; violations d'alternance: 0.
Blocs déterministes testés: 2880; violations du verdict de signe: 0.
Erreur max de l'identité de bord numérique: 5.684e-14.

Si la fibre est verticale, E=0 et F=0 sur tout bloc.
Si la fibre contient une extension horizontale, E(p)>0 est strictement croissant.
Les poids non nuls alternent exactement, donc tout bloc contenant au moins un changement
a F non nul, de signe égal au dernier changement non nul.

## Test de suppression

Sans alternance, les poids (+1,+1,-1) contre les valeurs strictement croissantes (1,2,3)
donnent exactement 0. L'ordre grammatical est donc load-bearing, et non décoratif.

## Limite

Cette expérience ferme la cancellation INTERNE de la fibre pour cette fonctionnelle.
Elle ne prouve pas encore que l'histoire première impose F=0. Imposer cette égalité sans
une identité arithmétique indépendante serait une reformulation de la verticalité.
