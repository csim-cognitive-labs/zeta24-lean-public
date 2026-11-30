# E040 / Tour 10BM — dés-lissage Perron et pont atomique prime ↔ fibre de hauteur

## Résultat exact exercé

Côté zéro:
f_rho(u)=-m/[rho(rho+1)] exp(rho u).
Alors -D(D+1)f_rho=m exp(rho u). Résidu numérique haute précision maximal: 6.909e-77.

Côté arithmétique:
H(u)=sum_{n<exp u} Lambda(n)(1-n exp(-u)).
Entre deux événements log n, H''+H'=0.
Au point u=log n, H' saute exactement de Lambda(n).

Contrôle n<=5000:
- événements prime-power: 711
- erreur max poids de saut: 5.702e-13
- résidu max entre événements: 0.000e+00.

## Conséquence

L'opérateur différentiel retire exactement le facteur Perron et transforme le canal en somme
de modes de poids multiplicité. Une fibre de hauteur gamma devient, après normalisation et
démodulation, A_gamma(u)=sum m exp((beta-1/2)u).

La symétrie réfléchie donne A_gamma(u)=A_gamma(-u). Pour u != 0, A_gamma(u)-A_gamma(0)
est une somme positive de termes cosh-1 et ne peut s'annuler si la fibre possède une
partie réelle distincte de 1/2.

Le verrou restant n'est plus la construction d'un détecteur: c'est l'extraction exacte,
depuis la distribution atomique première, de la fibre de fréquence gamma sans hypothèse
de croissance équivalente à RH.
