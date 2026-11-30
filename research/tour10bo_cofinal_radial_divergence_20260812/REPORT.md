# E042 / Tour 10BO — divergence radiale cofinale sur la grammaire première

Préfixe: 199998 premiers >3, 115140 colonnes de changement,
violations d'alternance = 0.

S_N = sum_{k<N} w_k E_gamma(p_{k+1}).

Vertical: E=0, donc S_N=0 identiquement.
Horizontal: E(p)>0 strictement croissant et E(p)->infinity. Le théorème compilé
`exists_gap_class_ne_zero_ge`, déjà consommé par Tour 10AU, rend les colonnes
w!=0 cofinales. Sur une telle colonne:
|S_{n+1}-S_n|=E_gamma(p_{n+1}).
Ces sauts deviennent arbitrairement grands; une suite S_N bornée est donc impossible.

Le stress numérique jusqu'à 2750159 ne constitue pas la preuve de la cofinalité;
il contrôle seulement l'implémentation de la fonctionnelle.

Limite: aucune borne prime-side indépendante sur S_N n'est actuellement prouvée.
