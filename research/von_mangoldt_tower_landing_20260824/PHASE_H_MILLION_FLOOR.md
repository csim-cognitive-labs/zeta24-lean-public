# Phase H — conséquences jusqu'au millionième étage

Les vues centrée et complète sont enregistrées dans `PHASE_B_LOCAL_ATOMS.json`; ce rapport restreint
l'audit à `m=10^3,10^4,10^5,10^6`.

Pour `x=m d log p` :

- ratio ordonné réfléchi/direct centré : `exp(2x)=p^(2md)`;
- paire OFF / double ON : `cosh(x)`;
- différence ordonnée centrée : `2 sinh(x)` fois le facteur de phase commun;
- phase commune : `-mγ log p mod 2π`, avec enroulement linéaire en `m` mais sans information radiale;
- atomes complets : `log(p)p^{-m(1/2±d)}` en module;
- amplification relative potentiellement immense, tandis que les amplitudes absolues tendent vers zéro
  pour `0<1/2±d<1`.

La normalisation centrée divise exactement par `log(p)p^{-m/2}`. Elle dépend de `p` et de `m`, mais
pas du zéro ni de la branche. La comparaison OFF/double-ON divise par `2K`, où
`K=log(p)p^{-m/2}exp(-imγlog p)` : cette normalisation dépend de `p,m,γ`, pas de `d`.

Le coefficient source `C_ρ` est disponible avant `trueZeroReturnTransport`; après le quotient il est
exactement annulé, donc aucune expérience centrée ne peut prétendre l'avoir récupéré.

Pour les retours de même membre, avec rapports canoniques `r_s=7/5`, `r_l=11/7`, les quantités
centrées sont exactement des différences telles que
`r_s^{-md}-r_l^{-md}` (et leur miroir à exposants opposés), avec la phase correspondante.
Cette sémantique ne constitue pas un atome de Von Mangoldt à base première : aucun « atome complet »
artificiel n'a été attribué à ces rapports.

Conclusion : le plancher million confirme la survie relative et l'amortissement absolu. Il n'ajoute
ni zerohood au caractère quotienté ni contradiction.
