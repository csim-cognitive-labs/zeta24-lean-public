# Sélection des porteurs Tours axe réel

Charles, 16 décembre 2026. Local, aucun push, RH non revendiquée.
Route contacts/écarts/mot/inversion/paire miroir, pas spectral comme route.

## Question

Poids zeroMult/sélection porteurs non lu par canal contacts. Concentration
variance premières Tours. Que borner indépendamment somme autres Tours même
raccord sans supposer ligne ?

## Concentration effective

200 Tours connues + queue variance identifiée. Porteurs effectifs
(participation) baseline : 11,9 seulement. Première Tour 21,6 % variance,
50 premières 80,3 %, queue au-delà 50 encore 19,7 % variance, au-delà 200
encore 8,94 % variance, RMS queue 0,0643.

## Modèles sélection, RMS total

| modèle | RMS |
|---|---:|
| baseline m=1 | 0,2149 |
| supprimer première | 0,1903 |
| doubler première | 0,2371 |
| supprimer 5 premières | 0,1565 |
| doubler 5 premières | 0,2606 |
| supprimer 10 premières | 0,1383 |
| supprimer 50 premières | 0,0955 |
| Bernoulli garder 90 % | 0,2048 ± 0,0091 |
| Bernoulli garder 50 % | 0,1573 ± 0,0194 |
| Poisson multiplicité moyenne 1 | 0,2140 ± 0,0288 |

Sélection premières Tours domine plafond. Sans borne zeroMult, aucun plafond
indépendant : contre-modèle multiplicité arbitraire, Lean bookkeeping.

## Bornes somme autres au raccord

Contributions c_i(p), 200 Tours. Même m_i dans [0,1], somme autres peut aller
très loin de somme m=1 : raccord 101 intervalle [-0,0979 ; 0,0768] contre
somme -0,0211 ; 547 [-0,1170 ; 0,1287] contre 0,0118 ; 1013
[-0,0467 ; 0,0369] contre -0,0098 ; 5003 [-0,0048 ; 0,0039] contre -0,00091.
Borne budget variance Cauchy encore plus lâche : 0,269 ; 0,488 ; 0,234 ;
0,025. Sélection aléatoire garder 50 % : écart-type somme autres environ
moitié RMS autres. Supprimer 50 premières réduit RMS autres 101 de 0,0237 à
0,00436, mais seulement 5003 de 0,00068 à 0,00057 : absorption dépend raccord.

## Falsifications

- Borne indépendante somme autres sans borne zeroMult : réfutée, multiplicité
  arbitraire.
- Borne m_i≤1 seule : insuffisante, intervalles 4 à 10 fois somme baseline.
- Budget variance seul : insuffisant, Cauchy lâche.
- Queue négligeable : réfutée, 8,94 % variance au-delà 200.
- Concentration = quelques porteurs suffisent : réfutée, effectifs 11,9 mais
  queue lente porte plafond et absorption selon raccord.

## Verdict

Manquant précis : borne inférieure sélection premières porteurs + borne
supérieure multiplicité/queue, même raccord, sans ligne. Contacts donnent
mot/inversion/paire, pas zeroMult. Tant que sélection libre, autres Tours
absorbent. Lean compilé sans sorry : unbounded selection, tail needs lower
bound, absorption.
