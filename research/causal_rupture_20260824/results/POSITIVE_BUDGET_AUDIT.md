# Audit CR-2 — budget positif pour l'excès Von-Mangoldt

## Identité exacte

Pour la paire ordonnée et `d=Re(rho)-1/2` :

```text
E_VM = |A_rho|+|A_star|-2 log(p)p^(-m/2)
     = 2 log(p)p^(-m/2)(cosh(m d log p)-1) >= 0,
```

avec égalité exactement si `d=0` pour `p>1`, `m>0`. Le replay à 100 décimales donne une
erreur relative maximale `2.24e-101` (arrondie) sur le domaine numérique sûr.

## Candidats de budget

| Candidat | Loi indépendante | Autres termes non négatifs | REST peut compenser | Force cible | Verdict |
|---|---|---|---|---|---|
| `Round26DR.reflectedPairEnergy` | non; énergie non pondérée construite sur le même détecteur radial | oui dans sa propre somme | non dans cette somme | `PrimeChannelEnergyBounded <-> d=0` | rejet |
| formule explicite lissée | identité linéaire complexe | non, cross-terms de signe libre après carré/module | oui | borne coercive connue de force RH | pas de bridge |
| positivité de `Lambda`, split theta/psi | oui pour les coefficients premiers | ne porte pas sur `E_VM` | non applicable | non | objet différent |
| Gram/PSD `VTkernel` | PSD exact sur le signal `R` | oui dans la forme Gram | bridge depuis la paire absent | coercivité manquante RH-forte | objet différent |
| zeta23 `Az` avant compression | bloc hyperbolique conserve le défaut | non: partie négative de paire | cross-terms | certificat tight à `c=2` | méthode seulement |
| rang/trace/Frobenius/index zeta23 | bornes prime-side finies | compression | paire OFF serrée = double ON au coût consommé | plafond formalisé | lissage |

La correction inconditionnelle `psi-theta=O(sqrt(x) log x)` ne borne pas `E_VM` sur le même
objet. Les bornes qui rendraient l'énergie uniforme (`PrimeChannelEnergyBounded`,
`O(sqrt X polylog)` sur le canal isolé, ou la sous-exponentialité Round25) sont exactement ou
quasi exactement de force RH dans cette architecture.

## Contrôles hostiles

`raw/HOSTILE_CONTROLS.json` montre que la positivité survit pour un complexe arbitraire, une
suite pseudo-première, un remplacement des bases, et l'échange `d<->-d`. Elle ne récupère pas
le signe de `d`; sans miroir, le fonctionnel pair-first n'est plus défini. Pour
`d->0, m~1/|d|`, l'excès relatif reste fini non nul : c'est un régime tight non uniforme, pas
une capacité arithmétique.

```text
VM_PAIR_EXCESS_EXACT=true
INDEPENDENT_POSITIVE_PRIME_BUDGET_FOUND=false
CR2_CONTRADICTION=false
```
