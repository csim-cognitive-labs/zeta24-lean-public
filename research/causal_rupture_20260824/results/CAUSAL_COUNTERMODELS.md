# Contremodèles hostiles

Artefacts bruts :

- `raw/BRANCH_PRIME_LEVEL_TENSOR.json` : 560 lignes, indices conservés
  `(scenario,branch,p,m)`;
- `raw/VM_PAIR_EXCESS_BY_LEVEL.csv` : 280 comparaisons par étage;
- `raw/HOSTILE_CONTROLS.json` : 21 contrôles;
- `raw/CONTROL_SUMMARY.json` : résumé reproductible.

## CR-1

Un modèle algébrique minimal satisfait simultanément :

```text
residue_tau15(rho)=residue_tau51(rho)=r != 0,
D_M(rho)=a_M*r,
D_M(rho*)=a*_M*r,
a*_M/a_M arbitrary nonzero.
```

Il réalise exactement les types FD/FE/FJ : égalité des résidus sectoriels au même `rho`,
réflexion de la multiplicité, et holonomies porteuses d'un facteur radial. Rien n'identifie
`tau51(rho)` à `tau51(rho*)`. Le modèle survit à `d<->-d`, au remplacement du vrai zéro par un
complexe générique pour les identités de transport, et à une jauge locale de carrier. Il casse
seulement si l'incidence manquante ou une cohérence équivalente à `d=0` est ajoutée.

## CR-2

| Contrôle | Résultat | Lecture causale |
|---|---|---|
| complexe arbitraire `z` | `E_VM>0` si `d!=0` | zerohood non nécessaire |
| suite pseudo-première croissante | même formule | prime-specificity absente |
| branches échangées | `E_VM` invariant | signe de `d` perdu |
| miroir retiré | fonctionnel non défini | pair-first respecté |
| bases exactes remplacées | positivité conservée | pas de producteur arithmétique |
| `d->0`, `m~1/|d|` | excès relatif fini non nul | limite tight non uniforme |
| double ON | `E_VM=0` | contrôle positif |
| jauge locale | carrier aplatissable; VM canonique sans jauge libre | aucune exclusion ajoutée |

## CR-3

Le produit formel `C_rho*q^-m * log(p)p^-m/2*q^m` est invariant en `q` pour un complexe
arbitraire et des pseudo-premiers. Il ne consomme ni zerohood ni contour de Perron. Le contrôle
détruit donc le candidat avant G20. La vraie opération de contour conserve la branche zéro
mais a déjà sommé `p,m`; elle ne fournit pas le même produit.

## T10CY

Le poids complet corrige l'interprétation d'amplitude, mais pas le bridge T-10CZ : la formule
explicite est linéaire et complexe, tandis que `E_VM`/`reflectedPairEnergy` applique module,
valeur absolue ou carré. Les cross-terms et le REST ne sont pas identifiés à une somme positive
prime-side.

```text
T10CY_STATUS=T10CY_STILL_BLOCKED_SAME_REASON
```
