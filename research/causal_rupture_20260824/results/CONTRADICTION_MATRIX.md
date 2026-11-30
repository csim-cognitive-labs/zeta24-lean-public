# Matrice G20 des candidats

| CANDIDATE | OBJECT_X | OFF_CAUSE | A_STATEMENT | A_STATUS | B_STATEMENT | B_STATUS | SAME_OBJECT | DOMAIN/ZEROHOOD/BRANCH | ANTI-SMOOTHING | ANTI-CIRCULARITY | COUNTERMODEL | CONTRADICTION |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| CR-1 résidus orientés | deux résidus `tau15/tau51` au même zéro droit | `d!=0` | ratio miroir attendu `R^-2d!=1` | non typé sur ces résidus | égalité des deux résidus | prouvée au même `rho` | non | incidence `tau↔member` absente; reflet gauche non couvert | échec | cohérence directe = force cible | modèle accumulation arbitraire | NO |
| CR-1 commutateur | expression réflexion/orientation | `d!=0` | mismatch radial | transporteur seulement | correction de résidu nul | non prouvée; résidu complexe non défini en `s` | non | `Corr`/continuation gauche manquants | échec antiholomorphe | annulation Corr inventée interdite | `Corr` arbitraire | NO |
| CR-2 `E_VM(p,m,rho)` | somme des modules des deux atomes complets | `d!=0` | `E_VM>0` | prouvée algébriquement | budget/capacité premier incompatible | absent | oui pour A, aucun B | A générique, sans zerohood | pair brut conservé mais signe perdu | borne utile = cible/RH-forte | complexe/pseudo-premiers | NO |
| T10CY pondéré | énergie positive sur plusieurs atomes | `d!=0` | somme positive/divergente selon poids | détecteur | formule explicite donne borne uniforme | absent | non | module n'est pas le canal linéaire | quadraticisation | `PrimeChannelEnergyBounded` cible | cross-terms libres | NO |
| CR-3 produit réciproque | produit pointwise des deux formes `q` | `d!=0` | annulation de `d` | algèbre générique | formule explicite impose ce produit | faux/absent | non | série non convergente à `rho`, indices perdus | produit inventé | n/a | complexe/pseudo-premiers | NO |

## Certificats G20

Aucune ligne ne remplit simultanément `INDEPENDENT_LAW_B`, `SAME_OBJECT_PROOF`,
`DOMAIN_MATCH`, `BRANCH_IDENTITY_MATCH`, `NO_SMOOTHING_CERTIFICATE` et
`NO_TARGET_STRENGTH_CERTIFICATE`. Elles sont donc toutes `DETECTOR_OR_OPEN`.

```text
CAUSAL_CANDIDATE_COUNT=0
CONTRADICTION_FOUND=false
CONTRADICTION_COUNT=0
CONTRADICTION_NAMES=NONE
```
