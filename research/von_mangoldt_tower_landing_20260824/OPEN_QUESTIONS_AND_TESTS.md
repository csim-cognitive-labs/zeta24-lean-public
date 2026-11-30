# Questions ouvertes et tests — Von-Mangoldt × Tour

Date : 2026-08-24

Ce fichier ne contient aucune prémisse nouvelle. Il empêche de confondre question, détecteur et contradiction.

| ID | Question exacte | Information à préserver | Expérience/audit | Résultat utile | Ce qui constituerait une contradiction |
|---|---|---|---|---|---|
| Q1 | Où la zerohood entre-t-elle dans le carrier et où est-elle perdue ? | `rho`, `C_rho`, vrai zéro | Phase A | premier point exact de cancellation | aucune contradiction seule |
| Q2 | Existe-t-il un atome local unique `Lambda(p^m)(p^m)^(-rho)` relié exactement à `q^m` ? | `rho,p,m,d,gamma,Lambda,q^m` | Phase B | identité locale et domaine | contradiction seulement si une seconde loi indépendante contraint cet atome |
| Q3 | Une paire OFF reste-t-elle distinguable d'un zéro double ON dans l'atome complet ? | support distinct + branches ordonnées | Phase C | `cosh(md log p)` / ratio / différence | une loi prime-side imposant exactement la valeur ON au même atome |
| Q4 | Le régime `d→0`, `m≈1/|d|` préserve-t-il un défaut relatif ? | signed `d`, exact `m` | Phase C | défaut relatif non trivial avec amplitude absolue amortie | exclusion uniforme indépendante de `d` sur le même atome |
| Q5 | Quelle sommation détruit d'abord identité, orientation ou signe `d` ? | tenseur `(branch,p,m)` | Phase D | loss map injectif/noninjectif | aucune contradiction seule ; gouvernance anti-lissage |
| Q6 | Le canal global fournit-il une extraction locale finie attachée à `rho` ? | zerohood + identité du pôle | Phase E | ordre/résidu/Laurent/principal part | si cette extraction porte aussi une loi incompatible avec OFF |
| Q7 | Le regular part ou coefficient de Laurent conserve-t-il `d` au-delà de la multiplicité ? | pôle exact + radial | Phase E | coefficient zero-specific et radial-sensitive | loi prime-side indépendante interdisant sa valeur OFF |
| Q8 | Les secteurs `tau15/tau51` ont-ils une continuation canonique dans la bande ? | orientation + analytic provenance | Phase F | continuation construite sans `Corr` libre | valeurs orientées indépendamment contraintes et incompatibles avec OFF |
| Q9 | Le pôle global peut-il être routé vers les deux orientations sans perdre la paire ? | pair identity + pole + orientation | Phase F | same-pair sector residues | incompatibilité avec carrier orienté sur même paire |
| Q10 | `zeta-23-lean` extrait-il du global une donnée finie plus riche que Lemma R ? | `gammaOf rho`, pair block | Phase G | objet réutilisable | seulement si son tightness control sépare OFF vs double ON |
| Q11 | Le bandwidth/test family de zeta23 illustre-t-il une résolution radiale analogue à `m` ? | radial imaginary part of `gammaOf` | Phase G | tradeoff exact résolution/coût prime | nouvelle loi quantitative indépendante, pas une analogie |
| Q12 | À `m=10^6`, que devient chaque composante du FULL atom ? | centered + full views | Phase H | conséquence exacte terme par terme | borne/identité indépendante violée sur même `(rho,p,m)` |
| Q13 | Une donnée finie inspirée de zeta23 + orientation/rayon échappe-t-elle à la tightness ? | radial/orientation + finite certificate | Phase I | modèle OFF extrémal non tight | oui si borne prime-side certifiée exclut toute paire OFF |
| Q14 | L'infini est-il logiquement nécessaire ? | provenance vs extraction | Phase J | classification exacte | no-go theorem seulement ; absence de pont ne suffit pas |

## Contradictions candidates à rechercher, sans les supposer

### C-A — principal part × radial carrier

```text
same true zero rho
GLOBAL channel -> finite local principal datum L(rho)
TOWER/Von-Mangoldt -> ordered local datum T(rho,p,m)
independent theorem links L and T
OFF forces value A
prime theorem forces incompatible value B
```

Le lien `L↔T` doit être prouvé ; il est interdit de le définir pour obtenir la contradiction.

### C-B — OFF pair vs ON double after global→finite extraction

```text
finite extraction E(rho,rho*)
E(OFF pair) != E(ON double)
prime-side capacity or exact identity fixes E to ON-compatible class
```

Le contrôle de tightness `d→0` est obligatoire.

### C-C — canonical oriented continuation

```text
global pole at rho/rho*
 -> canonical tau15/tau51 local residues
 -> same ordered carrier branches
```

Une contradiction n'existe que si le canal premier impose une relation orientée indépendante que OFF viole.

### C-D — million-floor local atom

```text
m chosen arbitrarily large
OFF full-atom relative defect survives
independent local law remains uniformly constrained in m
```

La loi uniforme ne peut pas être inventée à partir de RH ou du résultat attendu.

## Kill criteria immédiats

Fermer une candidate si :

```text
- elle dépend seulement de d et marche sur tout point complexe ;
- elle survit aux pseudo-premiers ;
- elle exige T01=T10 / normalité / unitarité ;
- elle exige une continuation sectorielle non construite ;
- elle perd la paire avant l'étape d'exclusion ;
- son certificat est atteint par le contrôle double-ON et la paire OFF tight ;
- elle utilise une somme/statistique comme substitut de l'identité membre ;
- elle appelle contradiction une différence non interdite.
```