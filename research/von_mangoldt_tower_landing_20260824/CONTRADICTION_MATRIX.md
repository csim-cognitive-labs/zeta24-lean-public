# Phase I — matrice de contradiction

| OBJECT | OFF_CONSEQUENCE_A | A_PROVED_OR_EXPERIMENTAL | INDEPENDENT_PRIME_LAW_B | B_PROVED_OR_MISSING | SAME_OBJECT_CERTIFIED | G18_PASS | G19_PASS | TARGET_STRENGTH? | OFF_VS_DOUBLE_ON_TIGHTNESS | GENERIC_CONTROL | CONTRADICTION_YES_NO |
|---|---|---|---|---|---|---|---|---|---|---|---|
| partie principale locale / atome VM-Tour | deux pôles simples à positions distinctes, résidus `-1` | prouvé localement | récupération exacte du tenseur `(branche,p,m)` puis loi incompatible | manquante | non | non | non | oui si postulée directement | l'extraction sépare les supports | double ON: un pôle, résidu `-2` | `CONTRADICTION_NO` |
| coefficient régulier / ratio radial multi-base | dépend de la position `ρ` | existence/unicité prouvée | égalité exacte à un ratio Tour imposant `d=0` | manquante | non | non | non | oui | non résolu | valeur complexe générique | `CONTRADICTION_NO` |
| extraction finie spécifique à la paire | deux données locales OFF distinctes | prouvé | loi première indépendante interdisant ces deux données | manquante | extraction oui, interdiction non | non | partiel | non pour l'extraction; oui pour l'interdiction inventée | sépare, mais n'exclut pas | double ON explicitement distinct | `CONTRADICTION_NO` |
| résidus sectoriels `τ15/τ51` | orientation différente attendue | seulement canal global | `Corr` canonique et routage séparé | manquants | non | non | non | non, si construit par raccord minimal | inconnue | `Corr` arbitraire | `CONTRADICTION_NO` |
| certificat fini zeta23 + coordonnée radiale | le vecteur complexe contient le défaut avant compression | architecture prouvée | observable orienté relié au côté premier avec borne stricte | manquant | non | non | non | non déterminé | observables actuels serrés | simple/double/pair tight | `CONTRADICTION_NO` |

G18 (même objet, mêmes hypothèses et domaine) et G19 (loi indépendante, non circulaire) bloquent chaque
ligne avant toute incompatibilité. Les égalités `tau15=tau51`, `T01=T10`, `zeroGap=primeGap`, une
égalité Laurent multi-base ou une bornitude forçant `d=0` seraient de force cible et sont rejetées.

`CONTRADICTION_FOUND=false`, `CONTRADICTION_COUNT=0`.
