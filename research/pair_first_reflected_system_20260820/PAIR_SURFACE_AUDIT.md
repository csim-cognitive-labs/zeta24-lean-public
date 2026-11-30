# PAIR SURFACE AUDIT — état initial avant Sonnet

| Surface | Objet à deux membres | Effet OFF déjà acquis | Identité membre conservée ? | Grammaire nécessaire ? | Statut de force |
|---|---|---|---|---|---|
| Fibre de hauteur | `rho`, `reflectConjZero rho` | même hauteur, 2 membres distincts hors ligne | oui | non | vrai-zéro, nonterminal |
| Ordre des zéros | vraie liste ordonnée | bloc same-height, gaps internes nuls | oui avec Round27I/J | non | nonterminal |
| `zeroPrimeStepContribution` | deux lignes Perron | différence sur vraie colonne, cofinite tail | oui | non pour le défaut brut | nonterminal |
| Préfixes H3 | deux lignes + ordre | récupère le défaut sans somme symétrique | oui | poids/famille seulement pour l'exposition | nonterminal |
| H11 curl | 2 lignes × 2 colonnes | nonzero OFF dans les contrôles ; curl=0 propage le défaut | oui | non pour l'algèbre | nonterminal, pas de producteur |
| Tour `q(P,rho)` | deux rayons réciproques | ratio radial `P^(-2d)` | oui | non | générique ; égalité = détecteur terminal |
| 1/2/4 transitions | produits de cocycles des deux membres | déséquilibre persistant/télescopique | oui | non | générique |
| Pivot central | quatre états membre×incidence | même pivot réel, même membre sur les deux incidences | oui avant agrégation | non pour la factorisation | identité générique + provenance vraie |
| `localEdgeDefect` | deux valeurs miroir | séparation hors ligne | oui | non | égalité entre échelles peut être terminale |
| Énergie réfléchie DR | somme des deux rayons | >0 hors ligne, >=0, non-compensation | paire explicite | signe grammatical disparaît dans la norme | locale nonterminale ; borne uniforme terminale |
| Profil Perron `||D(x)||²` | différence des deux lignes | forme fermée, phase commune annulée | paire explicite | non | nonterminal ; nouvelle courbure à classifier |
| Chebyshev LEFT/RIGHT/REST | deux primitives étiquetées | LEFT/RIGHT restent séparés, REST peut compenser | oui jusqu'à projection réelle | grammaire pas requise pour l'étiquetage | nonterminal |
| Formule explicite réelle | paire + conjugates dans somme | les deux branches contribuent au même canal | identité perdue à la somme totale | non | exacte mais collective |
| E031 échelle vs famille | paire OFF `.4/.6` | pente ~`-2d`, effet famille négligeable | oui dans le contrôle | non | numérique, indique "scale dominates grammar" |
| E035 phase de hauteur | même `gamma` | phase seule aveugle à beta ; amplitude sépare | non si phase seule | non | avertissement de perte d'information |
| E036 quatre transformations | suite des hauteurs | squelette exact fini mais générique | membre réduit à hauteur | non | numérique, insuffisant seul |
| E036 offset `(q,r,index)` | ordre des hauteurs | 200/200 doublons same-height cassent la règle finie | ordre oui, radial non | non | très prometteur numériquement, universalité ouverte |
| Grammaire première pure | labels/patterns/familles | compatible avec plusieurs lignes différentes | non, row-blind | objet lui-même | ne peut être supposée porteur final |

## Priorité scientifique

1. Stress-test universalité E036 offset avant toute formalisation.
2. Étudier le couple au pivot directement, sans gate LEFT/RIGHT.
3. Étudier variations finies de l'énergie de paire et du profil Perron autour du pivot.
4. Réexaminer la formule explicite avec le couple complet, pas une branche.
5. Utiliser la grammaire première seulement si une relation indépendante la fait réellement agir.

---

## Complément — exécution complète (2026-08-20, poursuite Sonnet sur `main`)

Les cinq priorités ci-dessus ont été exécutées. Résumé factuel (détails et chiffres exacts
dans `REPORT.md` et les JSON cités) :

1. **E036 universalité** — `e036_extended_stress.py` reproduit exactement K=1000
   discovery/holdout (0 violation), étend sans changer la règle à K=2000/5000/10000 (zéros
   réels, cache dans `zeros_cache.json`), et rejoue l'insertion same-height à TOUTE position
   pour chaque K resté valide. Voir `e036_extended_results.json` pour le rang exact du premier
   contre-exemple si la règle casse avant K=10000.
2. **Pivot + paire sans gate LEFT/RIGHT** — `pivot_pair_energy_harmonics.py`, section D :
   quatre états `(rho/mirror)×(incoming/outgoing)` construits directement aux étages
   harmoniques `m=1,2,4` (240 000 cas chacun). La factorisation d'incidence tient à l'erreur
   flottante à chaque `m` ; l'asymétrie de défaut d'arête entrante/sortante ne revient PAS et
   croît avec `m` (0.23 → 0.47 → 1.03).
3. **Énergie locale + courbure Perron** — `pivot_pair_energy_harmonics.py` section E : forme
   fermée `E(P,d)=P^d+P^-d-2`, identité générique (AM-GM), `ΔE>0` hors ligne partout testé,
   courbure divisée de `E` **négative** hors ligne (concave, 600/600). `perron_curvature_stress.py` :
   `K` du profil `||D(x)||²` **positif** hors ligne pour tout `gamma>=0.5` (donc pour toute
   hauteur vraie de zéro, la plus basse étant `14.134725`), **falsifié** (K<0 trouvé) seulement
   pour `gamma<0.5`, une zone qu'aucun vrai zéro ne peut occuper — classification
   `FINITE_RANGE_ARTIFACT`, pas `GENERIC_CONVEXITY_IDENTITY` pure.
4. **Formule explicite / couple complet** — `round6_pair_extended.py` : courbure de
   `log|W(U,tau)|`, comparaison première/seconde moitié de fenêtre, et décomposition
   branche croissante (`rho`, `exp(+d u)`) / branche décroissante (`mirror`, `exp(-d u)`) à
   `delta=.02,.05,.10,.20` — la branche décroissante domine à petit `u`, la branche croissante
   domine à grand `u`, ce qui explique pourquoi Round-6 à une seule branche surestime la pente
   apparente pour petit `delta`.
5. **Grammaire seulement si portée par une relation indépendante** — `round5_pair_first_table.py`
   construit la table pair-first complète (480 000 lignes, 6 beta × 20 hauteurs × 4000 pivots) et
   ne promeut QUE deux règles dérivées de formes fermées déjà compilées (Round26DR) ; aucune règle
   couplée à la famille/pattern grammatical n'a été cherchée ni trouvée — contrôle adversarial par
   mélange des labels de famille : la règle A est inchangée (comme attendu, puisqu'elle ne les
   utilise jamais).

`h11_extended_5000.py` porte en outre le rejeu H11 à `>=5000` cas par `(beta,famille)` (50
hauteurs × 100 colonnes), complétant sans remplacer les 2000 cas déjà publiés dans
`pair_first_results.json`.

Conclusion : aucune des cinq lignes de priorité n'a produit de loi couplée à la grammaire
première ; deux faits vrai-zéro-blind mais robustes (`E(P,d)` monotone/concave, `K` positif
pour `gamma>=0.5`) sont désormais chiffrés et classés. Voir `docs/RH_Hypotheses.md` §14 pour
l'intégration normative.
