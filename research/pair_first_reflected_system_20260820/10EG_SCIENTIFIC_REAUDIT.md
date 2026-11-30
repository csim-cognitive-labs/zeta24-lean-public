# Réaudit scientifique — 10EG / pivot + fibre / unité à deux membres

Date: 2026-08-20

## Verdict général

La conclusion scientifique autorisée par 10EG est beaucoup plus étroite que la conclusion
stratégique qui en a parfois été tirée.

**10EG n'a pas réfuté la piste `pivot + fibre`.**

Il a établi principalement :

1. qu'un pont particulier `LEFT/RIGHT -> local carrier` n'était pas présent/prové dans le dépôt ;
2. que plusieurs égalités de covariance radiale étaient génériques ou déjà de force cible ;
3. que le pivot gardait néanmoins, avant agrégation, le même vrai membre, le même indice premier,
   la même hauteur et un facteur central membre-sensitive.

Le prompt 10EG conditionnait explicitement son étude des quatre états
`rho/reflet × incoming/outgoing` à la réussite préalable de P3/P4.
Quand P4 n'a pas fourni le pont recherché, le système complet à deux membres n'a donc jamais
été étudié selon toutes ses dynamiques.

## Audit des conclusions

| Conclusion historique | Statut réaudité | Portée scientifique exacte |
|---|---|---|
| `GENERIC_SHARED_CENTRAL_FACTOR = PROVED` | FIABLE | identité exacte du carrier/pivot |
| `P4_LEFT_RIGHT_TO_CARRIER_BRIDGE = NOT_FOUND` | FIABLE COMME AUDIT DU DÉPÔT | absence de théorème trouvé, pas preuve de non-existence mathématique |
| `PIVOT_RELATION_FORM = UNKNOWN` | FIABLE MAIS LOCALE | inconnu pour la cellule composée P3/P4 ; ne réfute pas le système pivot+fibre |
| `NULL_NO_RAW_RECURRENCE` de 10EF | FIABLE DANS SA MÉTRIQUE | réfute la récurrence brute des fréquences de motifs par fenêtres de battement ; ne teste pas le zéro individuel ni la paire |
| `CentralPivotResidualZeroBlind` target-strength | FIABLE | ne peut pas servir de producteur |
| « la piste pivot est bloquée / à abandonner » | NON JUSTIFIÉ | extrapolation au-delà des questions réellement testées |
| Round 6 : récupération de `delta` sur injection OFF | INSTRUMENT VALIDE, MODÈLE OFF INCOMPLET | injecte une seule branche, pas le couple miroir obligatoire |
| H11 ancien : chiffres = reproduction exacte du Lean | FAUX | ancien script omettait le facteur `(rho+1)` du noyau Perron |
| H11 ancien : `curl=0` seulement à beta=.5 dans les contrôles | REPRODUIT APRÈS CORRECTION | verdict qualitatif conservé, amplitudes historiques supersédées |

## Correction d'unité expérimentale

L'objet minimal OFF à hauteur positive n'est pas un zéro déplacé isolé.

```text
rho    = beta + i gamma
mirror = 1-beta + i gamma
```

Sur la ligne critique les deux coïncident ; hors ligne ils sont distincts.
La transition `beta=.5 -> beta!=.5` doit donc être lue comme une **scission de fibre
1 membre -> 2 membres à hauteur fixée**, avec effet sur cardinal, ordre, passage de hauteur,
flux individuel, énergie et transports.

Toute expérience synthétique radiale future doit :
- conserver les deux membres ;
- conserver leurs identités séparées ;
- conserver la multiplicité ;
- ajouter les conjugates si elle modélise un observable réel de la formule explicite ;
- ne jamais utiliser un seul membre OFF comme modèle du faux zéro complet.

## Nouveaux contrôles exécutés

### A. Rejeu Round-6 avec paire complète

Même instrument, coefficient Perron exact, gamma=27.5.

```text
delta=.02 : branche seule ~ .020000 ; paire complète ~ .005388
delta=.05 : branche seule ~ .050000 ; paire complète ~ .029897
delta=.10 : branche seule ~ .100000 ; paire complète ~ .088031
delta=.20 : branche seule ~ .200000 ; paire complète ~ .198352
```

Conclusion : une branche isolée surestime fortement la pente apparente pour petit défaut.
Round 6 reste un contrôle de capacité de l'instrument, pas une expérience fidèle du système OFF.

### B. Pivot + paire, sans hypothèse grammaticale

100000 cas testés : 20 hauteurs vraies × 1000 vrais pivots alternants × 5 beta hors ligne.

Les deux membres satisfont séparément l'incidence centrale exacte et arrivent au même pivot.
Le rapport membre/reflet au pivot est réel et suit `p_pivot^(-2d)` à l'erreur flottante.

Classification : **GENERIC IDENTITY / PAIR IDENTITY PRESERVED / NOT A CONTRADICTION**.

### C. Transport sur 1, 2, 4 transitions

100000 cas par longueur. Le déséquilibre radial du couple ne disparaît pas :
il télescope exactement vers le rapport des deux échelles de bord.

Classification : **GENERIC IDENTITY / DYNAMIC PERSISTENCE**.

### D. H11 avec noyau Perron exact

Noyau utilisé :

```text
rowCoeff(rho) = -1/(rho(rho+1))
residue(x,rho) = rowCoeff(rho) x^rho
```

Sur 2000 cas par `(beta,famille)` :
- beta=.5 : curl nul partout, parce que rho=mirror ;
- chaque beta hors ligne : aucun curl nul à `1e-12`.

Les valeurs d'amplitude historiques de H11 sont donc supersédées, pas son verdict qualitatif.

### E. Courbure divisée du profil de différence miroir au pivot

Observable sans hypothèse de grammaire :

```text
D(x) = residue(x,rho) - residue(x,mirror)

K(p0,p1,p2) =
  (||D(p2)||²-||D(p1)||²)/(p2-p1)
- (||D(p1)||²-||D(p0)||²)/(p1-p0)
```

Résultats :
- retours alternants : 20000/20000 `K>0` pour chaque beta OFF testée ;
- retours constants : 20000/20000 `K>0` pour chaque beta OFF testée ;
- beta=.5 : `K=0` partout.

Ce signal doit être **stress-testé sur des gamma génériques** et dérivé symboliquement avant
toute promotion. Il peut n'être qu'une propriété générique de la paire Perron.

### F. Double intrus dans la grammaire transformée des hauteurs E036

Sur les 200 premiers vrais zéros :
- baseline : aucune violation de la règle finie `e=q-(k-2) in {-1,0,1}` et de ses règles résiduelles ;
- insertion d'un second membre à la même hauteur à chacune des 200 positions :
  **200/200 insertions produisent au moins une violation** ;
- 136/200 produisent directement `|e|>1`.

C'est le premier contrôle récent où le **fait d'être deux membres** perturbe une propriété
d'ordre des zéros sans supposer un couplage local à la grammaire première.

Attention : E036 n'est qu'une découverte finie sur 1000 zéros. La priorité scientifique est
donc de la stress-tester bien au-delà avant de lui attribuer une portée universelle.

## Conclusion

Le biais historique à corriger est double :

```text
1. OFF traité trop souvent comme "un membre radialement déplacé";
2. recherche trop souvent conditionnée à "le défaut doit apparaître dans la grammaire première".
```

La nouvelle méthode est :

```text
PAIR FIRST
rho + mirror
-> étudier chaque objet isolément
-> étudier la paire dans l'objet
-> étudier la dynamique 1/2/4 transitions ou étages
-> étudier flux et énergie
-> étudier l'ordre/fibre
-> seulement ensuite recroiser les objets
-> aucune relation prime/grammaire présupposée.
```
