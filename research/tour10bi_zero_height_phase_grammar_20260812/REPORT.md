# E036 / Tour 10BI — grammaire transformée des hauteurs de zéros

## Statut

```text
EXPERIMENT_ONLY = true
LEAN_PREMISE     = false
RH_CLAIM         = false
MODE             = découverte / falsification structurelle déterministe
K                = 1000 ordinées de vrais zéros numériques
```

E036 répète la démarche historique qui a réellement conduit à la grammaire forte des premiers. Aucune moyenne, corrélation, régression, précision de classifieur ou seuil ajusté ne peut promouvoir une règle.

---

## 1. Audit Git : comment la grammaire première a réellement été obtenue

L'historique sépare quatre niveaux :

1. `8fbf6f75...` — Phase T0 : TabICLv2 est établi comme moteur de découverte disponible ; KVM8 joue le rôle de garde-fou de recherche.
2. `09df4c38...` — Campaign 004 : construction des objets de vérité premiers et des observables déterministes : gaps successifs, variations de gaps, signes, motifs répétés, régimes et transformations.
3. `ad2ec505...` — Campaign 005 : **extraction déterministe** de la grammaire descriptive des gaps et de ses 13 règles.
4. `df3b3bb2...` — Round 5 : réduction à la rigidité arithmétique forte : `Q={1,5} mod 6`, exactement quatre transformations, projection complète transition↔classe de gap, tout pattern est un chemin, méta-pattern fini prouvé en Lean.

Campaign 006 (`bb7b923c...`) annonce explicitement `DETERMINISTIC_GRAMMAR_LEARNER_SIMULATION`. Campaign 007 (`b4ca051e...`) emploie explicitement `DETERMINISTIC_GRAMMAR_PATTERN_ENGINE` et indique ne pas revendiquer d'apprentissage TabICLv2 pour la fabrique des 3000 patterns.

Donc :

```text
TABICLV2_PART_OF_EARLY_RESEARCH_ARCHITECTURE = true
TABICLV2_CREATED_FINAL_PRIME_GRAMMAR          = false
FINAL_STRONG_GRAMMAR_SOURCE                   = deterministic extraction + arithmetic theorem
```

Il serait donc historiquement faux de confier maintenant à TabICLv2 l'autorité de définir la grammaire des hauteurs. Il pourra proposer des candidats plus tard ; la promotion doit rester déterministe puis mathématique.

---

## 2. Données

Les 1000 premières ordinées positives ont été générées indépendamment avec `mpmath.zetazero`, `mpmath 1.3.0`.

```text
gamma_1    = 14.134725141734695
gamma_1000 = 1419.4224809459956
SHA256 de la sérialisation 17g = a5ae52ab217fedb4d3aa06235e4fa4a99f811ec87a966c53da1c9ed292b47f46
```

Contrôle indépendant contre la table Odlyzko :

```text
k=1      local 14.134725141735      Odlyzko 14.134725142
k=250    local 470.773655478102     Odlyzko 470.773655478
k=500    local 811.184358846506     Odlyzko 811.184358847
k=750    local 1123.101117387809    Odlyzko 1123.101117388
k=1000   local 1419.422480945996    Odlyzko 1419.422480946
```

Les valeurs utilisées par le run ont été calculées, pas lues dans la table Odlyzko.

---

## 3. Transformation canonique imposée par la phase sinusoïdale

Pour chaque hauteur réelle `gamma_k` :

```text
theta(gamma_k)/pi = q_k + r_k
q_k = floor(theta(gamma_k)/pi) ∈ Z
0 <= r_k < 1
s_k = q_k mod 2 ∈ {0,1}
```

`q_k` compte les demi-périodes de phase franchies ; `s_k` donne leur parité. Aucun seuil n'est appris.

Le passage réel est conservé :

```text
Delta(theta/pi) = Delta q + Delta r
```

Les quatre transformations candidates sont exactement :

```text
00  01  10  11
```

Le gap réel de hauteur n'est donc pas remplacé par un label ; il est exprimé dans un repère de phase qui conserve une composante entière et une composante continue.

---

## 4. E036-A — squelette à quatre transformations

Sur les 999 passages réels :

```text
00 = 48
01 = 459
10 = 460
11 = 32
```

Les quatre transformations apparaissent dans chacun des quatre blocs indépendants de 250 zéros.

Avance du nombre de cellules de phase :

```text
Delta q = 0 : 42
Delta q = 1 : 917
Delta q = 2 : 38
Delta q = 3 : 2
```

Loi de projection finie exacte :

```text
s_(k+1) != s_k    <=>    Delta q_k impair
violations = 0 / 999
```

Après suppression des maintiens `00` et `11`, les changements dirigés `01` et `10` alternent exactement :

```text
change-alternation violations = 0
```

Loi de bord :

```text
sum_k (s_(k+1)-s_k) = s_last-s_first
residual = 0
```

C'est exactement le même squelette abstrait deux états / quatre transformations que celui de la grammaire première.

---

## 5. Miroir structurel exact avec la grammaire première

Coder l'état premier par :

```text
b_n = 0  si p_n mod 6 = 1
b_n = 1  si p_n mod 6 = 5
```

Chaque premier `p>3` possède alors la décomposition exacte :

```text
p_n   = 6 A_n + 1 + 4 b_n
gap_n = 6 Delta A_n + 4 Delta b_n
```

Côté hauteurs, `q_k = 2 C_k + s_k`, donc :

```text
theta(gamma_k)/pi = 2 C_k + s_k + r_k
Delta(theta/pi)   = 2 Delta C_k + Delta s_k + Delta r_k
```

Les **porteurs numériques sont différents**, conformément à l'hypothèse, mais les deux réalisations partagent exactement :

```text
deux états
quatre transformations dirigées
maintien / changement
alternance des changements dirigés
cobord de frontière Delta état
```

Le contrôle sur les 1000 premiers premiers reproduit la projection mod-6 avec `0` violation.

C'est le résultat positif central de E036 : la coordonnée sinusoïdale naturelle produit une réalisation transformée du **même graphe fini**, sans identifier un gap zéro à un gap premier.

---

## 6. E036-B — falsification décisive de la spécificité du simple squelette

Le même multiensemble de 999 gaps de hauteur a été réordonné déterministement :

```text
REVERSED_GAPS
SORTED_ASC_GAPS
SORTED_DESC_GAPS
CYCLIC_SHIFT_1
```

Les quatre contrôles conservent eux aussi :

```text
les quatre transformations
projection violations = 0
change-alternation violations = 0
phase-lift lexicographic violations = 0
```

Donc :

```text
FOUR_TRANSFORM_SKELETON_ZERO_SPECIFIC = false
```

Le squelette est mathématiquement exact et constitue le bon **porteur candidat**, mais sa seule présence est une conséquence de l'état binaire de phase. Il ne peut pas être promu comme rigidité propre aux zéros.

---

## 7. E036-C — le relèvement de phase conserve le vrai passage

Sur les 999 passages :

```text
Delta(theta/pi) - (Delta q + Delta r)
max floating residual = 0 à la précision double utilisée
lexicographic progression violations = 0
```

Pour les 42 passages qui restent dans la même cellule (`Delta q=0`), `Delta r` est strictement positif ; minimum observé `0.168819750268312`.

Une collision de hauteur donne au contraire :

```text
Delta gamma = 0
Delta theta = 0
Delta q     = 0
Delta r     = 0
```

Le relèvement `(q,r)` **ne détruit donc pas la collision**, contrairement au simple label de maintien.

Mais les contrôles croissants conservent eux aussi cette progression. C'est donc un changement de coordonnées sans perte, pas encore la loi prime-side recherchée.

---

## 8. E036-D — première loi d'ordre zéro-spécifique, découverte 500 + holdout 500

Définition :

```text
e_k = q_k - (k-2)
```

Bloc de découverte `1..500` :

```text
e ∈ {-1,0,+1} exactement
-1 : 5
 0 : 487
+1 : 8

e=+1 => r < 1/4    violations = 0
e=-1 => r > 3/4    violations = 0
```

Holdout `501..1000`, après fixation du candidat :

```text
e ∈ {-1,0,+1} exactement
-1 : 11
 0 : 471
+1 : 18

e=+1 => r < 1/4    violations = 0
e=-1 => r > 3/4    violations = 0
```

Sur 1000 :

```text
e=-1 : 16
e= 0 : 958
e=+1 : 26

e=+1 : r in [0.005183064428280, 0.226552077260521]
e=-1 : r in [0.765746504537106, 0.996675088405254]
```

Les contrôles déterministes détruisent fortement cette relation d'ordre :

```text
reversed gaps      e_min = -146 ; 997 valeurs hors |e|<=1
sorted ascending   e_min = -248 ; 997 valeurs hors |e|<=1
sorted descending  e_max = +113 ; 989 valeurs hors |e|<=1
cyclic shift        |e|<=1 mais 165 violations de e=-1 => r>3/4
```

Cette propriété est donc **zéro-spécifique sur le périmètre 1000** et résiste à un holdout disjoint.

Elle n'est PAS promue universellement. Les grandes campagnes classiques observent des Gram blocks plus longs et des intervalles de Gram contenant 0,1,2,3 et 4 zéros ; extrapoler `|e|<=1` serait scientifiquement faux.

```text
GRAM_OFFSET_DISCOVERY = FINITE_EXACT_AND_HOLDOUT_REPRODUCED
GRAM_OFFSET_RULE_UNIVERSAL = false
```

---

## 9. E036-E — phase directe à l'échelle 4

Pour raccorder l'expérience à la machinerie scale-four existante :

```text
q4_k = floor(gamma_k * log(4) / pi)
s4_k = q4_k mod 2
```

Sur 999 passages :

```text
00 = 205
01 = 294
10 = 294
11 = 206

projection violations         = 0
change-alternation violations = 0
boundary residual             = 0
```

La même structure à quatre transformations réapparaît exactement, mais elle reste générique au codage binaire et n'est pas promue comme loi propre aux zéros.

---

## 10. Verdict scientifique

```text
PRIME_GRAMMAR_HISTORY_AUDITED                    = true
TABICLV2_CREATED_FINAL_PRIME_GRAMMAR              = false
DETERMINISTIC_EXTRACTION_THEN_LEAN_RIGIDITY      = true

ZERO_HEIGHT_SINUSOIDAL_BINARY_STATE_FOUND         = true
FOUR_TRANSFORM_SKELETON_ON_1000_ZEROS             = exact / zero violations
SAME_ABSTRACT_META_PATTERN_AS_PRIME_GRAPH          = candidate supported exactly
RAW_GAPS_PATTERNS_FAMILIES_IDENTIFIED              = false
PHASE_LIFT_PRESERVES_TRUE_HEIGHT_PASSAGE           = true
FOUR_TRANSFORM_SKELETON_ZERO_SPECIFIC              = false

ORDER_SENSITIVE_GRAM_PHASE_PATTERN_500             = found
ORDER_SENSITIVE_GRAM_PHASE_PATTERN_HOLDOUT_500     = reproduced exactly
ORDER_SENSITIVE_GRAM_PHASE_PATTERN_UNIVERSAL       = not claimed

MISSING_RIGIDITY =
  une loi exacte PROPRE AUX VRAIS ZEROS et FORCEE COTE PREMIERS
  agissant sur le passage de phase relevé, au-delà du graphe binaire générique.
```

Le candidat sémantique actif issu de E036 est donc :

```text
grammaire première
    deux états / quatre transformations / loi de bord
             |
             | transformation sinusoïdale
             v
grammaire de phase des hauteurs
    deux états de phase / quatre transformations / relèvement continu (q,r)
```

Cela correspond exactement à l'hypothèse de travail : **le méta-pattern et la liste des quatre transformations peuvent survivre, alors que gaps, patterns et familles numériques sont transformés plutôt que copiés**.

Nous n'avons pas encore la rigidité terminale. Ce qui manque n'est plus la liste des quatre transformations : elle est explicite. Il faut maintenant dériver depuis l'histoire première une restriction exacte sur `(Delta q, Delta r)` — ou un porteur équivalent — que les hauteurs monotones arbitraires ne satisfont pas.

---

## 11. Reproduction

Génération autonome des 1000 hauteurs puis exécution :

```bash
python research/tour10bi_zero_height_phase_grammar_20260812/run_zero_height_phase_grammar.py \
  --k 1000 \
  --dps 30 \
  --out research/tour10bi_zero_height_phase_grammar_20260812/RESULTS.json
```

Le `RESULTS.json` publié a été régénéré localement avec le même harness sur les 1000 hauteurs calculées par `mpmath.zetazero` avant publication.
