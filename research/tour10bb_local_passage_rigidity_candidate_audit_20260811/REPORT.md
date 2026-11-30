# E031 — Tour 10BB — audit des candidats locaux de rigidité de passage

## 1. Question

Après E030, le verrou est devenu précis : construire une propriété locale `P(i)` telle que :

```text
PRIME / GRAMMAR SIDE : P(i) est forcée sans utiliser zeroHeight ni Reρ ;
ZERO PASSAGE SIDE    : un passage réel nul au même rang rend P(i) fausse ;
ON CONTROLS          : les passages ordinaires des cinq zéros ne sont pas rejetés.
```

Cette expérience teste les candidats déjà suggérés par le corpus : transition, famille, pattern, occurrence, table zéro×premier, pondération grammaticale et caractère d'échelle.

`PROOF_PREMISE = false`.

---

## 2. Données

```text
STARTING_MAIN_SHA = dbdba09b5bd90d9c3cbe0aa827af3e24dba268eb
prime census      = validation/p4_autoresearch_prime/p4_structured_family_scale_campaign_009/prime_gap_census_N1000000.json
zero manifest     = validation/riemann_zeta_alignment_p4/ZETA_ZERO_MANIFEST.json
prime count       = 1 000 000
last prime        = 15 485 863
transitions n>=2  = 999 997
families          = 0:432086, 2:283956, 4:283955
ON                = first five certified zero heights
OFF               = beta/1-beta at beta=.49,.40,.25 on each of the five heights
```

La référence chiffrée enregistrée dans `RESULTS.json` a été exécutée dans l'environnement Python de l'assistant avec une génération indépendante des 1 000 000 premiers donnant le même cardinal et le même dernier premier. Le harness committé charge directement les fichiers canoniques du dépôt ; il doit être rejoué sur le VPS avant toute certification locale du run.

Les valeurs de table utilisent le terme de Perron normalisé à multiplicité `1`. Cette normalisation ne modifie pas les pentes d'échelle qui sont l'objet des tests C4/C7.

---

# 3. C1 — transition / famille / pattern / occurrence seuls

## Verdict

```text
REJECT_AS_P
```

Ces objets sont des **labels de colonne**. Ils sont forcés par la grammaire première mais ne lisent aucune valeur du passage zéro.

E030 avait déjà construit le contre-exemple sémantique décisif : un passage nul peut être placé face à une vraie place de famille `0`, `2` ou `4` sans rendre la place première grammaticalement invalide.

Le corpus formel renforce ce verdict : 10AS possède deux lignes distinctes, les mêmes gap/transition/pattern/poids de colonne, mais des entrées de table différentes.

Conclusion :

> une propriété qui ne dépend que de la colonne ne peut pas être rendue fausse par la valeur `0` d'un passage zéro.

---

# 4. C2 — égalité des deux entrées individuelles de table

Candidate : exiger que les deux membres d'un passage aient la même entrée sur la place attribuée.

## Contrôle ON

Sur les quatre paires successives des cinq vrais zéros et sur toutes les colonnes `2/4` :

```text
near equality < 1e-12 = 0 occurrence pour chaque paire
minimum relative difference:
z1-z2 = 0.32556
z2-z3 = 0.15886
z3-z4 = 0.17747
z4-z5 = 0.07605
```

## Verdict

```text
REJECT_FALSE_POSITIVES_ON_ON_LINE
```

Des membres parfaitement compatibles avec le contrôle ON possèdent naturellement des lignes individuelles différentes. C'est cohérent avec `PrimeSideLabelledEntryUniqueness` déjà rejetée formellement.

---

# 5. C3 — égalité de `grammarVoiceStep`

Sur une famille `0`, `grammarWeight = 0`. Donc `grammarVoiceStep = 0` quelle que soit la ligne.

Résultat sur `999 997` transitions :

```text
                         family 0       family 2       family 4
ON z1/z2 equal          432086/432086     0/283956       0/283955
OFF .4/.6 equal         432086/432086     0/283956       0/283955
```

## Verdict

```text
REJECT_MASK_OR_FALSE_POSITIVES
```

La pondération grammaticale fait exactement deux choses :

```text
family 0 : masque toutes les différences ;
family 2/4 : expose les différences de lignes, qu'elles soient ON ou OFF.
```

Elle ne fournit donc pas un critère d'admissibilité de l'intrus.

---

# 6. C4 — répétition de famille/pattern impose-t-elle une récurrence de valeur ?

La même famille réapparaît des centaines de milliers de fois. Pour la paire ON z1/z2, le rapport de normes des termes reste constant à précision machine ; pour le contrôle OFF `.4/.6`, il continue à dériver fortement entre première et dernière occurrence :

```text
family 0 : OFF factor last/first = 0.06829
family 2 : OFF factor last/first = 0.05033
family 4 : OFF factor last/first = 0.05383
```

Même résultat sur les patterns longueur 4 les plus fréquents :

```text
(2,4,2,4)  48498 occurrences : ON ~1 ; OFF 0.05033
(4,2,4,2)  48453             : ON ~1 ; OFF 0.05383
(2,0,4,2)  40630             : ON ~1 ; OFF 0.07153
(4,2,0,4)  40628             : ON ~1 ; OFF 0.08457
(2,4,0,2)  40467             : ON ~1 ; OFF 0.06428
(4,0,2,4)  40415             : ON ~1 ; OFF 0.08741
```

Ceci complète 10AK : `3000/3000` répétitions de petit contexte avaient déjà violé l'égalité du rapport.

## Verdict

```text
REJECT_FOR_TESTED_RECURRENCE_FORM
```

Une répétition de pattern/famille ne réinitialise pas la dynamique individuelle de la ligne.

---

# 7. C5 — faire réaliser directement la transition par un caractère de passage

Deux tests ont été faits.

## C5a — secteur de phase → famille

Le caractère de passage entre deux vrais zéros ON a été divisé en trois secteurs de phase et comparé aux familles `0/2/4` sur le million de transitions.

```text
mutual information = 8.4e-7 à 5.9e-6 nats
best 3-sector classifier = 34.1% à 36.6%
majority-family baseline = 43.2%
```

Aucune association utile n'est observée.

## C5b — représentation canonique modulo 6

On associe à l'état premier `r∈{1,5}` la racine `exp(2πir/6)` et à la transition le quotient sortie/entrée. On compare ce quotient au caractère du passage zéro sur le changement d'échelle réel `log(p[n+1]/p[n])`.

Sur les quatre paires ON :

```text
exact matches < 1e-12 = 0 sur 999997 colonnes pour chaque paire
median distance ≈ 1.732
```

## Verdict

```text
REJECT_FULL_CHARACTER_COUPLING
```

Le passage zéro ne réalise pas directement la représentation finie de la transition première. Imposer cette égalité créerait des faux positifs massifs.

---

# 8. C6 — unitarité du caractère de passage

Candidat diagnostique, défini sans `zeroHeight` ni `Reρ` :

```text
passageCharacter(ρ,σ,a) = voiceScaleCharacter(σ,a) / voiceScaleCharacter(ρ,a)
Punit = |passageCharacter| = 1
```

## ON

Pour les quatre passages entre les cinq vrais zéros :

```text
max ||character|-1| = 2.22e-16
```

sur les `999 997` échelles premières testées.

## OFF

Pour la paire réfléchie à une même hauteur :

```text
beta=.49 : modulus 1.0327 → 1.3925
beta=.40 : modulus 1.3797 → 27.4149
beta=.25 : modulus 2.2361 → 3935.2074
```

La détection est parfaite sur les contrôles choisis.

## Mais ce n'est PAS encore `P`

```text
DETECTOR_PASSES_TESTS_BUT_NOT_PRIME_FORCED
```

L'unitarité décrit une propriété des deux lignes. Le corpus ne contient aucun théorème disant que transition/pattern/occurrence impose cette unitarité au passage correspondant.

Elle doit en outre être classifiée formellement contre la circularité : sur la paire réfléchie, elle est manifestement de force critique-line.

---

# 9. C7 — le détecteur de table vient-il vraiment de la grammaire ?

On ajuste, sur `100 000` colonnes réparties sur le census :

```text
log(|step_ρ|/|step_σ|)
 = c + a log(p_n) + b2 1_family2 + b4 1_family4 + résidu.
```

## ON z1/z2

```text
a  = -1.50e-6 ≈ 0
b2 = -1.77e-8
b4 = -9.16e-8
```

## OFF beta=.4/.6 à gamma2

```text
a  = -0.19999624 ≈ -0.2
b2 = +1.81e-7
b4 = +2.69e-7
```

Stress sur `3 betas × 5 hauteurs`, échantillon déterministe de `20 000` colonnes :

```text
beta=.49 : mean slope -0.01999953 ; max family effect 6.1e-9
beta=.40 : mean slope -0.19999527 ; max family effect 6.1e-8
beta=.25 : mean slope -0.49998818 ; max family effect 1.52e-7
```

La pente suit `2β-1` ; les coefficients famille sont plusieurs ordres de grandeur plus petits.

## Verdict

```text
DETECTS_OFFLINE_BUT_SCALE_DOMINATES_GRAMMAR
```

Dans cette candidate, la séparation OFF vient du caractère d'échelle de la ligne, pas d'une rigidité particulière des familles `0/2/4`.

---

# 10. Recoupement avec les théorèmes compilés

L'expérience est cohérente avec les résultats formels déjà présents :

```text
10AS  same column + same prime labels + different row entries
10AS  collective bridge coexists with individual defect
10AM  two prime scales faithfully separate arbitrary complex rows
10AM  reflected-pair character coincidence is target-strength
10AV  off-line reflected defect eventually occurs on every large prime transition
10AV  therefore it meets genuine 2/4 change-family columns
10AV  "no reflected defect on change-family" ↔ RH
```

Ainsi le problème n'est plus de montrer que le défaut atteint la grammaire : **il l'atteint déjà sur des colonnes `2/4` compilées**.

Le problème est de trouver une loi prime-side indépendante disant pourquoi une telle différence de lignes est inadmissible. Les lois de labels actuellement compilées ne le disent pas.

---

# 11. Classification des candidats après E031

```text
C1 transition/famille/pattern/occurrence seuls    REJETÉ
C2 égalité d'entrées de table                     REJETÉ — faux positifs ON
C3 égalité grammarVoiceStep                       REJETÉ — masque 0, faux positifs 2/4
C4 récurrence même pattern/famille                REJETÉ pour la forme testée
C5 caractère = représentation de transition       REJETÉ — faux sur ON
C6 unitarité du caractère de passage              DÉTECTEUR, NON PRIME-FORCÉ, à classifier
C7 dérive des valeurs de table                    DÉTECTEUR, dominée par l'échelle
```

Aucun candidat testé n'instancie encore `IndependentPassageRigidity`.

---

# 12. Conséquence stratégique

Le prochain `P` ne peut plus être un simple invariant de **colonne**.

Il doit être :

```text
ROW-SENSITIVE
+
PRIME-FORCED
+
ORDER/PATTERN AWARE si nécessaire
+
NON SYMÉTRISÉ (sinon la compensation/row-swap blindness revient)
+
compatible avec les lignes ON distinctes
+
refusant spécifiquement la configuration réfléchie same-height.
```

Le candidat naturel à auditer maintenant est donc une **loi d'admissibilité relationnelle de deux lignes**, pas une égalité de lignes : une contrainte sur la façon dont le quotient/caractère de deux lignes peut évoluer le long d'une occurrence ou d'une succession ordonnée de places.

Mais E031 interdit déjà deux formulations :

```text
"même pattern → même ratio"                 faux expérimentalement ;
"transition → caractère fini exact"         faux expérimentalement.
```

La recherche suivante doit donc utiliser une information plus globale de l'histoire première (pont collectif + ordre de lignes + plusieurs colonnes), tout en restant non symétrique et sans réintroduire une propriété équivalente à RH.

---

# 13. Artefacts

```text
research/tour10bb_local_passage_rigidity_candidate_audit_20260811/run_experiment.py
research/tour10bb_local_passage_rigidity_candidate_audit_20260811/RESULTS.json
research/tour10bb_local_passage_rigidity_candidate_audit_20260811/REPORT.md
```
