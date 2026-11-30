# RH — REGISTRE MAÎTRE DES EXPÉRIENCES

## 1. Autorité

Ce document est l'autorité expérimentale du programme RH.

```text
docs/RH_STRATEGIE_SEMANTIQUE.md     = histoire sémantique active
docs/RH_STRATEGIE_MATHEMATIQUE.md   = traduction mathématique active
docs/RH_EXPERIMENTS.md               = expériences / falsifications / contrôles
```

Règle absolue :

```text
EXPÉRIENCE = contrôle / falsification / sélection de formulation
EXPÉRIENCE ≠ preuve de RH
```

Une expérience ne devient jamais une prémisse Lean.

Le détail historique E014–E029 et les plans antérieurs sont conservés dans :

```text
docs/experiments/RH_EXPERIMENTS_E014_E029_HISTORICAL_LEDGER.md
```

Les campagnes E001–E013 restent dans `validation/p4_autoresearch_prime/` et `src/p4_prime_emergence/autoresearch/`.

---

# 2. Index actif

| ID | Objet | Verdict actuel |
|---|---|---|
| E021 | intrusion OFF → gap successif zéro | confirmé expérimentalement + corroboration Lean |
| E022 / 10AJ | lignes individuelles distinctes | confirmé ; interdit fusion/égalité naïve |
| E023 / 10AK | petit contexte répété → même ratio | réfuté, 3000/3000 violations |
| E026 | `M^Z=M` sous OFF | la grammaire première reconstruite reste identique |
| E029 / 10AQ | ancien verrou positionnel | remplacé par interface passage→place |
| E030 / 10BA | **histoire sémantique de l'intrus** | **CENTRAL — validée comme scénario expérimental** |
| E031 / 10BB | **recherche du `P(i)` local indépendant** | **CENTRAL — plusieurs faux candidats éliminés** |

---

# 3. E030 — Tour 10BA — expérience centrale de l'intrus

## 3.1 Question

Tester l'histoire :

```text
membre OFF
→ miroir distinct, même hauteur
→ vrai passage successif de progression 0
→ même rang confronté à une vraie place première progressive
→ aucune réparation par famille/pattern/cardinal.
```

## 3.2 Données

```text
prime census = validation/p4_autoresearch_prime/p4_structured_family_scale_campaign_009/prime_gap_census_N1000000.json
prime count  = 1 000 000
transitions  = 999 997 après les cas initiaux
five zeros   = cinq premières hauteurs de référence
```

## 3.3 Côté premiers

```text
zero prime gaps                 = 0
families                        = {0,2,4}
family 0                        = 432 086
family 2                        = 283 956
family 4                        = 283 955
invalid limited transitions     = 0
family-0 minimum raw gap        = 6
family-0 maximum raw gap        = 150
2/4 change skeleton             = alternance exacte sur le domaine testé
```

Donc :

> **famille 0 = maintien d'état avec progression positive ; famille 0 ≠ gap nul.**

## 3.4 Contrôle ON

Les cinq vrais zéros donnent quatre gaps de hauteur strictement positifs et aucune collision.

## 3.5 Contrôle OFF

À une hauteur réelle `γ`, la paire synthétique :

```text
0.4 + iγ
0.6 + iγ
```

produit un passage successif de hauteur `0`.

Le même défaut reste détecté dans le contrôle adversarial ramené à exactement `5 membres / 4 passages` : E030 ne détecte donc pas seulement un cardinal supplémentaire.

## 3.6 Place famille 0

Le passage nul est exercé face à la vraie place :

```text
23 → 29
gap premier = 6
family = 0
```

Le côté premier avance de `6`, le côté zéro de `0`.

## 3.7 Verdict

```text
SEMANTIC_INTRUDER_STORY                  = CONFIRMÉE EXPÉRIMENTALEMENT
FAMILY_ZERO_CAN_HIDE_ZERO_PROGRESSION    = NON
CARDINAL_ONLY_DETECTOR                   = NON
R11_DIRECT                               = NON VALIDÉE COMME LOI INDÉPENDANTE
```

Artefacts :

```text
research/tour10ba_semantic_intruder_validation_20260811/REPORT.md
research/tour10ba_semantic_intruder_validation_20260811/RESULTS.json
research/tour10ba_semantic_intruder_validation_20260811/run_experiment.py
```

---

# 4. Conséquence de E030

La chaîne est :

```text
A — les places premières sont rigides et progressives              acquis
B — membres/passages/ordre/places/patterns/occurrences R1–R10      structurel
D — OFF → vrai passage successif nul                               acquis
C-direct — "le passage zéro doit progresser"                       force cible / interdit
```

Le prochain objet doit donc être un `P(i)` **différent** de la positivité directe du gap zéro.

---

# 5. E031 — Tour 10BB — audit des candidats locaux `P(i)`

## 5.1 Question

Chercher une propriété qui vérifie simultanément :

```text
PRIME_SIDE_PROVES_P                    true
P n'utilise ni zeroHeight ni Reρ       true
ON passages acceptés                   true
OFF same-height passage rejeté         true
same passage / same place              true
```

Candidats testés : labels de transition/pattern, entrées de table, `grammarVoiceStep`, récurrence de patterns, caractères de passage et effets de famille sur les valeurs.

`PROOF_PREMISE = false`.

## 5.2 Exécution / reproductibilité

Le run de référence a été exécuté dans l'environnement Python de l'assistant avec une génération indépendante des `1 000 000` premiers donnant :

```text
count       = 1 000 000
last prime  = 15 485 863
family 0    = 432 086
family 2    = 283 956
family 4    = 283 955
```

et les cinq ordinées certifiées du manifest du dépôt.

Le harness committé charge directement le census et le manifest canoniques et doit être rejoué sur le VPS pour certification repository-local.

---

# 6. E031-C1 — labels de colonne seuls

```text
transition
famille
pattern
occurrence
frontière
poids grammatical
```

sont forcés côté premiers mais ne lisent aucune valeur du passage zéro.

E030 fournit déjà un passage nul face à une place grammaticalement parfaitement valide. Le corpus 10AS fournit en plus deux lignes avec mêmes labels de colonne et entrées de table différentes.

```text
VERDICT = REJECT_AS_P
```

---

# 7. E031-C2 — égalité des entrées individuelles de table

Sur les quatre passages ON entre les cinq vrais zéros et toutes les colonnes `2/4` :

```text
near equality < 1e-12 = 0 pour chaque paire
minimum relative difference:
  z1-z2 = 0.32556
  z2-z3 = 0.15886
  z3-z4 = 0.17747
  z4-z5 = 0.07605
```

Donc deux membres ON distincts possèdent normalement des lignes différentes.

```text
VERDICT = REJECT_FALSE_POSITIVES_ON_ON_LINE
```

---

# 8. E031-C3 — égalité `grammarVoiceStep`

```text
                         family 0       family 2       family 4
ON z1/z2 equal          432086/432086     0/283956       0/283955
OFF .4/.6 equal         432086/432086     0/283956       0/283955
```

Interprétation :

```text
family 0 : grammarWeight=0 → masque toutes les lignes
family 2/4 : expose les différences ON comme OFF
```

```text
VERDICT = REJECT_MASK_OR_FALSE_POSITIVES
```

---

# 9. E031-C4 — même famille / même pattern → même ratio ?

Pour la paire ON z1/z2, le rapport de normes testé reste constant à précision machine ; pour le contrôle OFF `.4/.6`, il dérive même entre occurrences du **même** pattern.

Exemples longueur 4 :

```text
pattern        occurrences      ON last/first       OFF last/first
2,4,2,4        48 498           ~1                  0.05033
4,2,4,2        48 453           ~1                  0.05383
2,0,4,2        40 630           ~1                  0.07153
4,2,0,4        40 628           ~1                  0.08457
```

Ce résultat complète 10AK (`3000/3000` répétitions du petit contexte violaient déjà l'égalité de ratio).

```text
VERDICT = REJECT_FOR_TESTED_RECURRENCE_FORM
```

---

# 10. E031-C5 — transition réalisée par un caractère fini

## Secteur de phase → famille

```text
mutual information          = 8.4e-7 à 5.9e-6 nats
best 3-sector classifier    = 34.1% à 36.6%
majority-family baseline    = 43.2%
```

## Représentation canonique modulo 6

État `r∈{1,5}` représenté par `exp(2πir/6)` ; transition = quotient sortie/entrée. Comparaison au caractère du passage sur `log(p[n+1]/p[n])` :

```text
exact matches <1e-12 = 0 sur 999 997 colonnes pour chaque paire ON
median complex distance ≈ 1.732
```

Donc la réalisation locale la plus naturelle de la transition par un caractère de passage est fausse sur les contrôles ON.

```text
VERDICT = REJECT_FULL_CHARACTER_COUPLING
```

---

# 11. E031-B — frontières / ordre d'un pattern longueur 4

Pour le passage ON z1/z2, la phase du caractère de passage est conditionnée par les quatre couples entrée→sortie du pattern :

```text
boundary MI = 1.35e-6 nats
circular resultant global = 0.13452
1→1 = 0.13470
1→5 = 0.13434
5→1 = 0.13433
5→5 = 0.13474
```

La classe de frontière ne concentre donc pas davantage la phase dans cette représentation testée.

```text
VERDICT = NO_BOUNDARY_PHASE_LOCK_IN_TESTED_FORM
```

---

# 12. E031-C6 — unitarité du caractère de passage

Candidat défini sans appel explicite à `zeroHeight` ou `Reρ` :

```text
passageCharacter(ρ,σ,a)
 = voiceScaleCharacter(σ,a) / voiceScaleCharacter(ρ,a)

Punit := |passageCharacter| = 1
```

## ON

Pour les quatre passages des cinq vrais zéros :

```text
max ||character|-1| = 2.22e-16
```

## OFF reflété

```text
beta=.49 : modulus 1.0327 → 1.3925
beta=.40 : modulus 1.3797 → 27.4149
beta=.25 : modulus 2.2361 → 3935.2074
```

Le détecteur est parfait sur les contrôles testés.

Mais :

```text
PRIME_GRAMMAR_FORCES_Punit = NON ÉTABLI
```

et cette candidate doit être classifiée formellement contre la circularité avant tout usage : sur une paire réfléchie elle est manifestement de force critical-line.

```text
VERDICT = DETECTOR_PASSES_TESTS_BUT_NOT_PRIME_FORCED
```

---

# 13. E031-C7 — la séparation de table vient-elle de la famille ?

Régression sur `100 000` colonnes :

```text
log(|stepρ|/|stepσ|)
 = c + a log(p_n) + b2 I_family2 + b4 I_family4 + residual
```

ON z1/z2 :

```text
a  = -1.50e-6 ≈ 0
b2 = -1.77e-8
b4 = -9.16e-8
```

OFF `.4/.6` :

```text
a  = -0.19999624 ≈ -0.2
b2 = +1.81e-7
b4 = +2.69e-7
```

Stress `3 beta × 5 hauteurs` :

```text
beta=.49 slope ≈ -0.01999953 ; max family effect 6.1e-9
beta=.40 slope ≈ -0.19999527 ; max family effect 6.1e-8
beta=.25 slope ≈ -0.49998818 ; max family effect 1.52e-7
```

Dans cette candidate, l'échelle explique la séparation ; la famille ajoute un effet négligeable.

```text
VERDICT = DETECTS_OFFLINE_BUT_SCALE_DOMINATES_GRAMMAR
```

---

# 14. Recoupement formel de E031

Les résultats numériques sont cohérents avec les théorèmes déjà compilés :

```text
10AS : mêmes labels de colonne + entrées individuelles différentes
10AM : deux échelles premières séparent fidèlement les lignes complexes
10AV : OFF → défaut réfléchi sur un tail co-fini des colonnes
10AV : ce tail rencontre de vraies colonnes de changement 2/4
10AV : "aucun défaut réfléchi sur change-family" ↔ RH
```

Donc :

> le défaut hors ligne atteint déjà des colonnes où la grammaire change réellement ; ce qui manque est une **loi d'admissibilité des valeurs**, pas un meilleur détecteur de défaut.

---

# 15. Correction sémantique produite par E031 : R6a / R6b

Le raccord 10BA contenait :

```text
R6 = la place attribuée porte sa transition canonique.
```

E031 montre que cette phrase ne suffit pas pour faire agir la transition sur les deux membres zéro.

Il faut distinguer :

```text
R6a — PLACE TRANSITION EXACT
      la place possède gap/famille/transition/pattern canoniques.
      STATUT : ACQUIS.

R6b — PASSAGE REALIZES TRANSITION
      les valeurs des deux lignes zéro satisfont une relation réellement imposée
      par cette transition/pattern/occurrence.
      STATUT : OUVERT.
```

`R6b` ne peut pas être un champ arbitraire : la relation doit être définie canoniquement depuis les valeurs de lignes et prouvée depuis l'histoire première.

La réalisation la plus naturelle par caractère modulo 6 a été réfutée par E031-C5.

---

# 16. Candidat survivant après E031

Aucun candidat local testé n'instancie `IndependentPassageRigidity`.

La classe encore ouverte est :

```text
ROW-SENSITIVE
+
PRIME-FORCED
+
MULTI-COLUMN / ORDER-AWARE si nécessaire
+
NON SYMÉTRIQUE sous permutation des lignes
+
compatible avec deux lignes ON distinctes
+
refusant la paire réfléchie same-height
```

Le prochain objet doit donc être une **loi relationnelle d'admissibilité de deux lignes**, et non :

```text
une égalité de lignes ;
un simple label ;
une récurrence de pattern ;
une égalité à une racine finie ;
la positivité du gap zéro ;
l'unitarité supposée sans preuve prime-side.
```

---

# 17. Artefacts E031

```text
research/tour10bb_local_passage_rigidity_candidate_audit_20260811/run_experiment.py
research/tour10bb_local_passage_rigidity_candidate_audit_20260811/RESULTS.json
research/tour10bb_local_passage_rigidity_candidate_audit_20260811/BOUNDARY_ORDER_RESULTS.json
research/tour10bb_local_passage_rigidity_candidate_audit_20260811/REPORT.md
formalization/rh_gap_criterion/RhGapCriterion/Round26BBLocalPassageRigidityAudit.lean
```

Le fichier Lean 10BB est livré comme source d'audit et doit être compilé avant import agrégé.

---

# 18. Prochaine campagne préenregistrée

## P012 — réalisation relationnelle multi-colonnes

Chercher une relation `Rel(ρ,σ, occurrence)` qui :

```text
1. consomme réellement plusieurs valeurs individuelles de table ;
2. dépend de l'ordre des colonnes / occurrence et pas seulement de leurs labels ;
3. est satisfaite par les quatre passages ON ;
4. échoue pour les 15 contrôles OFF réfléchis ;
5. peut être dérivée d'une identité première existante, pas ajustée aux données ;
6. reste non circulaire après classification Lean.
```

Premiers sous-candidats à auditer :

```text
P012-A : quotient/cross-ratio de deux lignes sur deux ou trois colonnes ;
P012-B : fonctionnelle ordonnée de lignes utilisant grammarVoiceRow sans somme symétrique ;
P012-C : combinaison de l'identité collective de colonne avec un terme ordonné qui empêche la compensation REST.
```

Aucun de ces candidats n'est promu avant expérience + audit anti-circularité.

---

# 19. E033 — INVALIDÉ EN PARTIE, puis E034 — Tour 10BG

## 19.1 E033 bloc 1 — plancher AM-GM : VALIDE, conservé

Script `docs/experiments/exp_10bg_floor_and_weight_cancellation.py`.

```text
HYPOTHÈSE   la forme close 10AV, écrite en t = x^(2β-1), admet hors ligne un minimum
            FINI et ATTEINT de N(x) = ‖Dρ(x)‖²/x, égal à F = 2√(AB) + 2C ≥ 0.
OBSERVABLE  N, son minimum, F, l'écart relatif, le signe de F.
CONTRÔLE    β ∈ {0.50,0.49,0.51,0.40,0.60,0.25,0.75,0.90} ; γ ∈ {14.134725,21.022040,100,1000}.
CRITÈRE PASS  F ≥ 0 partout ; min N = F ; minimiseur fini.
RÉSULTAT      bloc 1c (sans grille, au minimiseur en forme close t* = √(B/A)) :
              28/28 cas, écart relatif ≤ 2.1e-11, F ≥ 0 partout ; contrôle β=0.50 : F = 0.
VERDICT = PASS
```

Réparation de résolution déclarée : les blocs 1 et 1b scannaient une grille en `x` trop
grossière pour un exposant `2β-1` petit ; le bloc 1c évalue sans grille.

## 19.2 E033 bloc 2 — INVALIDÉ

`Round26BFRealProgressionScientificAudit.lean` définit le porteur

```text
reflectedGrammarCovariation ρ n K = Σ_{k<K} grammarWeight(n,k) · ( D(p(n+k+1)) - D(p(n+k)) ).
```

E033 bloc 2 calculait `Σ wₖ · D(pₖ)` — **une fonctionnelle différente**. Le bloc ne mesurait
donc pas le porteur BF, et toute conclusion quantitative à son sujet est **retirée**, en
particulier :

```text
« l'alternance 2/4 donne un gain universel √K, R_real ~ K⁻¹ vs R_rand ~ K^(-1/2) »   RETIRÉ
« toute borne issue de l'alternance 2/4 est morte »                                  RETIRÉ
```

Aucun théorème n'a jamais dépendu de ce bloc.

## 19.3 E034 — le VRAI porteur BF, et le domaine du minimum

Script `docs/experiments/exp_10bg_corrected_bf_carrier.py`. VPS 8 CPU / 32 Go, ~4 min.

### Bloc A — porteur BF exact

```text
HYPOTHÈSE   si l'alternance 2/4 produisait une cancellation systématique SUR LE PORTEUR BF,
            les vrais poids battraient un contrôle à signes aléatoires d'un facteur croissant.
OBSERVABLE  R(K) = |Σ wₖ Δₖ| / Σ |wₖ| ‖Δₖ‖,  Δₖ = D(p(n+k+1)) - D(p(n+k)),
            wₖ = +1 si gnat(n+k)%6=4, -1 si =2, 0 sinon (grammarWeight_eq_family_signed).
CONTRÔLE    signes aléatoires (médiane sur 5 graines), tout-+1 ; β ∈ {0.51,0.60,0.75,0.90} ;
            γ ∈ {14.134725,1000} ; K ∈ {10,10²,10³,10⁴,10⁵} ; n=2 ; crible réel à 2·10⁶.
CRITÈRE PASS  R_real à un facteur ≤ 10 du contrôle aléatoire pour K ≥ 10³, sans décroissance
              en puissance de K du rapport real/rand.
CRITÈRE FAIL  R_real décroît polynomialement plus vite que le contrôle.
```

```text
β=0.51, γ≈14.13   K=10³      K=10⁴      K=10⁵
R_real            2.081e-02  4.230e-03  4.077e-03
R_rand (médiane)  4.374e-02  1.561e-02  8.111e-03
R_ones            1.643e-02  5.531e-02  4.178e-02
real/rand         0.476      0.271      0.503

VERDICT = PASS — aucune cancellation anormale sur le porteur BF.
```

Contrôle indépendant fourni par la revue (`β=.51`, `γ≈14.13`, `K=10⁵` : `R_real ≈ 4.07e-3`,
`R_random ≈ 4.53e-3`) : **reproduit** (`R_real = 4.077e-3`; le contrôle aléatoire dépend de la
graine, même ordre).

`PASS` signifie ici : aucune cancellation anormale. Cela ne prouve AUCUNE borne. **H-A reste
OUVERTE**, ni fermée par une loi de cancellation ni fermée contre une telle loi.

### Bloc B — l'échelle réalisante est-elle une colonne première ?

```text
HYPOTHÈSE   reflectedNormSqProfile_floor_attained produit un réel x > 0 quelconque ; si
            x* < 2, l'échelle réalisante est hors du domaine des colonnes premières.
OBSERVABLE  x* = √(B/A)^(1/(2β-1)), comparé à 2.
CRITÈRE PASS  x* < 2 dans les cas testés.
```

```text
γ ≈ 14.1347 → x* ≈ 1.00997315      γ ≈ 21.0220 → x* ≈ 1.00451798
γ = 100     → x* ≈ 1.00019998      γ = 1000    → x* ≈ 1.00000200
28/28 cas : x* < 2.        VERDICT = PASS
```

Contrôle indépendant fourni (`γ≈14.13 → x*≈1.00997`, `γ=1000 → x*≈1.000002`) : **reproduit
exactement**.

Conséquence : toute déduction « minimum atteint ⇒ lecture locale première impossible » est
INVALIDE et retirée. La route locale reste OUVERTE.

## 19.4 Artefacts

```text
docs/experiments/exp_10bg_floor_and_weight_cancellation.py   (bloc 1 valide, bloc 2 invalidé)
docs/experiments/exp_10bg_corrected_bf_carrier.py            (E034)
formalization/rh_gap_criterion/RhGapCriterion/Round26BGRealProgressionFloorAudit.lean
formalization/rh_gap_criterion/RhGapCriterion/Round26BGCorrectivePhaseCandidate.lean
```

## 19.5 Campagnes ouvertes

`P012-A`, `P012-B`, `P012-C` restent TOUS ouverts : aucun n'a été éliminé par un théorème
quantifiant sur sa classe. S'y ajoute, à titre de piste seulement :

`P014 — uniformité du plancher`. `reflectedFloor ρ > 0` est acquis hors ligne mais dépend de
`ρ`. Question ouverte, sans candidat promu : existe-t-il une minoration de `reflectedFloor`
dérivable de l'histoire première, ou une raison prouvée qu'il n'en existe pas ?

---

# 20. E035 — Tour 10BH — raccord axe des hauteurs ↔ grammaire première

## 20.1 Question et garde-fou

Tester expérimentalement la correction d'architecture suivante :

```text
u = log x
rho = beta + i gamma
x^rho = x^beta · exp(i gamma u)
```

La hauteur `gamma` est donc une fréquence exacte sur l'axe logarithmique premier. La question n'est pas d'identifier numériquement un gap zéro à un gap premier, mais de déterminer si les **passages successifs de hauteur** portent la même grammaire première, une grammaire compatible, ou seulement une relation plus faible.

```text
EXPERIENCE_ONLY = true
LEAN_PREMISE = false
RH_CLAIM = false
```

Données :

```text
premiers indépendamment criblés jusqu'à 20 000 000 = 1 270 607
ordinées indépendamment générées par mpmath.zetazero, mp.dps=40 = 100
passages de hauteur DeltaGamma = 99
classes premières utilisées = {0,2,4}
modes canoniques = T/B/O
```

## 20.2 E035-E0 — pont spectral global

Observable : signal premier total sur `u=log x`, pics spectraux extraits sans utiliser les `gamma`, appariement un-à-un, puis 500 ensembles de fréquences leurres.

```text
resolution DeltaGamma              = 0.826636750
half resolution                    = 0.413318375
unique blind matches first 20      = 16/20
median amplitude(true)/amplitude(decoy) = 4.568765
q05 of that ratio over 500 nulls   = 3.282609
null trials with ratio <= 1        = 0/500
```

```text
VERDICT = PASS_AS_NUMERICAL_BRIDGE
```

Portée : le raccord `axe premier ↔ hauteurs gamma` est fortement reproduit numériquement. Cela ne fournit encore aucune grammaire des passages.

## 20.3 E035-E1 — porteur mixte des deux axes

Définitions canoniques testées :

```text
Phi(j,n)   = gamma_j · log p_n
DeltaGamma_j = gamma_(j+1) - gamma_j
DeltaLogPrime_n = log p_(n+1) - log p_n
Omega(j,n) = DeltaGamma_j · DeltaLogPrime_n
```

Identité de différence mixte :

```text
Phi(j+1,n+1) - Phi(j+1,n) - Phi(j,n+1) + Phi(j,n) = Omega(j,n)
```

5000 couples aléatoires : erreur flottante maximale `7.85e-13`. Le double télescopage vers les bords est reproduit à l'erreur machine.

```text
VERDICT = PASS_EXACT_ALGEBRA_NUMERIC_CONTROL
```

Ce porteur ne choisit aucune correspondance arbitraire `zero-index ↔ prime-index`.

## 20.4 E035-E2 — première hypothèse : même grammaire, forme forte

Candidat strict : les coefficients spectraux des trois classes premières possèdent une direction complexe fixe, indépendante de la hauteur et de la fenêtre.

Deux contrôles :

```text
held-out relative error median = 4.116041
held-out p90                   = 16.434164
pairwise class-direction coherence:
  window 1 = 0.584
  window 2 = 0.698
  window 3 = 0.638
exact fixed direction would require coherence = 1
```

```text
VERDICT = REFUTED_FOR_FIXED_CLASS_DIRECTION_ONLY
```

Portée rigoureuse : seule cette réalisation linéaire fixe de « même grammaire » est réfutée. Toute autre grammaire identique possible et toute relation compatible restent ouvertes.

## 20.5 E035-E3 — grammaire compatible dépendante de gamma

Candidat plus faible : chaque `gamma` peut porter sa propre signature de classes, mais cette signature doit être stable sur trois fenêtres logarithmiques disjointes.

Métrique principale sans division par `T` : cohérence complexe des vecteurs de classes. Null : 100 permutations indépendantes des labels de classe.

```text
real median coherence         = 0.581830
null median                   = 0.522136
null q95                      = 0.607995
fraction null >= real         = 0.14
```

```text
VERDICT = UNSUPPORTED_NOT_REFUTED
```

Le réel est légèrement supérieur au null médian mais n'est pas statistiquement exceptionnel. Aucun morphisme compatible n'est promu.

## 20.6 E035-E4 — ordre des 99 passages de hauteur

Signature testée :

```text
Q(j,c) = mean_{passages premiers de classe c} exp(i DeltaGamma_j log p_n)
```

Contrôles : 1000 permutations de l'ordre des 99 gaps, faibles perturbations des hauteurs, gaps IID positifs rescalés au même span, insertion d'un gap nul.

```text
percentile du vrai ordre parmi permutations = 0.483
z-score réel vs faibles perturbations        = 0.039
percentile réel vs IID même span             = 0.000
collision insertion roughness impact         = 0.843 .. 12.396
```

```text
VERDICT = NO_ORDER_GRAMMAR_EVIDENCE_IN_TESTED_SIGNATURE
```

Interprétation autorisée : la distribution des vraies valeurs de gaps est nettement différente du contrôle IID, mais l'ordre n'est pas exceptionnel puisque sa permutation donne un résultat banal. Aucune grammaire d'ordre n'est démontrée.

## 20.7 E035-E5 — collision et information perdue

Pour une collision de hauteur :

```text
DeltaGamma = 0
Omega = 0
exp(i Omega) = 1 pour toute transition première
class vector = (1,1,1)
T = 3 ; B = 0 ; O = 0
```

Mais le noyau local `exp(i DeltaGamma DeltaLogPrime)` est presque dégénéré même pour les vrais passages :

```text
minimum real-gap distance to collision = 7.410e-06
median real-gap distance to collision  = 2.135e-05
```

Donc le pas adjacent premier `DeltaLogPrime` est trop petit pour constituer seul une rigidité locale forte à grande échelle.

Contrôle de perte d'information : deux membres de même hauteur mais de `beta` différents ont exactement la même phase `exp(i gamma u)` ; le canal de hauteur seul est aveugle à `beta`. En revanche, le porteur complet coefficient/amplitude distingue fortement une paire réfléchie d'un double contrôle à `beta=1/2` :

```text
beta=.55 median relative difference = 0.218834 ; at Xmax = 0.374109
beta=.60 median relative difference = 0.971067 ; at Xmax = 1.776269
beta=.75 median relative difference = 11.914159 ; at Xmax = 32.352059
beta=.90 median relative difference = 89.603630 ; at Xmax = 413.305266
```

```text
VERDICT = HEIGHT_PHASE_LOCAL_KERNEL_DEGENERATE_BUT_AMPLITUDE_CHANNEL_SEPARATES
```

Conséquence expérimentale : une future relation de hauteur ne doit pas perdre membre, multiplicité et information d'amplitude/identité.

## 20.8 E035-E6 — gate de formalisation

Le candidat E2 est réfuté dans sa forme testée ; E3 n'est pas soutenu. Donc aucune nouvelle grammaire n'est promue en Lean.

Objets canoniques jugés suffisamment stables pour une éventuelle formalisation séparée :

```text
u = log x
exp(i gamma u)
DeltaGamma
DeltaLogPrime
Omega = DeltaGamma * DeltaLogPrime
mixed finite-difference identity
two-axis telescoping
DeltaGamma = 0 -> Omega = 0 -> exp(i Omega) = 1
```

```text
VERDICT = GATE_NOT_PASSED_FOR_GRAMMAR_FORMALIZATION
```

## 20.9 Conclusion scientifique E035

```text
AXIS_BRIDGE_CONFIRMED_NUMERICALLY                 = YES
FIXED_SAME_GRAMMAR_REALIZATION                    = REFUTED_IN_TESTED_FORM
COMPATIBLE_GRAMMAR                                = UNSUPPORTED_NOT_REFUTED
HEIGHT_GAP_ORDER_GRAMMAR                          = NO_EVIDENCE_IN_TESTED_SIGNATURE
LOCAL_DELTA_GAMMA_TIMES_DELTA_LOG_PRIME_KERNEL    = NEAR_DEGENERATE
COLLISION_HEIGHT_DEGENERACY                       = EXACT
HEIGHT_PHASE_RETAINS_BETA_INFORMATION             = NO
FULL_AMPLITUDE_IDENTITY_CHANNEL_SEPARATES_OFFLINE = YES_NUMERICALLY
NEW_LEAN_GRAMMAR_PROMOTED                         = NO
```

Le résultat le plus important pour la suite est négatif mais structurant : le pont spectral des axes est réel, mais **la première grammaire commune testée n'est pas la bonne**. Le prochain candidat doit exploiter une phase cumulative / une fenêtre de passages et conserver l'identité/amplitude, sans retomber dans un appariement local arbitraire.

Artefacts :

```text
research/tour10bh_height_grammar_bridge_20260812/REPORT.md
research/tour10bh_height_grammar_bridge_20260812/RESULTS_SUMMARY.json
```

---

# 21. E036 — Tour 10BI — grammaire transformée des hauteurs de zéros

## 21.1 Méthode historique répliquée

Audit Git : TabICLv2 a participé à l'architecture exploratoire amont, mais la grammaire forte finale des premiers n'a pas été produite par un modèle opaque. La chaîne réellement utilisée a été : objets de vérité exacts et transformations locales (Campaign 004) → extraction déterministe de règles (Campaign 005) → réduction arithmétique à `Q={1,5} mod 6`, quatre transformations, projection complète et méta-pattern fini prouvé en Lean (Round 5).

E036 applique donc le même principe aux hauteurs : aucune moyenne, corrélation, régression ou précision de classifieur ne peut promouvoir une règle.

```text
K = 1000 vrais zéros numériques
passages = 999
DISCOVERY = 1..500
HOLDOUT   = 501..1000
EXPERIENCE_ONLY = true
LEAN_PREMISE = false
```

## 21.2 Coordonnée sinusoïdale canonique

Pour chaque hauteur :

```text
theta(gamma_k)/pi = q_k + r_k
q_k = floor(theta(gamma_k)/pi)
0 <= r_k < 1
s_k = q_k mod 2
```

`q_k` compte les demi-périodes de phase franchies ; `s_k` est l'état binaire de phase. Le passage numérique réel est conservé :

```text
Delta(theta/pi) = Delta q + Delta r
```

Aucun seuil n'est ajusté.

## 21.3 Quatre transformations — exact sur 1000

Sur les 999 passages :

```text
00 = 48
01 = 459
10 = 460
11 = 32
```

Les quatre transformations apparaissent dans chacun des quatre blocs disjoints de 250 zéros.

```text
Delta q = 0 : 42
Delta q = 1 : 917
Delta q = 2 : 38
Delta q = 3 : 2
```

Loi de projection :

```text
s_(k+1) != s_k  <=>  Delta q_k impair
violations = 0 / 999
```

Après retrait des maintiens `00/11`, `01` et `10` alternent exactement : `0` violation. La somme des changements d'état télescope exactement vers les deux bords : résidu `0`.

## 21.4 Même squelette abstrait que la grammaire première

Coder les premiers par :

```text
b_n = 0 si p_n mod 6 = 1
b_n = 1 si p_n mod 6 = 5
```

Alors :

```text
p_n = 6 A_n + 1 + 4 b_n
gap_n = 6 Delta A_n + 4 Delta b_n
```

Et puisque `q_k = 2 C_k + s_k` :

```text
theta(gamma_k)/pi = 2 C_k + s_k + r_k
Delta(theta/pi)   = 2 Delta C_k + Delta s_k + Delta r_k
```

Les porteurs numériques sont différents, mais les deux réalisations ont exactement : deux états, quatre transformations dirigées, maintien/changement, alternance des changements dirigés et cobord de frontière.

Sur les 1000 premiers premiers : projection mod-6 `0` violation, alternance des changements `0` violation, résidu de bord `0`.

## 21.5 Contrôle de généricité — le squelette seul ne suffit pas

Les mêmes 999 gaps de hauteur ont été réordonnés : ordre inversé, tri croissant, tri décroissant, décalage cyclique.

Tous ces faux historiques monotones conservent eux aussi :

```text
les quatre transformations
projection violations = 0
change-alternation violations = 0
phase-lift progression violations = 0
```

Donc :

```text
FOUR_TRANSFORM_SKELETON_ZERO_SPECIFIC = false
```

Le squelette est exact et constitue un porteur candidat ; il n'est pas à lui seul une loi propre aux zéros.

## 21.6 Le relèvement `(q,r)` conserve la collision

Une collision de hauteur donne exactement :

```text
Delta gamma = 0
Delta theta = 0
Delta q     = 0
Delta r     = 0
```

Le passage réel n'est donc plus détruit par le simple label de maintien. Mais toute suite strictement croissante satisfait aussi la progression du relèvement ; cette propriété seule n'est pas discriminante.

## 21.7 Première propriété d'ordre zéro-spécifique — découverte + holdout

Définition testée :

```text
e_k = q_k - (k - 2)
```

Découverte `1..500` :

```text
e=-1 : 5
e= 0 : 487
e=+1 : 8
outside |e|<=1 = 0
e=+1 => r<1/4 : 0 violation
e=-1 => r>3/4 : 0 violation
```

Holdout `501..1000`, sans changer la règle :

```text
e=-1 : 11
e= 0 : 471
e=+1 : 18
outside |e|<=1 = 0
e=+1 => r<1/4 : 0 violation
e=-1 => r>3/4 : 0 violation
```

Sur 1000 :

```text
e=-1 : 16
e= 0 : 958
e=+1 : 26
r | e=+1 : 0.0051830644 .. 0.2265520773
r | e=-1 : 0.7657465045 .. 0.9966750884
```

Les contrôles réordonnés détruisent cette structure : ordre inversé `997` valeurs hors `|e|<=1`, tri croissant `997`, tri décroissant `989`; le décalage cyclique conserve `|e|<=1` mais produit `165` violations de la règle résiduelle.

Cette propriété est donc une découverte exacte sur le périmètre 1000, reproduite sur un holdout disjoint. **Elle n'est pas promue universellement** : aucune extrapolation à tous les zéros n'est autorisée.

## 21.8 Contrôle directement à l'échelle 4

Avec :

```text
q4_k = floor(gamma_k * log(4) / pi)
s4_k = q4_k mod 2
```

sur 999 passages :

```text
00 = 205
01 = 294
10 = 294
11 = 206
projection violations = 0
change-alternation violations = 0
boundary residual = 0
```

La structure à quatre transformations réapparaît exactement, mais reste générique au codage binaire.

## 21.9 Verdict

```text
TABICLV2_CREATED_FINAL_PRIME_GRAMMAR          = false
DETERMINISTIC_EXTRACTION_THEN_LEAN_RIGIDITY  = true

ZERO_HEIGHT_SINUSOIDAL_BINARY_STATE_FOUND     = true
FOUR_TRANSFORM_SKELETON_ON_1000_ZEROS         = exact / zero violations
SAME_ABSTRACT_META_PATTERN_AS_PRIME_GRAPH      = candidate supported exactly
RAW_GAPS_PATTERNS_FAMILIES_IDENTIFIED          = false
PHASE_LIFT_PRESERVES_TRUE_HEIGHT_PASSAGE       = true
FOUR_TRANSFORM_SKELETON_ZERO_SPECIFIC          = false

ORDER_SENSITIVE_GRAM_PHASE_PATTERN_500         = found
ORDER_SENSITIVE_GRAM_PHASE_PATTERN_HOLDOUT_500 = reproduced exactly
ORDER_SENSITIVE_GRAM_PHASE_PATTERN_UNIVERSAL   = not claimed
NEW_LEAN_GRAMMAR_PROMOTED                      = no
```

Conclusion : l'hypothèse « le méta-pattern et les quatre transformations survivent sous une transformation sinusoïdale, tandis que gaps/patterns/familles ne sont pas copiés » est désormais un **candidat expérimental précis**. La rigidité terminale manque encore : il faut une loi exacte propre aux vrais zéros et forcée côté premiers agissant sur le passage relevé `(Delta q, Delta r)` ou un porteur équivalent.

Artefacts :

```text
research/tour10bi_zero_height_phase_grammar_20260812/run_zero_height_phase_grammar.py
research/tour10bi_zero_height_phase_grammar_20260812/RESULTS.json
research/tour10bi_zero_height_phase_grammar_20260812/REPORT.md
```
