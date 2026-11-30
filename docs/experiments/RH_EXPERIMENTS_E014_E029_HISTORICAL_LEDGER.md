# RH — Ledger historique détaillé E014–E029

## Statut

Ce fichier préserve la granularité du registre `docs/RH_EXPERIMENTS.md` telle qu'elle existait avant la publication centrale E030 / Tour 10BA.

Source de provenance : état du registre au commit :

```text
88bfd59a5d397e776c809f2b25fbcf5dbc16b09b
```

Ce ledger est **historique**. Pour les conclusions actuelles et les reclassifications de portée, l'autorité est `docs/RH_EXPERIMENTS.md`.

---

# E014 — Grammaire première finie à très grande échelle

**Hypothèse.** La grammaire modulo 6 observée sur les premiers reste dans les mêmes états/transitions/classes lorsque de nouveaux gaps bruts apparaissent.

**Résultats historiques.** À `10^8`, le census contenait `π(10^8)=5 761 455` premiers et `5 761 452` gaps dans la région grammaticale. Malgré 96 valeurs de gaps distinctes, la structure restait dans les mêmes états/transitions/classes ; couverture grammaticale 100 %, mismatch de projection 0. À `2×10^8`, de nouveaux gaps/patterns bruts apparaissaient sans nouveau type d'état, transition ou classe.

**Statut historique.** `CONFIRMÉ EXPÉRIMENTALEMENT` sur les domaines finis.

---

# E015 — Tour 23 : reconstruction premiers depuis les zéros

**Question.** Une reconstruction numérique fondée sur les zéros récupère-t-elle les positions premières sur un préfixe réel ?

## Méthode réellement utilisée

Le dossier `research/five_zero_local_to_global_order_experiment_20260801/` utilise une formule de Riemann-J tronquée. Pour une liste d'ordinées positives `gamma_j` :

```text
J_trunc(x)
 = J0(x)
 - Σ_j 2 Re(Ei((1/2 + i gamma_j) log x)),
```

avec :

```text
J0(x)
 = Ei(log x) - log 2
 + integral_x^∞ dt / (t (t^2-1) log t).
```

Chaque ordonnée positive représente donc une **paire conjuguée** `(1/2+iγ, 1/2-iγ)` par le terme `2 Re(...)`. Le dossier historique ne teste pas un zéro complexe seul.

Le comptage premier tronqué est ensuite obtenu par inversion de Möbius :

```text
pi_trunc(x)
 = Σ_{k=1}^{floor(log_2 x)} mu(k)/k * J_trunc(x^(1/k)).
```

Le détecteur d'événements évalue `pi_trunc(n+0.5)` pour chaque entier `n`, arrondit le comptage, puis enregistre un événement chaque fois que ce comptage arrondi augmente.

**Conséquence de portée.** Une paire zéro n'est jamais envoyée vers un premier unique. Sa contribution est une fonction de `x` qui agit sur toute la trajectoire du comptage. De plus, même une configuration dite `isolated_conjugate_pair` conserve toujours le fond `J0(x)` : elle signifie `J0 + une paire`, pas « la paire seule ».

**Résultat historique.** Les rapports historiques consignaient une récupération exacte d'un préfixe, avec plafond numérique lié à la troncature de la somme sur les zéros. Ces résultats ont motivé les théorèmes universels ultérieurs `zeros_prime_count_eq_prime_count`, `zeros_prime_positions_eq_prime_positions`, `zeros_prime_gaps_eq_prime_gaps`.

**Correction Tour 10BC.** Le résumé `exact_initial_prime_event_prefix` compte seulement les événements exacts **jusqu'au premier désaccord**. Le calcul sous-jacent continue pourtant jusqu'à `event_max` ; les configurations isolées/cumulatives ne publiaient simplement pas leurs trajectoires après ce premier désaccord. Tour 10BC réexporte ces trajectoires complètes et ajoute le contrôle `J0` sans zéro.

**Limite.** La preuve formelle ne repose pas sur cette expérience finie.

---

# E016 — Audit chaîne complète sur cinq vrais zéros

Source :

```text
research/five_zero_full_chain_final_audit_20260803/
```

Les cinq vraies hauteurs ont exercé bout à bout une grande partie du pipeline numérique avec contrôles de fuite de données. L'expérience n'a jamais prétendu que cinq zéros représentent l'histoire complète.

**Statut.** `CONFIRMÉ EXPÉRIMENTALEMENT` comme test d'intégration fini.

---

# E017 — Tour 10S : prédicteur fini zéro→premier

Une formule explicite tronquée aux cinq représentants positifs disponibles restait exacte sur le préfixe initial puis produisait `52` là où le vrai premier suivant était `53`.

## Correction d'interprétation Tour 10BC

Le résultat historique « préfixe exact = 15, puis 52 au lieu de 53 » ne signifie pas que le prédicteur cesse ensuite de retrouver des premiers. Le script calcule toutes les positions jusqu'à `event_max=200`; seul le résumé s'arrête au premier mismatch.

Reproduction Tour 10BC sur `x≤200` avec les cinq ordinées haute précision :

```text
5 paires cumulées :
  préfixe exact initial                    = 15
  matches exacts de rang sur tout le rung = 25 / 46 vrais premiers
  matches exacts après le premier mismatch= 10
```

Pour le **comptage arrondi** à chacun des 199 entiers `x=2..200` :

```text
171 / 199 points exactement égaux à pi(x)
13 erreurs = -1
15 erreurs = +1
max |erreur| = 1
```

Le contrôle `J0` sans aucun zéro retrouve déjà un préfixe initial de `4` et `138/199` comptages arrondis exacts ; il est donc obligatoire pour mesurer l'apport propre des zéros.

Le détail est publié dans :

```text
research/tour10bc_pair_continuation_20260811/REPORT.md
research/tour10bc_pair_continuation_20260811/RESULTS_RUNG200.json
research/tour10bc_pair_continuation_20260811/run_experiment.py
```

**Statut historique corrigé.** `RÉFUTÉ EXPÉRIMENTALEMENT` uniquement pour la continuation **parfaitement exacte sans aucun mismatch** du prédicteur tronqué. Le premier mismatch n'est pas une perte définitive d'alignement et ne doit plus servir de critère d'arrêt expérimental.

**Portée.** Ne réfute ni `M^Z=M` ni la reconstruction complète.

---

# E018 — Tour 10T : premiers → zéros, récupération numérique

Source :

```text
research/tour10t_prime_to_zero_recovery_20260806/
```

Récupération primes-only scellée : `5/5`, puis `100/100` hauteurs sur R100. Maximum d'erreur historique ≈ `0.002482432080256558`; médiane ≈ `0.000103671866554578`; tolérance préenregistrée ≈ `0.081307113600306710`.

**Statut.** `CONFIRMÉ EXPÉRIMENTALEMENT` pour la récupération finie primes-only.

---

# E019 — Sept règles canoniques / continuation d'ordre

Les règles injectives testées ne récupéraient pas la continuation complète ; certaines divergeaient immédiatement ou tôt. Les règles purement arithmétiques devenaient non injectives.

**Statut.** `RÉFUTÉ EXPÉRIMENTALEMENT` pour ces sept règles uniquement.

---

# E020 — Audit du décodeur / identité des positions et gaps

`zerosPrimePosition` / `zerosPrimeGap` reconstruisent l'histoire première globale mais ne fournissent pas automatiquement un label individuel zéro↔premier.

**Statut.** `FORMAL-AUDIT PASS` sur cette portée.

---

# E021 — Tour 10N : gap de constellation comme défaut exact

Source :

```text
research/tour10n_constellation_gap_element_20260805/REPORT.md
```

Sur 100 hauteurs certifiées : constellation réelle sans gap exactement nul. Contrôles OFF : cinq positions × trois valeurs de partie réelle (`1/4`, `2/5`, `49/100`) ; `15/15` produisent un gap exactement nul. Contrôles ON : `5/5` modifications restant critiques ne produisent pas de gap nul.

**Statut.** `CONFIRMÉ EXPÉRIMENTALEMENT` ; cohérent avec `off_critical_line_gives_zero_constellation_gap`.

---

# E022 — Tour 10AJ : rigidité individuelle / séparation des paires

Sur 5 zéros avec K=12 : `10/10` paires distinctes ; sur 100 zéros avec K=6 : `4950/4950` distinctes. Les contrôles ON/OFF de séparation passent. Une monotonie auxiliaire avec `|2 Reρ-1|` échoue.

**Statut.** séparation confirmée ; monotonie spécifique réfutée.

---

# E023 — Tour 10AK : récurrence locale de contexte premier

À 1M premiers : 21 512 contextes distincts, 15 276 répétés, environ 296 857 968 paires de répétitions. Holdout : 3000 contextes, 3000 violations de l'égalité de ratio.

**Statut.** `RÉFUTÉ EXPÉRIMENTALEMENT` pour la récurrence du petit contexte local, pas pour la grammaire complète.

---

# E024 — Tours 10AL / 10AC : voies analytiques auxiliaires

Des identités exactes et réductions conditionnelles ont été obtenues, sans dérivation indépendante des conditions de non-croissance/subexponentialité nécessaires à la fermeture.

**Statut.** `FORMAL-AUDIT PASS` pour les identités locales ; aucune fermeture RH.

---

# E025 — Audit historique massif des théorèmes

Inventaire de centaines de modules/blobs Lean et milliers de déclarations pour rechercher un théorème interdisant directement le défaut de hauteur. Aucun verrou indépendant terminal n'a été trouvé à la date de l'audit ; plusieurs candidats étaient conditionnels ou équivalents à la ligne critique.

**Statut.** `FORMAL-AUDIT PASS` comme inventaire à sa date.

---

# E026 — 10Z : aveuglement du CompleteGrammarBlock reconstruit

Les champs de `M^Z` restent égaux à ceux de `M` sous hypothèse hors ligne, parce que `M^Z=M` est inconditionnel.

**Conclusion correcte.** La grammaire première reconstruite reste exactement l'histoire première.

**Conclusion incorrecte historique.** « donc toute rigidité grammaticale est incapable de détecter l'intrus » — reclassifiée.

---

# E027 — 10AN : audit de rigidité de l'implémentation grammaticale

`GrammarRigid` a restauré explicitement les lois gap/transition/famille/bord dans le bloc premier/reconstruit. L'ancienne pseudo-grammaire interne des zéros n'embarquait pas ces rigidités.

**Statut.** `FORMAL-AUDIT PASS` sur le défaut d'implémentation historique.

---

# E028 — 10AO / 10AP : organisme couplé

Création de `RigidCoupledZeroPrimeGrammar`, `FullRigidCoupledZeroPrimeGrammar`, puis `CoupledRigidGrammar` pour rassembler constellation, rigidité première, ordre/rang/densité, successions/occurrences, table zéro×premier et pont collectif.

Le premier push historique contenait six erreurs d'élaboration AO/AP, ensuite réparées dans les tours ultérieurs.

**Statut actuel.** Organisme présent et utilisé par Tour 10BA ; l'historique du défaut initial est conservé.

---

# E029 — 10AQ : tentative de fermeture terminale gelée

Le contexte terminal rassemblait `M^Z=M`, gap nul, cardinalité, rigidités premières et pont collectif. Le `sorry` terminal ne se fermait pas.

Diagnostic historique : aucun terme ne reliait suffisamment un membre ordonné / sa hauteur à un indice de colonne première. La première formulation du maillon manquant était un placement membre→indice possédant dépendance à la hauteur et injectivité.

**Reclassification après E030.** Le placement membre→indice était trop fort et trop vague. La formulation actuelle est :

```text
K+1 membres zéro
→ K passages successifs
↔ K places premières, bijection ordonnée
+ loi indépendante P sur la place
+ gap nul qui réfute P au même passage.
```

**Reclassification ultérieure après E032.** Cette bijection `passage↔place` issue de 10BA est désormais rétrogradée en interface de rang/test tant qu'aucun théorème ne la dérive de l'histoire première. La stratégie active travaille sur lignes individuelles, profils de passages et filtration ordonnée.

---

# Plans historiques P001–P008 préservés

Ces plans avaient été préenregistrés avant E030. Ils restent utiles comme contrôles, avec la stratégie actuelle comme autorité de portée.

## P001 — rigidité première exhaustive sur 1M

Contrôler ordre strict, gaps >0, états `1/5`, quatre transitions, familles `0/2/4`, projection de classe, alternance 2/4, loi de bord, rang, theta, patterns, successions, occurrences et méta-pattern.

**Remarque.** Une grande partie a été exécutée dans E030.

## P002 — signature critique sur cinq vrais zéros

Contrôler réflexion fixe, orbite singleton, hauteurs distinctes, absence de gap nul et quatre gaps positifs.

## P003 — contrôles OFF réfléchis sur cinq hauteurs

Pour chaque hauteur réelle, tester plusieurs `β` (`0.49`, `0.40`, `0.25`) et vérifier réflexion non triviale, paire de cardinal 2, collision de hauteur, perte de cardinalité des hauteurs et gap zéro.

## P004 — miroir numérique du théorème terminal

Après fermeture formelle, extraire la première rigidité réellement utilisée dans la contradiction et construire son miroir numérique ON/OFF.

**Après E030 :** l'observable à rechercher doit être la future loi indépendante de passage `P`, non R11-directe.

## P005 — instanciations formelles/numériques de `M^Z=M`

Séparer explicitement le théorème complet de la reconstruction numérique tronquée.

## P006 — table zéro × premier

Exercer labels, gaps, transitions, familles, poids, cellules et pont collectif sur échantillonnage large ou jusqu'à 5×10^6 cellules si le coût est acceptable.

## P007 — invariance par largeur de fenêtre

Fenêtres `1,2,3,4,5,8,16,32,64`, puis `128,256` si coût raisonnable.

**Après E030 :** la traduction structurelle imposait explicitement `K+1 membres ↔ K passages ↔ K places`; après E032 cette correspondance n'est plus considérée comme démontrée par le seul `Fin K↔Fin K` de 10BA.

## P008 — rapport final de certification

Distinguer formel et numérique : Lean sans `sorry/admit/sorryAx/nouvel axiome`, census 1M sans violation des invariants, cinq zéros ON acceptés, contrôles OFF rejetés, et miroir numérique de la rigidité terminale réellement utilisée.

---

# Règle de lecture actuelle

Pour toute divergence entre ce ledger historique et le registre maître courant :

```text
docs/RH_EXPERIMENTS.md = autorité courante
docs/experiments/RH_EXPERIMENTS_E014_E029_HISTORICAL_LEDGER.md = provenance détaillée
```
