# E62 — même hauteur / beta différent versus avancement ON par la hauteur

Date : 2026-09-13

## Statut

Cette expérience est un **contrôle de falsification**, jamais une prémisse de preuve. Les valeurs `beta != 1/2` sont des contrôles contrefactuels appliqués aux hauteurs réelles ; elles ne sont jamais déclarées zéros de zêta.

Elle remplace l'ancienne lecture terminale par « nullité » par la comparaison géométrique réellement présente :

- ON : `beta=1/2` reste fixe et la hauteur `T` change entre deux vrais zéros successifs ;
- OFF miroir hypothétique : la hauteur reste la même et `beta` change vers `1-beta`.

## 1. Objets exacts déjà présents dans RHV3

La Tour donne

```text
phi(T,beta) = atan(T/beta)
q(T)        = T/pi
log x_k     = (phi + k*pi)/T
```

et `TowerPrimeGapSpan.lean` donne, pour une arête première canonique `p -> p+`,

```text
D(T;p,p+) = T/pi * log(p+/p).
```

On introduit seulement une coordonnée de lecture, sans choisir de branche :

```text
a(T,beta,p) = T/pi*log(p) - phi(T,beta)/pi.
```

Si `p` appartient réellement à une cellule unitaire de la Tour, `floor(a)` relit son adresse interne et la partie fractionnaire relit sa position dans la cellule. La définition de `a` ne suppose cependant ni l'appartenance à une cellule ni T1.

## 2. Deux lois d'avancement exactes

### ON — variation de T, beta fixe

Pour deux événements successifs `p_i -> p_(i+1)` lus aux deux vraies hauteurs `T_i < T_(i+1)` avec `beta=1/2` :

```text
A_ON = a(T_(i+1),1/2,p_(i+1)) - a(T_i,1/2,p_i)
```

se décompose exactement en :

```text
A_ON
= D(T_i;p_i,p_(i+1))
+ (T_(i+1)-T_i)/pi * log(p_(i+1))
- (phi(T_(i+1),1/2)-phi(T_i,1/2))/pi.
```

Le second terme est la contribution propre de l'accroissement de hauteur.

### contrôle OFF — T gelé, beta seul change

À la même hauteur `T_i`, pour `beta -> 1-beta` :

```text
A_BETA
= a(T_i,1-beta,p_(i+1)) - a(T_i,beta,p_i)
```

et

```text
A_BETA
= D(T_i;p_i,p_(i+1))
- (phi(T_i,1-beta)-phi(T_i,beta))/pi.
```

Le terme d'accroissement de hauteur a disparu. C'est la différence structurelle recherchée ; elle ne fait intervenir aucune « nullité ».

La différence exacte est :

```text
A_ON - A_BETA
= (T_(i+1)-T_i)/pi * log(p_(i+1))
- (phi(T_(i+1),1/2)-phi(T_i,1/2))/pi
+ (phi(T_i,1-beta)-phi(T_i,beta))/pi.
```

## 3. Contrôle numérique indépendant avant exécution VPS

Une reproduction indépendante avec les 100 premières ordonnées `mpmath.zetazero`, la même convention de l'ancre expérimentale `Z_i -> p_(i+1)` que E46, et

```text
beta = 0.10, 0.25, 0.40, 0.45, 0.49
```

donne 99 transitions ON et 495 contrôles à hauteur gelée.

Résultat de cette reproduction :

```text
ON integer-address advance:
  min = 2
  max = 9
  distribution = {2:8, 3:18, 4:20, 5:22, 6:13, 7:13, 8:4, 9:1}

same-T beta-only integer-address advance:
  min = 0
  max = 4
  distribution = {0:75, 1:250, 2:120, 3:45, 4:5}

OFF_CONTROL_ADVANCE < ON_ADVANCE = 495/495
OFF_CONTROL_ADVANCE = ON_ADVANCE = 0/495
OFF_CONTROL_ADVANCE > ON_ADVANCE = 0/495

continuous A_ON - A_BETA:
  positive = 495/495
  minimum observed margin ~= 1.3474002213
  maximum observed margin ~= 6.4150409214
```

Le script `run_experiment.py` doit être exécuté sur le VPS contre `ZETA_ZERO_MANIFEST.json` pour produire le `RESULTS.json` officiel du dépôt. Le résultat ci-dessus est un contrôle indépendant, pas le résultat certifié du run VPS.

## 4. Ce que ce contrôle confirme et ce qu'il ne confirme PAS

Il confirme fortement, sur l'échantillon testé, la proposition qualitative :

```text
la variation de beta à T gelé déplace la Tour,
mais ne reproduit pas l'avancement d'événement observé quand T croît sur la ligne.
```

Mais cela **ne suffit pas encore** à une contradiction universelle.

La raison est maintenant isolée précisément : les adresses périodiques de Tour sont aujourd'hui des coordonnées propres à chaque membre. RHV3 prouve leur relecture depuis les vrais contacts, mais ne possède pas encore de théorème disant comment l'adresse / fenêtre canonique doit être transportée d'un membre au suivant.

Il serait circulaire de poser « même étage » ou un saut d'adresse attendu comme hypothèse. L'ancienne `PMirrorSameStageLogGap` est précisément une telle hypothèse non produite et ne doit pas être réactivée.

## 5. Cible Lean correcte

La cible n'est plus :

```text
Null_Z(E) -> Null_P(Phi(E)).
```

Elle est :

```text
CANONICAL_EVENT_WINDOW_TRANSPORT
```

c'est-à-dire une loi, dérivée de la provenance réelle de la Tour et de `M^Z=M`, qui fixe le déplacement de la fenêtre / incidence portant l'événement lorsqu'on passe au membre canonique suivant.

Une fois cette loi produite, il faudra comparer deux signatures déjà formalisées :

```text
ON :   beta fixe, T change -> width change + event advance
OFF :  T fixe, beta change -> width identique + phase/radial shift
```

et prouver que la seconde ne satisfait pas la loi d'avancement canonique de la première.

## 6. Acquis Lean directement réutilisables

```text
HarmonicTower.lean
  thm_rTowerLogIncidence_shift
  thm_rTowerLogIncidence_successor

TowerTransition.lean
  heightGap / radialGap / phaseGap / widthGap / leftLogShift
  thm_widthGap_eq_heightGap_reciprocal
  thm_contactPlusLogGap_eq_shift_plus_widthGap

TowerTransitionOffSignature.lean
  thm_offTransition_heightGap_zero
  thm_offTransition_widthGap_zero
  thm_offTransition_radialGap_ne_zero
  thm_offTransition_phaseGap_ne_zero
  thm_offTransition_signature

TowerPrimeGapSpan.lean
  TowerPrimeGapSpan
  thm_towerPrimeGapSpan_diff
  thm_towerPrimeGapSpan_eq_iff_height_eq
  thm_towerPrimeGapSpan_gt_iff_height_gt
  thm_towerPrimeGapSpan_heightGap_formula

MemberSensitiveMZCorrespondence.lean
  thm_memberMZOccurrence_eq_canonicalAnchor_unconditional
  thm_memberCanonicalAnchor_succ_of_passage
```

## 7. Verdict actuel

```text
NULLITY_ROUTE = DEPRECATED_FOR_TERMINAL_REASONING
ACTIVE_GEOMETRIC_SIGNATURE = SAME_HEIGHT_DIFFERENT_BETA
EXACT_ON_OFF_ADVANCE_FORMULAS = ESTABLISHED_ALGEBRAICALLY
FINITE_CONTROL = STRONG_SUPPORT_PENDING_VPS_REPLAY
CANONICAL_INTER_MEMBER_WINDOW_TRANSPORT = NOT_YET_PRODUCED
RH_IMPLICATION = NOT_YET_PROVED
LEAN_FINAL_RH_CERTIFIED = false
```

La prochaine construction Lean doit porter sur la loi de transport de fenêtre/événement. Aucun nouveau `Prop` terminal équivalent à RH ne doit être introduit.
