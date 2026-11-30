# Mission Codex — formalisation miroir XI / fermeture non circulaire

Date : 2026-08-26

## But

Formaliser les identités miroir exactes utiles au verrou `A/G` en réutilisant uniquement les théorèmes déjà compilés. Ne PAS supposer une loi de taille, un interlacement global, l'absence d'OFF ou RH.

Lire d'abord :

```text
research/xi_e44_constraint_round_20260826/MIRROR_PAIR_CLOSURE_AUDIT.md
research/xi_e44_constraint_round_20260826/MIRROR_PAIR_TDD_RESULTS.json
RhGapCriterion/P4Port/Analysis/SpecialFunctions/CompletedXi.lean
RhGapCriterion/ZetaConjugationOrbit.lean
RhGapCriterion/TrueZeroQuartet.lean
RhGapCriterion/Round26AVReflectedDifferenceClosedForm.lean
RhGapCriterion/Round26AYReflectedPairMirrorInvariance.lean
```

Pas de web.

## Étape 1 — audit avant code

Vérifier les APIs disponibles pour prouver, sans nouvelle hypothèse :

```text
xi(conj s) = conj(xi(s))
xi(1-s) = xi(s)
```

La seconde existe déjà comme `Complex.riemannXi_one_sub`.

Pour la première : rechercher d'abord un théorème existant sur `completedRiemannZeta₀`, gamma ou xi. Si aucun n'existe, construire la preuve depuis les identités déjà présentes. Ne pas ajouter d'axiome.

## Étape 2 — nouveau module

Créer seulement si les preuves sont réellement disponibles :

```text
RhGapCriterion/XiMirrorChannelReduction.lean
```

Cibles souhaitées, noms adaptables mécaniquement :

```text
riemannXi_conj
riemannXi_sameHeightMirror
xiMirrorEvenChannel
xiMirrorOddChannel
xiMirrorEvenChannel_eq_two_re
xiMirrorOddChannel_eq_two_i_im
xiMirrorOddChannel_center_eq_zero
offline_xi_zero_forces_both_mirror_channels_zero
```

Sémantique à préserver :

- same-height mirror de `s` = `1 - conj s` ;
- `xi(mirror s) = conj(xi(s))` ;
- canal pair = somme des valeurs miroir ;
- canal impair = différence ;
- au centre, le canal impair est identiquement nul ;
- hors centre, si `xi(s)=0`, les deux canaux sont nuls, mais cela n'est PAS une contradiction.

## Étape 3 — interdictions

INTERDIT :

```text
mirror channel zero -> Perron reflected difference zero
ReflectedPairPsiSizeLaw comme hypothèse
ReflectedChangeFamilyCompatibility comme hypothèse
A=0 and G=0 impossible comme hypothèse
all zeros simple
all xi derivative zeros interlace globally
boundary integral vanishes
rightHalfMultiplicityNat = 0
RiemannHypothesis
```

Le fichier doit être une réduction/symétrie uniquement.

## Étape 4 — formaliser les no-go déjà connus

Si possible, ajouter des commentaires/#check vers :

```text
Round26AVReflectedDifferenceClosedForm.reflectedDifferenceEventuallyStrictOnPrimes_proved
Round26AYReflectedPairMirrorInvariance.mirror_effect_is_a_symmetry_not_a_detector
```

Ne pas dupliquer ces théorèmes.

## Étape 5 — route H18

Chercher si l'identité centrale suivante peut être prouvée proprement :

```text
h(t) := xi(1/2 + i t)
G(0,t) = -h'(t)
```

Si `G` n'existe pas encore comme objet Lean, ne pas inventer une API lourde. Une version directe en termes de dérivées de xi est acceptable.

Le but est seulement d'isoler le fait que le canal impair radial au centre est contrôlé par la dérivée du canal central.

## Étape 6 — compilation

Compiler étroitement :

```bash
cd formalization/rh_gap_criterion
lake env lean RhGapCriterion/XiMirrorChannelReduction.lean
```

Puis ajouter l'import root uniquement après PASS et lancer :

```bash
lake build RhGapCriterion
```

Audit obligatoire :

```text
SORRY=0
ADMIT=0
NEW_AXIOM=0
AXIOMS <= propext, Classical.choice, Quot.sound
```

## Étape 7 — classification scientifique obligatoire

Retourner explicitement :

```text
XI_CONJUGATION = LEAN_PROVED / NOT_PROVED
SAME_HEIGHT_MIRROR_CHANNEL = LEAN_PROVED / NOT_PROVED
CENTER_ODD_CHANNEL_AUTOMATIC_ZERO = LEAN_PROVED / NOT_PROVED
OFF_ZERO_REQUIRES_TWO_CHANNELS = LEAN_PROVED / NOT_PROVED
MIRROR_SELF_CANCELLATION_PROVES_RH = false
PERRON_BRIDGE = REFUTED_BY_TDD_M1
SIZE_LAW = OPEN
CENTER_DERIVATIVE_BRIDGE = LEAN_PROVED / NOT_PROVED
RIEMANN_HYPOTHESIS_PROVED = false
```

## Étape 8 — TDD suivant, sans modifier les données

Ne réentraîner aucune loi sur les mêmes données. Prendre H18 comme cible : rechercher les événements qui permettraient à l'interlacement central de se casser lors du déplacement radial :

```text
A-root tangency
G-root tangency
A/G collision
boundary escape
multiple xi zero
```

Classifier pour chacun la condition analytique exacte nécessaire. Le but n'est pas d'affirmer qu'ils n'arrivent pas, mais de réduire l'hypothèse `global interlacing` en une liste minimale d'événements interdits.

Mettre les résultats dans un nouveau JSON et un rapport ; ne promouvoir aucune absence d'événement en théorème sans preuve.
