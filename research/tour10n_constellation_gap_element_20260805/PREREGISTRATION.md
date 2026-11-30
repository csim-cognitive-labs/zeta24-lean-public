# PRÉENREGISTREMENT — Tour 10N — l'élément ÉCART de la constellation

AUTORITÉ SÉMANTIQUE LUE = true
PREFLIGHT P1–P12 = PASS

## 1. Objets mathématiques exacts étudiés

- la constellation réelle des zéros non triviaux de hauteur bornée, prise par ses
  représentants de hauteur strictement positive ;
- la suite ordonnée des hauteurs de cette constellation ;
- la suite des écarts entre hauteurs consécutives de cette constellation ;
- le réfléchi-conjugué `1 - conj ρ` d'un membre.

Ces objets sont ceux déjà compilés sous les noms `positiveRepresentatives`,
`orderedPositiveRepresentatives`, `constellationHeights`, `constellationGaps`.

## 2. Acquis consommés

- un membre hors de la ligne critique possède un réfléchi-conjugué distinct, de même
  hauteur, qui est lui aussi un membre de la même constellation ;
- les hauteurs de la constellation sont ordonnées au sens large ;
- les écarts de la constellation sont positifs ou nuls.

## 3. Unique proposition locale examinée

> La différence propre imposée par la présence d'un membre hors de la ligne critique
> est portée par l'élément ÉCART de la constellation, et elle y prend la valeur
> EXACTE `0`.

## 4. Domaine exact retrouvé sans perturbation

Les cent premières hauteurs certifiées du manifeste `ZETA_ZERO_MANIFEST.json`,
à vingt-six chiffres significatifs, prises dans leur ordre réel.

Aucune extension au-delà de ce domaine n'est autorisée dans cette expérience.

## 5. Modification expérimentale préenregistrée

Deux altérations fabriquées, utilisées UNIQUEMENT comme contrôles :

- **Contrôle hors ligne.** À une position choisie, le membre réel de hauteur `γ` est
  remplacé par la paire `(β + iγ, (1 − β) + iγ)` avec `β ∈ {1/4, 2/5, 49/100}`.
  Cette paire est exactement celle que la symétrie impose : les deux membres sont
  distincts et portent la même hauteur.
- **Contrôle sur ligne (spécificité).** À la même position, la hauteur réelle est
  déplacée d'une quantité rationnelle qui conserve l'ordre et la distinction des
  hauteurs, tous les membres restant sur la ligne critique.

Aucune de ces altérations n'est une prémisse de preuve.

## 6. Première différence exacte recherchée

La première position, dans l'ordre réel des écarts, où l'écart de la constellation
altérée diffère de l'écart de la constellation réelle ; et la valeur exacte prise en
cette position.

## 7. Décision préenregistrée

- **A — HYPOTHÈSE SOUTENUE** si, sous le contrôle hors ligne, un écart vaut exactement
  `0`, et si aucun écart de la constellation réelle ni du contrôle sur ligne ne vaut
  `0`.
- **B — PARTIELLEMENT SOUTENUE** si un écart nul apparaît hors ligne mais apparaît
  aussi sous le contrôle sur ligne.
- **C — RÉFUTÉE À PORTÉE EXACTE** si aucun écart nul n'apparaît sous le contrôle hors
  ligne.
- **D — NON DÉCISIVE** si l'arithmétique employée ne permet pas de décider l'égalité
  à `0`.

## 8. Conclusions autorisées et interdites

Autorisé : nommer l'élément de la grammaire complète qui porte la différence, et la
valeur exacte qu'il y prend.

Interdit : conclure que la ligne critique est démontrée ; conclure qu'un verrou
sémantique est fermé ; transformer une observation finie en énoncé universel ;
présenter un contrôle fabriqué comme une preuve sur les vrais zéros ; utiliser un
score, un pourcentage, une corrélation ou un seuil.

## 9. Plafond de temps et ressources

```text
WALL_CLOCK_LIMIT_SECONDS = 1800
EXPERIMENT_HARD_STOP_SECONDS = 1200
```

Un seul processus. Arithmétique rationnelle exacte, aucune bibliothèque numérique
parallèle.

## 10. Validations

Toutes les comparaisons sont des égalités rationnelles exactes. Aucun seuil flottant
n'intervient dans une décision.
