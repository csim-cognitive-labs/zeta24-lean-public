# RAPPORT — Tour 10N — l'élément ÉCART de la constellation

AUTORITÉ SÉMANTIQUE LUE = true
PREFLIGHT P1–P12 = PASS

Ce rapport porte uniquement sur la proposition locale préenregistrée. Il ne modifie
aucun statut sémantique.

## 1. Proposition locale examinée

> La différence propre imposée par la présence d'un membre hors de la ligne critique
> est portée par l'élément ÉCART de la constellation, et elle y prend la valeur
> EXACTE `0`.

## 2. Protocole exécuté

Cent hauteurs certifiées, à vingt-six chiffres significatifs, prises dans leur ordre
réel. Arithmétique rationnelle exacte de bout en bout : aucun flottant n'intervient
dans une décision, aucun seuil n'est employé, aucun score n'est calculé.

Trois constellations sont construites sur le même domaine :

- la constellation réelle, tous ses membres sur la ligne critique ;
- le contrôle hors ligne, où le membre de hauteur `γ` est remplacé par la paire
  `(β + iγ, (1 − β) + iγ)` que la symétrie impose, pour `β ∈ {1/4, 2/5, 49/100}` et
  pour cinq positions ordonnées `{0, 1, 7, 42, 99}` ;
- le contrôle de spécificité sur ligne, où une hauteur est déplacée d'une quantité
  rationnelle qui conserve l'ordre et la distinction, tous les membres restant sur la
  ligne critique.

## 3. Résultats exacts

### 3.1 Constellation réelle, sans perturbation

```text
membres                                  = 100
écarts                                   = 99
écart valant exactement 0                = aucun
plus petit écart (valeur exacte)         = 7157867153793233683245489 / 10000000000000000000000000
plus petit écart strictement positif     = oui
```

### 3.2 Contrôle hors ligne

Quinze configurations sur quinze portent un écart valant **exactement `0`**, et cet
écart apparaît **exactement à la position de la collision** :

```text
position 0  , β ∈ {1/4, 2/5, 49/100}  → premier écart nul en position 0
position 1  , β ∈ {1/4, 2/5, 49/100}  → premier écart nul en position 1
position 7  , β ∈ {1/4, 2/5, 49/100}  → premier écart nul en position 7
position 42 , β ∈ {1/4, 2/5, 49/100}  → premier écart nul en position 42
position 99 , β ∈ {1/4, 2/5, 49/100}  → premier écart nul en position 99
```

La position de l'écart nul ne dépend pas de `β`. La valeur `0` ne dépend pas non plus
de `β` : elle est imposée par l'égalité des deux hauteurs, non par la position exacte
du membre dans la bande.

### 3.3 Contrôle de spécificité sur ligne

Cinq configurations sur cinq : **aucun écart nul**. L'altération déplace des VALEURS
d'écart, et la première différence apparaît bien, mais aucune valeur `0` n'est jamais
produite.

Ce contrôle est le point décisif du protocole : il établit que la valeur `0` n'est pas
la signature d'une altération quelconque, mais la signature exacte d'une position hors
de la ligne critique.

## 4. Décision

```text
DECISION = A_HYPOTHESIS_SUPPORTED
```

Un écart valant exactement `0` apparaît sous le contrôle hors ligne, jamais dans la
constellation réelle, jamais sous le contrôle sur ligne.

## 5. Portée exacte

Ce qui est établi par l'expérience :

- l'élément ÉCART de la constellation prend une valeur que les constellations
  entièrement sur la ligne critique ne prennent jamais ;
- cette valeur est exacte et vaut `0` ;
- elle est spécifique à la position hors ligne et non à une altération quelconque.

Ce qui n'est PAS établi par l'expérience :

- rien sur les vrais zéros au-delà du domaine observé ;
- aucune incompatibilité avec l'histoire réelle des premiers ;
- aucune position de l'histoire des premiers à laquelle rattacher cet écart nul ;
- aucun statut sémantique.

Les altérations fabriquées sont des contrôles. Elles ne sont jamais une prémisse de
preuve et ne disent rien sur les vrais zéros.

## 6. Suite formelle

L'expérience a orienté la formalisation, elle ne la remplace pas. Les énoncés compilés
correspondants sont dans
`formalization/rh_gap_criterion/RhGapCriterion/Round26B4ConstellationGapElementLocalisation.lean` :

- `off_critical_line_gives_constellation_heights_not_nodup` ;
- `off_critical_line_gives_zero_constellation_gap` ;
- `critical_line_constellation_has_no_zero_gap`.

Ces théorèmes sont inconditionnels au sens où ils ne consomment aucun intrus fabriqué :
ils ne dépendent que de l'appartenance à la bande ouverte et de la position hors de la
ligne critique d'un membre.

## 7. Reproduction

```bash
cd /opt/NeuroSymbolicModel
PYTHONPATH=. ./venv/bin/python \
  research/tour10n_constellation_gap_element_20260805/run_experiment.py
```

Durée mesurée : moins d'une seconde. Un seul processus.
