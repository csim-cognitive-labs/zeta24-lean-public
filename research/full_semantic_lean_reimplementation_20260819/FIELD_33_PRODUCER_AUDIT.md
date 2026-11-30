# FIELD_33_PRODUCER_AUDIT — recherche d'un producteur nonterminal sur l'architecture corrigée

Date : 2026-08-19
Module : `RhGapCriterion/Round27FField33ProducerAudit.lean` (compilé, `sorry = 0`).
Cible : `field33(P) : P.operator 0 1 = P.operator 1 0`.

Toutes les affirmations de ce document sont des théorèmes compilés. Aucune loi n'est supposée.

---

## 0. Deux résultats de cadrage, prouvés d'abord

### 0.1 TEST OFFLINE-MODEL — les surfaces opératorielles admettent un modèle hors ligne

`OffLineCellModel` porte un point complexe LIBRE et un bloc arbitraire. Il existe pour tout
couple `(z, B)` (`offLineCellModel_exists`). Sur ce modèle sont PROUVÉES :

```text
commonHeightPhase      (surface 23)
radialDefect           (surfaces 26, 27)
reflectionReciprocity  (surface 28)
involution             (surface 29)
adjoint                (surface 30)
ttStar_and_tStarT      (surfaces 31, 32)
```

et simultanément :

```lean
field33_fails_offLine (h : M.point.re ≠ 1/2) : ¬ (M.operator 0 1 = M.operator 1 0)
```

**Conclusion :** les surfaces 21–23 et 26–32 sont compatibles avec TOUTE valeur du défaut.
Aucune d'elles, ni aucune de leurs combinaisons, ne peut produire `field33`.

### 0.2 THÉORÈME DE SÉPARATION

```lean
separation_32_cannot_produce_33 :
  (∀ ρ B zs zl, FiberedPartnershipTDDMinusFidelity (canonicalLocalizedPartnership ρ B zs zl)
      → field33 …) ↔ RiemannHypothesis
```

Les 32 surfaces étant prouvées inconditionnellement, en dériver la 33e est EXACTEMENT prouver
RH. Aucun réarrangement des 32 propriétés n'est un producteur.

### 0.3 MÉTA-NO-GO — le critère exact qu'un producteur doit franchir

```lean
unconditional_law_produces_field33_iff_rh (Q : Prop) (hQ : Q) :
  (Q → ∀ ρ B zs zl, field33 …) ↔ RiemannHypothesis
```

**Toute loi prouvable sans hypothèse produit `field33` si et seulement si RH est vraie.**
Ce théorème rend inutile toute recherche d'une « loi intrinsèque » supplémentaire du
partenariat : dès qu'elle est prouvée, elle retombe ici. C'est le résultat structurel le plus
important de ce tour.

---

## 1. Les six classes de lois du cahier des charges

### Q1 — unicité de la localisation du partenariat

```text
Q_EXACT_TYPE = ∀ P Q, Q.zero = P.zero → Q.block = P.block → Q.operator = P.operator
Q_SEMANTIC_ROLE = §44 le partenariat localisé est déterminé par son membre
DIRECT_DEPENDENCIES = members_eq, mirror_eq, directCarrier_eq, reflectedCarrier_eq
USES_TRUE_ZERO_ESSENTIALLY = false (vrai pour tout P)
USES_EXACT_LOCAL_ZERO_CONTEXT = true
USES_GLOBAL_PARTNERSHIP = false
USES_SELECTED_PRIME_BLOCK = true
USES_BOTH_ORIENTATIONS = false
USES_MIRROR_PAIR_DEFECT = true
RADIAL_SENSITIVE = false
HEIGHT_COMPATIBLE = true
BLOCK_COMPATIBLE = true
ORIENTATION_SENSITIVE = false
TRUE_FOR_GENERIC_COMPLEX_POINT = true
USES_FREE_NORMALIZATION = false
USES_FREE_CORR = false
USES_CONJECTURE = false
USES_RH = false
USES_ORIENTED_FIDELITY = false
RH_IMPLIES_Q = true (Q est un théorème)
Q_IMPLIES_RH = false
Q_IMPLIES_FIELD33 = ↔ RiemannHypothesis  (Q1_is_generic_control)
FIELD33_IMPLIES_Q = true (Q est un théorème)
CLASSIFICATION = GENERIC_CONTROL
```

PROUVÉ : `Q1_localization_unique`, `Q1_operator_unique`.
NO-GO compilé : `Q1_is_generic_control`.

### Q2 — fidélité / injectivité du transport de la tour

```text
Q_EXACT_TYPE = ∀ B z w, BlockCrossOperator B z = BlockCrossOperator B w → z.re = w.re
Q_SEMANTIC_ROLE = §54 la tour conserve ce qu'elle prétend transporter
USES_TRUE_ZERO_ESSENTIALLY = false
RADIAL_SENSITIVE = true (elle LIT le défaut)
ORIENTATION_SENSITIVE = false
TRUE_FOR_GENERIC_COMPLEX_POINT = true (Q2_holds_offLine)
USES_FREE_NORMALIZATION / CORR / CONJECTURE / RH / ORIENTED_FIDELITY = false
Q_IMPLIES_FIELD33 = ↔ RiemannHypothesis (méta-no-go)
CLASSIFICATION = GENERIC_CONTROL
```

PROUVÉ : `Q2_transport_injective`, `Q2_holds_offLine`.
Portée exacte : l'injectivité garantit que RIEN n'est perdu ; elle n'interdit AUCUNE valeur.

### Q3 — naturalité sous l'involution miroir

```text
Q_EXACT_TYPE = ∀ B z, BlockCrossOperator B z 0 1 * BlockCrossOperator B z 1 0 = 1
Q_SEMANTIC_ROLE = §29 la réflexion livre le PRODUIT
ORIENTATION_SENSITIVE = false (symétrique)
TRUE_FOR_GENERIC_COMPLEX_POINT = true
CLASSIFICATION = GENERIC_CONTROL
```

PROUVÉ : `Q3_mirror_naturality`.
MESURE EXACTE de l'écart, compilée :
`Q3_product_holds_but_field33_fails` — hors ligne, le produit vaut `1` alors que `field33` est
FAUX. La réflexion donne le produit, jamais le rapport. C'est le no-go 10DS reconfirmé sur
l'architecture corrigée et pour un bloc arbitraire.

### Q4 — loi d'assemblage entrée–pivot–sortie du même bloc

```text
Q_EXACT_TYPE = ∏_{Ico pStart pEnd} (1 − 2 cross n) = sigma pStart * sigma pEnd
Q_SEMANTIC_ROLE = §18 assemblage, §50 retour grammatical
USES_TRUE_ZERO_ESSENTIALLY = false
RADIAL_SENSITIVE = false
CLASSIFICATION = GENERIC_CONTROL — et pire : AVEUGLE AU MEMBRE
```

NO-GO compilé, décisif :
`Q4_grammatical_assembly_is_member_blind` — deux partenariats du MÊME bloc portant deux
membres DIFFÉRENTS ont exactement la même holonomie grammaticale.
`Q4_grammatical_assembly_value` — cette holonomie est `sigma pStart * sigma pEnd`, une donnée
purement première : ni hauteur, ni position radiale, ni orientation.

**La loi d'assemblage ne transporte aucune information sur le membre. Elle ne peut donc
contraindre aucune différence propre.** Cela clôt également la route « pivot » (§49) : le
pivot est interne au bloc, donc soumis au même verdict.

### Q5 — compatibilité des deux orientations du même partenariat

```text
Q_EXACT_TYPE = ∀ ρ B zs zl, P.transport 0 1 = P.transport 1 0
Q_IMPLIES_FIELD33 = true
FIELD33_IMPLIES_Q = true
Q_IMPLIES_RH = true
CLASSIFICATION = TERMINAL_REFORMULATION
```

PROUVÉ : `Q5_two_orientation_compatibility_iff_rh`. Demander directement la compatibilité des
deux orientations, même au niveau du TRANSPORT (avant retrait de la phase), EST déjà demander
RH. Ce n'est pas une loi antérieure. Ce résultat étend 10EM à un bloc arbitraire.

### Q6 — persistance / injectivité du `MirrorPairDefect`

```text
Q_EXACT_TYPE = ∀ P Q, Q.block = P.block → Q.operator 0 1 = P.operator 0 1
                    → Q.defect.radial = P.defect.radial
Q_SEMANTIC_ROLE = §36 persistance
USES_MIRROR_PAIR_DEFECT = true
RADIAL_SENSITIVE = true
TRUE_FOR_GENERIC_COMPLEX_POINT = true
CLASSIFICATION = GENERIC_CONTROL
```

PROUVÉ : `Q6_defect_persistence`.
NO-GO compilé : `Q6_persistence_compatible_with_nonzero_defect` — pour TOUT `d : ℝ` et tout
bloc, il existe un modèle où le défaut persiste parfaitement en valant `d`. La persistance
certifie la conservation, jamais l'annulation.

### Classes 7, 9, 10 du cahier des charges

* **7 — rigidité du méta-pattern** : §19 est déclaré non chargé (raffinement R1). Aucune loi
  terminale ne l'utilise ; l'introduire serait de l'ornement. Non testé, classé
  `NOT_LOADED`.
* **9 — impossibilité de deux réalisations locales distinctes** : c'est exactement Q1, prouvée
  et classée `GENERIC_CONTROL`.
* **10 — anciens candidats H1–H5** : l'architecture corrigée ne les rend pas nécessaires
  autrement qu'auparavant. Le méta-no-go leur est également applicable dès qu'ils sont
  prouvés. `CORR` reste `HISTORICAL_ROUTE`, `USES_FREE_CORR` interdit.

---

## 2. Synthèse machine

```lean
audit_synthesis (P) :
  (Q1 ∧ Q2 ∧ Q3 ∧ Q4 ∧ Q6) ∧ ((P.operator 0 1 = P.operator 1 0) ↔ (P.zero:ℂ).re = 1/2)
```

Les cinq lois intrinsèques sont simultanément vraies pour tout `P`, et la 33e propriété reste
néanmoins exactement la criticité. **La conjonction des lois intrinsèques du partenariat n'est
pas un producteur.**

---

## 3. Le premier énoncé nonterminal réellement absent

### 3.1 Localisation précise

Parmi les 33 champs du TDD, seuls **3** utilisent réellement la zerohood :

| champ | contenu | nature |
|---|---|---|
| 3 `reflectedZeroSurface` | le miroir est un vrai zéro | appartenance |
| 15 `fiberPairSurface` | les deux positions radiales portent des vrais zéros | appartenance |
| 25 `meromorphicSurface` | ordre méromorphe du canal premier continué | **analytique** |

Les 29 autres sont soit des faits de grammaire première (indépendants du membre), soit des
identités opératorielles vraies en tout point du plan — le modèle hors ligne les satisfait
toutes.

La surface 25 est donc **le seul contenu analytique portant la zerohood** de toute
l'architecture. Or elle est une **DISJONCTION** :

```text
Re ρ = 1/2  ∨  ord(β) = −1  ∨  ord(1−β) = −1
```

Elle est symétrique dans le couple ; elle ne peut pas séparer les deux orientations.

### 3.2 L'énoncé absent, type exact

```lean
def SimultaneousTwoPositionPoleLaw : Prop :=
  ∀ ρ : {z : ℂ // IsNontrivialZetaZero z},
    meromorphicOrderAt primeGrammarChannelContinuation
        (primeHeightFiberPoint (ρ:ℂ).im (ρ:ℂ).re) = ((-1 : ℤ) : WithTop ℤ)
      ∧ meromorphicOrderAt primeGrammarChannelContinuation
        (primeHeightFiberPoint (ρ:ℂ).im (1 - (ρ:ℂ).re)) = ((-1 : ℤ) : WithTop ℤ)
```

C'est le renforcement CONJONCTIF de la surface 25 : les deux positions radiales de la même
fibre portent SIMULTANÉMENT le pôle simple.

### 3.3 Matrice de force — honnête et incomplète

```text
Q_EXACT_TYPE = SimultaneousTwoPositionPoleLaw
Q_SEMANTIC_ROLE = §39 provenance première, renforcée en orientation
USES_TRUE_ZERO_ESSENTIALLY = true
TRUE_FOR_GENERIC_COMPLEX_POINT = false
USES_FREE_NORMALIZATION = false
USES_FREE_CORR = false
USES_CONJECTURE = false
USES_ORIENTED_FIDELITY = false
RH_IMPLIES_Q = NOT ESTABLISHED
    (le dépôt ne dispose du pôle que sous `1/2 < Re ρ` STRICT :
     `meromorphicOrderAt_primeGrammarChannel_at_fiberPoint`)
Q_IMPLIES_FIELD33 = UNKNOWN
Q_IMPLIES_RH = UNKNOWN
CLASSIFICATION = UNRESOLVED
```

Théorèmes compilés à son sujet :

* `simultaneousTwoPositionPoleLaw_implies_surface25` — la loi simultanée redonne bien la
  surface 25, donc elle la renforce strictement au niveau des types ;
* `simultaneous_pole_available_only_off_the_line` — ce que le dépôt possède réellement est
  la moitié valable STRICTEMENT hors de la ligne critique.

**Elle n'est pas déclarée nonterminale.** Ni sa preuve ni sa réfutation ne sont disponibles.
C'est le premier énoncé du programme dont on ne sait PAS s'il est terminal — contrairement à
toutes les reformulations testées depuis 10DI, qui compilaient toutes `↔ RiemannHypothesis`.

---

## 4. Verdict du tour

```text
NONTERMINAL_ADMISSIBILITY_PRODUCER = NONE
FIELD_33_DERIVED = false
OPEN_LOCK_COUNT = 1
FIRST_ACTUAL_MISSING_ARROW = SimultaneousTwoPositionPoleLaw
FIRST_MISSING_ARROW_CLASS = UNRESOLVED (ni prouvée, ni réfutée, ni classée terminale)
CONJECTURE_IN_PROOF_DEPENDENCIES = false
```

Résultat structurel principal, et le plus contraignant jamais compilé par le programme :

> `unconditional_law_produces_field33_iff_rh` — toute loi prouvable sans hypothèse produit la
> 33e propriété si et seulement si RH est vraie.

La conséquence méthodologique est nette : **la recherche d'une « loi intrinsèque du
partenariat » est close.** Toute avancée future doit passer par un contenu qui n'est ni une
identité de grammaire, ni une identité opératorielle du transport — c'est-à-dire par la seule
surface analytique portant la zerohood, la surface 25, et par son renforcement orienté.
