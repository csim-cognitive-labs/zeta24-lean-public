# Tour 10DD — TEST DRIVEN : le squelette complet, suspendu à UN objet supposé

Module : `RhGapCriterion/Round26DYRegularityBudgetSkeleton.lean`
5 théorèmes, 0 sorry, 0 admit, aucun axiome nouveau, `FULL_BUILD` exit 0.

```text
RIEMANN_HYPOTHESIS_PROVED = false
```

Ce module ne prouve pas RH. Il prouve une IMPLICATION dont la prémisse n'est pas établie.
Le test est écrit d'abord ; l'implémentation vient ensuite.

---

## 1. Le chaînon manquant, énoncé sans aucun symbole

Notre programme a établi deux choses solides et sans rapport apparent.

Du côté des nombres premiers, il existe une grammaire finie de transitions entre deux
états, et le transport le long d'un bloc de premiers consécutifs ne fait ni grandir ni
rétrécir : il conserve exactement la taille. C'est inconditionnel et cela ne mentionne
aucun zéro.

Du côté des zéros, chaque zéro candidat engendre une tour harmonique dont le transport le
long du même bloc porte trois coordonnées : un signe grammatical, une phase de hauteur, et
une dilatation. Les deux premières coïncident exactement avec le côté premier. La troisième
n'a aucun répondant là-bas.

Nous avons également établi que si cette dilatation était contrainte de rester neutre, tout
se referme — et cette fermeture est entièrement compilée, sous trois formulations dont nous
avons prouvé qu'elles n'en font qu'une.

**Le chaînon manquant est donc celui-ci : rien n'oblige encore la tour harmonique d'un zéro
authentique à hériter de la non-amplification de la grammaire première.**

Si l'on demande pourquoi cet héritage devrait avoir lieu, la réponse que notre programme
désigne est qu'un zéro authentique n'est pas un point quelconque de la bande : c'est un
point d'irrégularité du canal premier. Or une irrégularité a un poids, et ce poids est un
nombre entier. Le chaînon s'énonce alors ainsi :

> **Le canal premier, à droite d'une abscisse donnée, ne dispose que d'un budget
> d'irrégularité fini, et ce budget est déjà entièrement consommé par le point singulier
> connu. Aucune irrégularité supplémentaire ne peut donc y être financée.**

L'objet manquant est **le budget de régularité du canal premier**. Nous possédons déjà la
dépense et déjà la conséquence. Ce qui manque est la comptabilité.

---

## 2. Pourquoi cet objet et pas un autre

Il est le point de rencontre exact des deux acquis du programme.

```text
LA DÉPENSE       le poids d'un zéro est un ENTIER ≥ 1                        COMPILÉ
                 tendsto_mul_neg_logDeriv_riemannZeta_zero · zetaZeroMultiplicity_pos

LA CONSÉQUENCE   budget respecté ⇒ dilatation neutre ⇒ isométrie partielle    COMPILÉ
                 residueBelowOne_forces_ne_zero · single_lock_three_formulations

LA COMPTABILITÉ  ← SUPPOSÉE ICI
```

Formellement, le budget est `LogDerivResidueBelowOne` — la cible la plus faible actuellement
connue, strictement plus faible qu'une borne locale (contre-modèle compilé au Tour 10DC,
`residueThreshold_strictly_weaker`).

---

## 3. Le squelette compilé

```lean
structure PrimeChannelRegularityBudget : Prop where
  budget : ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ ≠ 1 → LogDerivResidueBelowOne ρ

riemannHypothesis_of_symmetric_budget :
    SymmetricPrimeChannelRegularityBudget → RiemannHypothesis

riemannHypothesis_of_budget :
    PrimeChannelRegularityBudget → NontrivialZeroInStrip → RiemannHypothesis
```

`RiemannHypothesis` est l'énoncé terminal de Mathlib :

```text
∀ s, riemannZeta s = 0 → (¬∃ n, s = -2*(n+1)) → s ≠ 1 → s.re = 1/2
```

La chaîne va donc bien jusqu'au bout.

### Deux formes, et ce que chacune coûte

| forme | budget demandé | apport supplémentaire | verdict |
|---|---|---|---|
| **symétrique** | hors ligne, des deux côtés | **aucun** | ferme seule |
| **faible** | **à droite** de la ligne seulement | fait classique de bande | ferme, cible plus honnête |

La forme faible est la bonne cible scientifique : elle est **unilatérale**, et l'équation
fonctionnelle fournit l'autre moitié — c'est l'amplification A1 du Tour 10DA-R,
`riemannZeta_zetaReflect_eq_zero`.

Le fait de bande (`0 < Re ρ` pour un zéro non trivial) est **classique** — il se démontre
depuis `riemannZeta_one_sub`, le non-annulement sur `Re s ≥ 1` et le lieu des zéros du
cosinus. **Ce n'est pas le verrou.** Il est isolé explicitement (`NontrivialZeroInStrip`)
pour ne pas être dissimulé dans l'objet supposé.

---

## 4. Ce que le budget livre

```lean
budget_delivers_the_single_lock     : énergie première bornée ∧ couronne de tour uniforme
budget_delivers_partial_isometry    : A A* A = A  — la tour hérite de la rigidité première
```

C'est exactement la soudure true-zero recherchée, dans les trois formulations dont le
Tour 10DC a prouvé qu'elles n'en font qu'une.

---

## 5. La provenance candidate, déjà branchée

```lean
budget_of_chebyshev :
    ChebyshevExponentGivesLogDerivBound (1/2) → ChebyshevErrorExponent (1/2)
      → PrimeChannelRegularityBudget
```

Le squelette est donc raccordé aux quatre routes du Tour 10DC. Il reste à prouver le pont,
ou l'une des routes `P1` (Mellin/Abel), `P2` (Perron rectangle fini), `P4` (positivité du
canal combiné).

---

## 6. Ce que ce tour établit, et ce qu'il n'établit pas

**Établi.** Le squelette est complet, sans trou : une seule prémisse non prouvée mène à
l'énoncé terminal de Mathlib. Toute preuve future du budget referme immédiatement, sans
travail d'assemblage supplémentaire.

**Non établi.** Le budget lui-même. Il n'est prouvé nulle part et supposé nulle part
ailleurs dans le dépôt.

```text
SKELETON_COMPLETE_TO_MATHLIB_RH   = true
BUDGET_OBJECT                     = SUPPOSÉ, prouvé nulle part
STRIP_FACT                        = classique, isolé, non porté
DY_COMPILES                       = true
FULL_BUILD                        = true   exit 0, 0 error, 0 sorryAx
INDEPENDENT_D_CONSTRAINT_FOUND    = false
RIEMANN_HYPOTHESIS_PROVED         = false
```

---

## 7. La suite, dans l'ordre

```text
1. prouver NontrivialZeroInStrip     classique, sans risque conceptuel, coût en travail
2. attaquer P2 (Perron rectangle)    seule route évitant le prolongement analytique global
3. P1 en filet de sécurité
4. P4 pour des régions θ < 1 d'abord, où elle donne de l'inconditionnel
```
