# Tour 10DK / Round 26-EE — substitution : finitude grammaticale à la place de `LoopPowerBoundedAt`

Module unique :
`formalization/rh_gap_criterion/RhGapCriterion/Round26EEGrammarFinitenessSubstitution.lean`
(`RhGapCriterion.lean:294`, `lake build RhGapCriterion` OK).

Tour de SUBSTITUTION, pas de recherche. Aucun nouvel objet, aucune nouvelle borne
analytique, aucun budget, aucun nouveau carrier, aucune nouvelle grammaire, aucun audit.

Preuves brutes :

* `CERTIFICATION_LEAN_10DK.txt` — `MODULE_EXIT=0`, `GLOBAL_EXIT=0`, aucun error/warning
  imputé au module, 8 `#check`, 7 `#print axioms` tous `[propext, Classical.choice,
  Quot.sound]`, 0 `sorry` / 0 `admit` / 0 `axiom`, 0 occurrence de
  `Budget` / `PrimeChannelEnergyBounded` / `reflectedPairRest`.
* `SOUDURE_TYPES_10DK.txt` — sonde rejouable donnant les types Lean exacts des deux côtés.

---

## Verdict

```text
FINITE_COMPLETE_GRAMMAR_FOUND                   = true
TRUE_ZERO_CARRIER_IDENTIFIED_WITH_TWISTED_TOWER = true
FINITE_GRAMMAR_APPLIES_TO_TRUE_ZERO_CARRIER     = true
FINITE_GRAMMAR_IMPLIES_OLD_LOOP_PROPERTY        = false
ARTIFICIAL_LOOP_OBJECT_REMOVED                  = false
EXISTING_TERMINAL_CLOSURE_REUSED                = false
RIEMANN_HYPOTHESIS_PROVED                       = false
```

---

## Ce qui compile (§1–§3 du module)

| indicateur | théorème compilé |
|---|---|
| `FINITE_COMPLETE_GRAMMAR_FOUND` | `EE:69 completeGrammarBlock_state_finite` — l'état du bloc grammatical canonique `completeGrammarBlockOf piCount p gnat n k` est dans `{1,5}`, par `Basic.meta_pattern_grammar_finite` transporté via `Round26AN.prime_blockState_eq`. Aucun objet grammatical nouveau. |
| — le retour forcé par la finitude | `EE:80 exists_grammatical_return` — deux états seulement, donc parmi trois indices consécutifs deux portent le même signe de potentiel : `∃ A B, 2 ≤ A ∧ A < B ∧ sigma A = sigma B`. |
| — holonomie du bloc de retour | `EE:98 prod_one_sub_two_cross_of_return` — sur un bloc de retour le produit télescopé vaut EXACTEMENT `1`, pas seulement de module `1` (`Round26DF.prod_one_sub_two_cross` + `sigma_mul_self`). |
| `TRUE_ZERO_CARRIER_IDENTIFIED_WITH_TWISTED_TOWER` | `Round26ED:394 trueZeroCarrier_eq` (tour 10DJ), consommé tel quel. |
| `FINITE_GRAMMAR_APPLIES_TO_TRUE_ZERO_CARRIER` | `EE:111 trueZeroCarrier_return_eq_towerCharacter` — sur le bloc de retour, `trueZeroCarrier ρ B / trueZeroCarrier ρ A = towerCharacter (p B / p A) ρ`. La grammaire a entièrement disparu. Module : `EE:121 norm_trueZeroCarrier_return`. |

---

## Ce qui échoue, et la preuve que ce n'est pas un défaut de recherche

`FINITE_GRAMMAR_IMPLIES_OLD_LOOP_PROPERTY = false` est ici **démontré**, pas constaté :

* `EE:139 grammatical_return_does_not_decide_loop {A B : ℕ} (hAB : A < B)` exhibe, sur le
  MÊME bloc, un `z` satisfaisant `LoopPowerBoundedAt A B z` et un `z` ne le satisfaisant
  pas. La donnée « la grammaire est finie et revient dans le même état » ne décide donc pas
  la propriété demandée.
* `EE:166 grammatical_return_is_not_transport_return` donne le point de rupture :
  hors ligne, `‖trueZeroCarrier ρ B‖ ≠ ‖trueZeroCarrier ρ A‖` MALGRÉ `sigma A = sigma B`.
* `EE:153 return_holonomy_is_radially_invisible` : sur le bloc de retour l'holonomie vaut
  exactement `1` ET le module du transport vaut `(p B / p A)^(-(β-1/2))` — le facteur
  grammatical ne peut apparaître dans aucune majoration du module.

### La soudure exacte, avec les deux types

**Côté DISPONIBLE — ce que fournit `CompleteGrammarBlock` fini :**

```lean
@completeGrammarBlock_state_finite : ∀ {n : ℕ},
  2 ≤ n → ∀ (k i : ℕ), i < k →
    blockState (completeGrammarBlockOf piCount p gnat n k) i = 1 ∨
    blockState (completeGrammarBlockOf piCount p gnat n k) i = 5

@exists_grammatical_return : ∀ {M : ℕ}, 2 ≤ M → ∃ A B, 2 ≤ A ∧ A < B ∧ sigma A = sigma B

@prod_one_sub_two_cross_of_return : ∀ {A B : ℕ},
  2 ≤ A → A ≤ B → sigma A = sigma B → ∏ n ∈ Finset.Ico A B, (1 - 2 * cross n) = 1
```

**Côté DEMANDÉ — ce que consomme la fermeture terminale déjà compilée :**

```lean
LoopPowerBoundedAt : ℕ → ℕ → ℂ → Prop
LoopPowerBoundedAt M N ρ :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    ‖twistedTowerCharacter N ρ / twistedTowerCharacter M ρ‖ ^ k ≤ C

@loopPowerBoundedAt_iff_half_le_re : ∀ {M N : ℕ},
  M < N → ∀ {ρ : ℂ}, LoopPowerBoundedAt M N ρ ↔ 1 / 2 ≤ ρ.re

@trueZeroLoopPowerBounded_forces_rh : ∀ {M N : ℕ},
  M < N → TrueZeroLoopPowerBounded M N → RiemannHypothesis
```

Le côté disponible ne mentionne que `ℕ`, `blockState`, `sigma : ℕ → ℝ` et `cross : ℕ → ℝ` :
aucun terme de type `ℂ` n'y figure. Le côté demandé quantifie sur `ρ : ℂ` et se réduit à
`1/2 ≤ ρ.re`. Il n'existe aucune flèche entre les deux types.

---

## Le point scientifique, corrigé sur un mot

L'énoncé du programme — « une orbite finie ne supporte pas un multiplicateur radial
`r ≠ 1` » — est exact. Mais l'orbite qui est FINIE est celle des ÉTATS grammaticaux
(`p n % 6 ∈ {1,5}`, donc `sigma n ∈ {±1}`), et non celle du transport.

Le retour grammatical n'est PAS un retour du transport :
`‖twistedTowerCharacter n ρ‖ = (p n)^(-(β - 1/2))` est strictement monotone en `n` dès que
`β ≠ 1/2` (`EE:166`), tandis que le facteur grammatical vaut exactement `1` sur le bloc de
retour (`EE:98`). L'itération du retour grammatical ne referme donc jamais l'orbite du
transport.

Conséquence : `LoopPowerBoundedAt` n'était pas la représentation temporaire d'une
conséquence de la finitude grammaticale. La finitude grammaticale, prise seule, ne
l'implique pas. `ARTIFICIAL_LOOP_OBJECT_REMOVED` reste `false`.
