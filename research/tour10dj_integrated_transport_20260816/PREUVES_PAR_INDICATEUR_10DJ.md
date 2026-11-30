# Tour 10DJ — preuve exacte de chaque indicateur du verdict

Chemin du module :
`formalization/rh_gap_criterion/RhGapCriterion/Round26EDTrueZeroFullRigidityIntegration.lean`
(abrégé `ED` ci-dessous). Toutes les lignes sont vérifiées sur la version commitée.

Certification brute :

* `CERTIFICATION_LEAN_10DJ.txt` — `MODULE_EXIT=0`, `GLOBAL_EXIT=0`, aucun error/warning
  imputé à ED, `#check` de 33 énoncés, `#print axioms` = `[propext, Classical.choice,
  Quot.sound]` sur les 13 énoncés terminaux, 0 `sorry` / 0 `admit` / 0 `axiom`,
  `RhGapCriterion.lean:293` = inclusion dans le graphe d'import racine, olean produit.
* `AUDIT_DEPOT_10DJ.txt` — preuves brutes (commandes + sorties) des cinq REJETS R1..R5.

---

## AFFIRMATIONS — chacune adossée à un théorème compilé

| indicateur | = | théorème compilé |
|---|---|---|
| `CENTERED_TRUE_ZERO_ROW_CONSTRUCTED` | true | `ED:69 centeredTrueZeroRow_eq` — `Zρ(x) = Cρ · x^(ρ-1/2)`, dérivé de `Round26AV.nontrivialZeroResidueTerm_eq_coeff_mul_cpow`. Non-dégénérescence : `ED:84 centeredTrueZeroRow_ne_zero` via `reflectedRowCoeff_ne_zero`. |
| `TRUE_ZERO_RETURN_CONSTRUCTED` | true | `ED:93 trueZeroReturnTransport` — défini comme `Zρ(p M) / Zρ(p N)`, pas comme un caractère. |
| `TRUE_ZERO_RETURN_EQUALS_TOWER_CHARACTER` | true | `ED:106 trueZeroReturnTransport_eq` — `= towerCharacter (p N / p M) ρ`. La preuve consomme `reflectedRowCoeff_ne_zero` : l'annulation de `Cρ` est une simplification, pas une définition triviale. |
| `GRAMMAR_HOLONOMY_ATTACHED` | true | `ED:174 trueZeroQReturn_grammar_factor` — `∏ = σM·σN` et `|∏| = 1`, par `Round26DF.prod_one_sub_two_cross` / `abs_prod_one_sub_two_cross`. |
| `TRUE_ZERO_Q_BLOCK_EQUALS_TWISTED_Q_RATIO` | true | `ED:146 trueZeroQReturn_eq` — `= Q_N(ρ)/Q_M(ρ)`, composition de `trueZeroReturnTransport_eq`, `Round26DF.prod_one_sub_two_cross` et `Round26DN.twistedTower_ratio`. Pas de propriété supposée sur `Q`. |
| `PRIME_POWER_LEVELS_REALIZED` | true | `ED:225 trueZeroLevelReturn` — `Zρ(1)/Zρ(p_n^m) = q(p n,ρ)^m`, via `Round26DH.towerCharacter_pow`. Module : `ED:237 norm_trueZeroLevelReturn`. |
| `EXPLICIT_FORMULA_PRIME_POWER_LINK` | true | `ED:278 trueZeroPrimePowerIntervalWeld` (4 faits simultanés : retour `q^m`, `Λ(p^m)=log p`, `primePowerWeight(p^m)=1/m`, `log·poids = Λ`) et `ED:292 explicitFormulaBridge_at_p` (ponts d'Abel `ψ↔Π` et `PiMangoldt_eq_PiWeighted` à la même position `p n`). |
| `REFLECTED_TRUE_ZERO_RETURN_CONSTRUCTED` | true | `ED:306 trueZeroQReturn_reflect` — `QReturn(ρ⋆) = (conj QReturn(ρ))⁻¹`, via `Round26DN.twistedTowerCharacter_reflect`. |
| `REFLECTION_RECIPROCAL_RADIUS_PROVED` | true | `ED:318 norm_trueZeroQReturn_mul_reflect` — produit des deux modules `= 1`, sur tout bloc. |
| `REFLECTED_PAIR_ENERGY_INSTANTIATED` | true | `ED:333 trueZeroBlockEnergy_eq_sq_div`, `ED:345 _nonneg`, `ED:352 _eq_zero_iff`, `ED:372 _pos_of_off_line` — observable calculée sur le transport construit, jamais supposée. |
| `CHEBYSHEV_LINK_ON_SAME_TRANSPORT` | true (hors ligne) | `ED:512 case_off_line`, dernier conjoint = `Round26DF.primeGapMidpointError_eq_left_right_rest` instancié sur le MÊME `ρ`. Restriction honnête : ce théorème n'est défini que sous `re ρ ≠ 1/2`. |
| `INTRINSIC_ZERO_TRANSPORT_CORE_INSTANTIATED` | true | `ED:409 trueZeroTransportCore` — construit depuis `ED:388 trueZeroCarrier ρ n = σ n · Zρ(1)/Zρ(p n)`, dont l'égalité à `twistedTowerCharacter` est le THÉORÈME `ED:394 trueZeroCarrier_eq`. Le carrier n'est jamais posé comme `Tr.T := twistedTowerCharacter`. |
| `ALL_EXISTING_RIGIDITIES_CROSS_TESTED` | true | Matrice §5 du rapport, adossée à `AUDIT_DEPOT_10DJ.txt` (R1..R5) et aux instanciations `ED:477 case_critical` / `ED:512 case_off_line` sur les mêmes `(ρ,M,N,m,j)`. |

Acquis supplémentaire, non demandé par la grille mais central :

| fait | théorème |
|---|---|
| la soudure de module à la tour est PROUVÉE inconditionnellement | `ED:417 trueZeroCarrier_realizes_harmonic_tower_modulus` |
| le conjoint restant de la cible EA est exactement `re = 1/2` | `ED:432 trueZeroCarrier_realizesPrimeHolonomy_iff` |
| contenu exact de la cible sur le carrier construit | `ED:458 trueZeroTarget_content` |

---

## REJETS — chacun adossé à une preuve, jamais à une impression

### `INDEPENDENT_RADIUS_CONSTRAINT_FOUND = false`

Trois preuves indépendantes, aucune n'étant un simple « je n'ai pas trouvé » :

1. **Preuve positive de non-spécificité** — `ED:545 integrated_system_is_zerohood_free`
   rejoue le graphe ENTIER (bloc grammatical, loi de rayon, réflexion, étages `m`, énergie)
   sur un `z : ℂ` ARBITRAIRE. Un théorème compilé quantifie donc sur toute la classe : le
   graphe est une identité algébrique, il ne peut contraindre aucun `Re z`.
2. **Contre-modèles explicites** — `ED:565 off_line_countermodel` (`z = 1/2+δ+iγ`, rayon
   ≠ 1) et `ED:578 critical_countermodel` (`z = 1/2+iγ`, rayon = 1 sur tous les blocs).
   Ni l'un ni l'autre n'est déclaré zéro ; le lieu `‖Q_N/Q_M‖ = 1` est purement radial.
3. **Balayage du corpus** — `AUDIT_DEPOT_10DJ.txt` R1 (toute inégalité compilée sur
   l'énergie est une MINORATION), R3 (`PrimeChannelEnergyBounded` est une `def`), R5 (les
   six énoncés concluant `re = 1/2` consomment tous un effondrement radial déjà équivalent).

La localisation de la cause est elle aussi prouvée, pas supposée : `ED:588
only_zerohood_input` établit que `reflectedRowCoeff ρ ≠ 0` est le seul apport de zérohood
et que c'est exactement le facteur annulé par `trueZeroReturnTransport_eq`.

### `OFF_LINE_CONFIGURATION_CONTRADICTION = false`

`ED:512 case_off_line` compile la configuration hors ligne COMPLÈTE (rayon ≠ 1, énergie
> 0 à chaque étage, amplification géométrique en `m`, décomposition de Chebyshev à deux
côtés) et elle est CONSISTANTE — le théorème compile, donc ses conclusions ne sont pas
contradictoires. La seule relation à deux côtés du corpus laisse `REST` libre :
`AUDIT_DEPOT_10DJ.txt` R2 montre que `reflectedPairRestPrimitive` n'apparaît que dans des
identités de décomposition et n'a AUCUNE borne compilée ; la seule tentative historique,
`ReflectedPairRestNonRestoration`, est explicitement RÉFUTÉE dans
`Round26B4ReflectedPairLabelledTransport.lean:968`.

### `TRUE_ZERO_PRIME_POWER_INTERVAL_REALIZATION_PROVED = false`

`ED:458 trueZeroTarget_content` prouve que la conjonction des deux clauses, sur le carrier
réellement construit, équivaut à `re ρ = 1/2`. La première clause est acquise
(`ED:417`), la seconde est exactement la conclusion (`ED:432`). La cible n'est donc pas
prouvée, et la raison est mesurée, non supposée.

### `RIEMANN_HYPOTHESIS_PROVED = false`

Aucune chaîne sans prémisse ouverte n'atteint `RiemannHypothesis`. Le module ED ne
contient ni `axiom`, ni `sorry`, ni `admit`, ni budget, ni hypothèse de bornitude
(`AUDIT_DEPOT_10DJ.txt` R4). `TowerTransportBounded` n'y apparaît qu'une fois, en
CONCLUSION de `case_critical` sous `hρ : re ρ = 1/2`.

---

## La flèche absente, énoncée sans être convertie en Budget

```text
primeGapMidpointError j   --[Round26DF, hors ligne]-->  LEFT+RIGHT+REST(ρ)
                          --[AV/DH/DN]-->               ‖QReturnρ‖ = (pN/pM)^(-(β-1/2))
                          --[FLÈCHE ABSENTE]-->         majoration uniforme de
                                                        primitiveThetaPart
                                                          (reflectedPairRestPrimitive ρ) (p j)
                          -->                            β = 1/2
```

Cet énoncé n'est PAS introduit dans le Lean : il ne figure ni comme `def`, ni comme
hypothèse, ni comme nouveau budget (`AUDIT_DEPOT_10DJ.txt` R4).
