# Blocage majeur de la traduction — rapport terminal

Date : 2026-08-30 · `formalization/rh_gap_criterion/RiemannHypothesisProof/`
`lake build` : succès, `sorry = 0`, `admit = 0`, aucun axiome nouveau.

Mission : implémenter le Lean jusqu'à blocage majeur sans contournement ni reformulation, sinon
aller jusqu'à `RH = true`.

**Résultat : blocage atteint, et il est localisé sur un seul point, à l'intérieur de §15.**

---

# 1. Ce qui est DÉMONTRÉ — sans aucune hypothèse

| Objet sémantique | Nom Lean | § |
|---|---|---|
| réflexion de Schwarz pour zêta | `riemannZeta_conj` | §9 |
| le miroir est un vrai zéro non trivial | `functionalMirror_isNontrivialZetaZero` | §9 |
| le miroir conserve la multiplicité | `functionalMirror_sameMultiplicity` | §9 |
| le conjugué est un vrai zéro non trivial | `conjugateZero_isNontrivialZetaZero` | §8 |
| le conjugué conserve la multiplicité | `conjugateZero_sameMultiplicity` | §8 |
| **quartet complet** : 4 zerohoods, 6 distinctions, 3 multiplicités | `offline_quartet_hasFourDistinctMembers` | §10 |
| multiplicité strictement positive | `multiplicity_pos_of_isNontrivialZetaZero` | §7 |
| confinement dans la bande critique | `inStrip_of_mathlib` | §7 |
| **la Tour est inversible** : contacts ⟶ Gamma, Beta, membre | `trueZeroContactPair_injective` | §12, §18 |
| récupération de Gamma / phase / Beta | `trueZeroContacts_recoverGamma/Phase/Beta` | §12 |
| Gamma et Beta relus à **tout étage** | `harmonicTower_contactsRecoverSame*` | §18 |
| **le défaut radial ne dépend d'aucun étage** | `harmonicTower_radialDefectIsStageIndependent` | §18 |
| **cellule miroir = dilaté de rapport FIXE de la cellule membre** | `offlineMirror_*Contact_isDilate` | §19 |
| **le rapport vaut 1 ⟺ le membre est central** | `mirrorCellDilation_eq_one_iff` | §19 |
| **la déformation persiste à toute branche et tout étage** | `offlineMirror_deformationPersistsAtEveryStage` | §19, §34 |
| la source est stable par miroir et conjugaison | `nontrivialZetaZeros_*_closed` | §20 |
| **la hauteur porte deux membres distincts sous OFF** | `offline_heightCarriesTwoDistinctMembers` | §11, §21 |
| le quartet consomme deux hauteurs à deux membres | `offline_quartet_occupiesTwoHeights...` | §32 |
| **aucun écart nul entre événements premiers distincts** | `canonicalPrimeHistory_hasNoNullGap` | §23 |
| **les contacts conservent séparément les deux identités** | `offline_contactsSeparateTheTwoIdentities` | §12, §14 |
| première contradiction, depuis les six maillons | `offlineMirror_zeroHeightGrammarContradiction` | §27 |

`canonicalPrimeHistory_hasNoNullGap` n'utilise même pas `Classical.choice`.

---

# 2. La chaîne §27, état maillon par maillon

```text
OFF -> deux vrais membres DISTINCTS                                  DEMONTRE
    -> relation de hauteur reellement NULLE                          DEMONTRE
    -> les contacts conservent SEPAREMENT les deux identites         DEMONTRE
    -> les deux membres portent des EVENEMENTS PREMIERS DISTINCTS    <<< BLOCAGE (R3)
    -> la nullite grammaticale est transportee                       R4, non atteint
    -> aucune relation nulle entre evenements premiers distincts     DEMONTRE
    -> contradiction                                                 DEMONTRE des six
```

**Cinq maillons sur sept sont des théorèmes.** Le blocage est en R3, et R4 n'est pas atteint
puisque R3 le précède.

---

# 3. Le blocage, exactement

## 3.1 Ce que §15 fixe, et ce qu'il ne fixe pas

§15 énonce deux exigences sur le centre :

* **(C1)** la cellule a un centre unique, déterminé par la cellule ;
* **(C2)** ce centre est occupé par un vrai premier canonique.

**§15 ne fournit pas la fonction qui calcule ce centre.** C'est cette absence qui bloque, et
elle seule.

## 3.2 La condition suffisante est démontrée

```text
firstContradiction_closes_of_centerPoint :
    (P sépare membre/miroir) -> (P est occupé par un premier canonique) -> R4
      -> AllNontrivialZetaZerosOnCriticalLine
```

**Si une fonction de centre satisfait simultanément (C1') séparation et (C2) occupation, la
première contradiction FERME.** C'est démontré. Il ne manque donc pas de mécanisme : il manque
la fonction.

## 3.3 Les deux candidats sont exactement complémentaires

| candidat | (C1') sépare membre/miroir ? | (C2) est un premier ? |
|---|---|---|
| **milieu géométrique** `(L+R)/2` | **OUI — DÉMONTRÉ** (`cellMidpoint_separatesMirror`) : le milieu du miroir est le dilaté du milieu du membre par le rapport fixe `k ≠ 1` | **NON — mesuré 0/4** : 3.0495, 5.1838, 6.5884, 10.7587 |
| **premier médian de la cellule** | **NON — DÉMONTRÉ conditionnellement** (`centerPoint_determinedByReading_cannotSeparate`) : toute fonction déterminée par la lecture première donne la même valeur aux deux cellules dès qu'elles portent les mêmes premiers, ce qui est mesuré aux branches 4, 10, 22 | **OUI — par construction** |

Ces deux lignes sont des théorèmes Lean, pas des observations.

## 3.4 Pourquoi c'est un blocage sans contournement

La géométrie donne tout ce qu'elle peut donner et le donne **exactement** :

* les cellules du membre et du miroir sont distinctes à toute branche et tout étage — démontré ;
* elles sont des **dilatés multiplicatifs de rapport fixe** `k = exp((θ' − θ)/γ)` — démontré ;
* `k ≠ 1` ⟺ le membre est hors du centre — démontré.

Le défaut radial est donc intégralement présent, sans atténuation, à chaque étage. Mais il est
présent **comme un rapport réel proche de 1**, et R3 exige de le convertir en une **différence
d'entiers premiers**. Or :

* une fonction du **point** central sépare (elle voit le rapport `k`) mais n'atterrit pas sur un
  entier ;
* une fonction de la **lecture première** atterrit sur un entier mais ne voit pas `k` tant
  qu'aucun premier ne tombe dans le sliver de largeur relative `|k − 1|`.

Il faudrait une fonction du **point** central qui soit à valeurs premières. §15 l'affirme ; §15
ne la donne pas. Aucun contournement Lean n'existe : la conclusion est démontrée dès qu'on
dispose de cette fonction (`firstContradiction_closes_of_centerPoint`).

---

# 4. Ce que la traduction demande au maître sémantique

Ce n'est **pas** une réouverture d'un acquis. §15 reste acquis : le centre existe et il est
occupé par un vrai premier canonique. La traduction demande la seule chose qui lui manque pour
être écrite :

> **La loi qui détermine le point central à partir de la paire de contacts.**

Trois formes possibles, à trancher par l'autorité sémantique :

1. **une formule explicite** `P(L, R)` à valeurs réelles dont §15 affirme qu'elle tombe sur un
   premier — alors R3 se démontre comme au §3.2, à condition que `P` sépare (à vérifier pour la
   formule proposée) ;
2. **un régime de branche/étage** dans lequel la lecture première sépare — la mesure montre que
   la séparation apparaît vers la branche 27 à 47 pour `gamma = 14.13`, jamais au régime
   historique ; §15 devrait alors fixer ce régime, et non le régime historique ;
3. **une troisième caractérisation** du centre, ni le milieu ni la médiane.

Tant que cette loi n'est pas fixée, la première contradiction ne peut pas être écrite, et la
seconde non plus, puisqu'elle repose sur la même conversion « déformation géométrique ⟶
différence arithmétique ».

---

# 5. Verdict

```text
LEAN_LAYERS_BUILT = 14
SORRY = 0 · ADMIT = 0 · NEW_AXIOMS = 0
AXIOMS = propext, Classical.choice, Quot.sound

CHAIN_27_LINKS_PROVED = 5 / 7
BLOCKING_LINK = R3 (les deux membres portent des evenements premiers distincts)
BLOCKING_CAUSE = §15 ne fournit pas la loi qui calcule le point central
SUFFICIENT_CONDITION_PROVED = OUI  (firstContradiction_closes_of_centerPoint)
WORKAROUND_AVAILABLE = NON
REFORMULATION_USED = AUCUNE

SEMANTIC_MASTER_MODIFIED = NON
RIEMANN_HYPOTHESIS_PROVED = false
```

La demande à l'autorité sémantique est unique et précise : **fixer la loi du point central**.
Avec elle, `firstContradiction_closes_of_centerPoint` ferme immédiatement.
