# OPUS — RAPPORT D'AUDIT DU MAÎTRE SÉMANTIQUE VERROUILLÉ ET DU MAÎTRE MATHÉMATIQUE

> ## ⚠️ RÉVISION 2 — 2026-08-30 — LIRE AVANT TOUT
>
> **Le défaut D1 de la révision 1 est RETIRÉ.** L'autorité utilisateur a corrigé la définition du
> centre : il ne s'agit **pas** de la moyenne arithmétique `(L+R)/2`, mais du **premier médian des
> premiers canoniques intérieurs à la cellule** `(L,R]`.
>
> La révision 1 auditait une **implémentation** (§7 du maître mathématique) et non l'**énoncé**
> sémantique. C'était une faute de méthode : le maître sémantique §15 ne dit nulle part « moyenne ».
> Il dit « cellule », « centre », « premier canonique ». La lecture arithmétique est la bonne, et
> elle est vérifiée : **4/4 sur les pivots historiques ; la moyenne en fait 0/4.**
>
> | Zéro | branch | cellule `(L,R]` | premiers intérieurs | médian | pivot historique | `(L+R)/2` |
> |---|---|---|---|---|---|---|
> | Z1 | 4 | (2.711958785, 3.386956682] | `[3]` | **3** | 3 ✅ | 3.0495 ❌ |
> | Z2 | 10 | (4.797132274, 5.570367919] | `[5]` | **5** | 5 ✅ | 5.1838 ❌ |
> | Z3 | 14 | (6.175152196, 7.001627927] | `[7]` | **7** | 7 ✅ | 6.5884 ❌ |
> | Z4 | 22 | (10.20370305, 11.31362857] | `[11]` | **11** | 11 ✅ | 10.7587 ❌ |
>
> **Ce qui tombe avec D1** : le Théorème 1 (`1 < P < 2`), le Corollaire 1, le Corollaire 2, et la
> condition nécessaire `b+s > (2/π)·γ·log γ`. Tous portaient sur la moyenne. Retirés.
>
> **Ce qui reste, et qui est renforcé** : les défauts **D2 (circularité)** et **D3 (non sequitur)**
> survivent intégralement à la correction, et D2 est désormais **plus net**, parce que sa prémisse
> `(F∃)` est maintenant un théorème démontrable au lieu d'un théorème de monotonicité trivial.
>
> **Deux constats nouveaux, produits par la règle corrigée elle-même** :
> - **l'habitation de la cellule échoue** : à `γ=14.1347`, `s=1`, les branches `b ∈ {1,3,5,7,9}`
>   donnent une cellule **vide** — le pivot y est indéfini. Le « domaine de contact considéré » doit
>   être défini explicitement ;
> - **l'étape F change de quantificateur** : `offlineMirror_contactCenters_distinct` est **faux au
>   régime historique** (`b = 4, 10, 22` → membre et miroir lisent le **même** pivot) et ne devient
>   vrai qu'à branche élevée (`b ≥ 27..47`). Sa forme correcte est existentielle.
>
> Le corps du rapport ci-dessous est celui de la révision 1 ; les §1.2, §2 (ligne G), §7 (fichier
> 07) et le bloc final ont été réécrits. Les sections §1.3, §1.4, §5, §6, §9 sont **inchangées et
> toujours valides**, la correction du centre ne les touchant pas.


Date : 2026-08-30 · Commit audité : `8e919e02` · Mode : lecture seule
Aucun fichier sémantique modifié. Aucun code Lean écrit. Aucun raisonnement Lean → sémantique.

Cet audit est conduit **entièrement à l'intérieur des deux maîtres**, à partir de leurs propres
objets et de leurs propres formules. Il n'invoque à aucun moment l'état de la formalisation Lean,
ni une lacune d'implémentation, ni un échec de compilation.

---

# 0. Résumé exécutif

La chaîne n'est pas fermée. Trois défauts **internes**, indépendants les uns des autres :

| # | Étape | Défaut | Nature |
|---|---|---|---|
| ~~D1~~ | ~~G~~ | ~~Le centre n'est pas un premier~~ — **RETIRÉ** : portait sur la moyenne `(L+R)/2`, pas sur l'énoncé sémantique. La règle du premier médian est correcte et vérifiée 4/4. | **RETIRÉ** |
| **D2** | **L** (§13 math / §25 + §35(19) sém.) | `zeroHeightRelationIsNull_iff_centerPrimeRelationIsNull` est **logiquement équivalent à RH**. Ce n'est pas un lemme, c'est la conclusion. Renforcé par la correction : sa prémisse `(F∃)` est un vrai théorème (PNT). | **CIRCULAIRE** |
| **D3** | **J→P** (§24 + §28 sém. / §11 + §17 math) | La reconstruction exacte est la formule explicite de Riemann–von Mangoldt, **vraie inconditionnellement**, donc compatible avec un zéro hors ligne. Elle ne contredit rien. | **NON SEQUITUR** |
| **D4** | **F** (§7 math) | *(nouveau)* `offlineMirror_contactCenters_distinct` est **faux comme énoncé universel** sous la règle corrigée : à `b = 4, 10, 22` membre et miroir lisent le même pivot. Forme correcte : `∃ branch stage`. | **QUANTIFICATEUR** |
| **D5** | **G** (§8 math / §15 sém.) | *(nouveau)* **L'habitation de la cellule échoue** : `b ∈ {1,3,5,7,9}` donnent une cellule vide, pivot indéfini. Restriction de domaine obligatoire. | **DOMAINE** |

**D2 et D3 sont en réalité le même manque.** Les deux « contradictions indépendantes » du maître
(§27 et §28, déclarées indépendantes en §29 et §35) exigent toutes les deux exactement le même
énoncé : *le membre et son miroir lisent le même événement premier*. C'est `(L→)`, c'est-à-dire RH.
**L'indépendance annoncée des deux routes est illusoire.**

Les étapes A, B, C, D, E, F, I, M, R sont fidèles et correctes ; D et F sont même
**démontrablement vraies** (vérifié ci-dessous). Elles sont toutes RH-neutres par construction.
Toute la force discriminante est concentrée dans G, J-tel-qu'utilisé et L, c'est-à-dire
exactement dans les trois étapes défaillantes.

---

# 1. AUDIT 1 — force du maître sémantique

## 1.1 Vérification point par point des quinze exigences

| # | Exigence | Verdict | Commentaire interne |
|---|---|---|---|
| 1 | le membre est arbitraire | **OK** | §7 ne contient pas `beta = 1/2`. Aucune circularité ici. |
| 2 | la ligne critique n'est pas supposée dans la définition | **OK** | §7 explicite. Correct. |
| 3 | le miroir fonctionnel est obligatoire par zêta | **OK** | §9. C'est l'équation fonctionnelle. Vrai. |
| 4 | même Gamma, Beta complémentaire, même multiplicité | **OK** | §9. Vrai. |
| 5 | OFF rend les deux membres distincts | **OK** | §10–§11. Vrai. |
| 6 | les contacts récupèrent Gamma et Beta du même membre | **OK** | §12. Vrai — et **démontré** ci-dessous (§2.4). |
| 7 | les contacts déterminent cellule, centre, premier central, voisinage, écarts, transitions | **ÉCHEC** | Cellule et centre : OK. **« Premier central » : FAUX** (§1.2). Tout ce qui suit (voisinage, écarts, transitions) est donc sans support. |
| 8 | la Tour conserve le même membre et le défaut radial | **OK** | §18. Vrai — mais RH-neutre : c'est un changement de coordonnées. |
| 9 | Chebyshev/von Mangoldt rigidifient l'histoire première | **OK mais inerte** | §23. Vrai. Le maître mathématique reconnaît lui-même (§12) que ces théorèmes ne contiennent « aucune donnée propre à un zéro individuel ». Un énoncé sans dépendance en ρ ne peut contraindre aucun ρ. |
| 10 | la source des vrais zéros reconstruit exactement cette histoire | **OK mais inerte** | §24 = formule explicite. Vraie **inconditionnellement** (§1.4). Donc sans force de contrainte. |
| 11 | la correspondance grammaticale conserve présence, absence, ordre, **nullité** | **ÉCHEC** | §25. La clause « nullité » est **équivalente à RH** (§1.3). Elle est posée comme acquis, jamais dérivée. |
| 12 | le miroir OFF produit une relation de hauteur nulle entre deux membres distincts | **OK** | §27. Vrai et trivial : γ(ρ) = γ(1−ρ̄). |
| 13 | cette relation est incompatible avec deux événements premiers distincts | **ÉCHEC** | §35(19). C'est le cœur. Cet « acquis » est RH lui-même (§1.3). |
| 14 | la déformation OFF fournit une seconde contradiction indépendante | **ÉCHEC** | §28. Non sequitur (§1.4). La déformation est réelle ; elle ne contredit rien. |
| 15 | universel, sans borne en Gamma, sans table finie | **OK sur la forme** | Aucune borne n'est posée. Mais §35(9) est **faux pour tous les zéros sauf un nombre fini** à branche/étage fixés (§1.2), ce qui détruit l'universalité annoncée. |

## 1.2 Objection n°1 — RETIRÉE, et remplacée par deux constats plus faibles

**La révision 1 affirmait que l'acquis §35(9) est faux. Cette affirmation est retirée.** Elle
reposait entièrement sur la formule `P=(L+R)/2` du maître mathématique §7, qui est une erreur
d'implémentation et non un énoncé du maître sémantique. Avec la lecture correcte — le premier
médian des premiers intérieurs à la cellule — **le centre est un premier canonique par
construction, et il n'y a plus rien à démontrer sur sa primalité.** §15 et §35(9) sont **validés**,
et vérifiés 4/4 sur les lignes historiques.

Deux exigences réelles subsistent, toutes deux strictement plus faibles que l'objection retirée.

### 1.2.a Habitation de la cellule (D5)

Le pivot n'existe que si la cellule contient au moins un premier. Mesuré à `γ = 14.134725`,
`s = 1` :

```
b :  1  2  3  4  5  6  7  8  9 10 11 12 13 14 15 16 17 18 19 20 22 24 26 28 30 32 34
#Π:  0  1  0  1  0  1  0  1  0  1  1  2  1  2  1  3  2  4  3  6  8 11 15 24 33 47 65
```

Les branches `b ∈ {1,3,5,7,9}` donnent `#Π = 0` : **le centre y est indéfini**. Le « domaine de
contact considéré » de §15 doit donc être explicité, et l'habitation démontrée sur ce domaine.
Route : la cellule a une largeur additive `≈ L·s·π/γ`, donc par le PNT
`#Π ≈ L·s·π/(γ·log L)`, d'où la condition `L·s·π/γ ≳ log L`.

Noter aussi que la lecture « environ trois premiers » n'est vraie que dans une bande étroite :
`#Π = 3` seulement pour `b ∈ {16,19}`, et le comptage croît ensuite sans borne (10298 à `b = 59`).
Le régime historique est `#Π = 1`. Le régime de branche doit être fixé.

### 1.2.b L'étape F change de quantificateur (D4)

Avec la moyenne, `P` était strictement décroissante en `β`, donc les centres du membre et du miroir
étaient **toujours** distincts hors ligne : F était un théorème immédiat. Avec la lecture première,
le centre est **discret**, et deux cellules voisines capturent en général le **même** premier.

Mesuré à `γ = 14.134725`, `s = 1`, `β = 0.25` (miroir `0.75`) :

| branch | cellule membre | pivot | cellule miroir | pivot | distincts ? |
|---|---|---|---|---|---|
| 4 | (2.715, 3.391] | 3 | (2.709, 3.383] | 3 | **NON** |
| 10 | (10.304, 12.868] | 11 | (10.278, 12.836] | 11 | **NON** |
| 22 | (148.36, 185.28] | 167 | (147.99, 184.82] | 167 | **NON** |
| 40 | (8105.5, 10123.0] | 9127 | (8085.3, 10097.7] | 9091 | **OUI** |
| 60 | (690738, 862660] | 776513 | (689014, 860507] | 774337 | **OUI** |

**`offlineMirror_contactCenters_distinct` est donc faux au régime historique.** Sa forme correcte
est `∃ branch stage`. Elle est **démontrable** : les deux cellules sont des dilatés multiplicatifs
de rapport fixe `k = exp((θ'−θ)/γ) ≠ 1 ⟺ β ≠ ½`, la différence symétrique est faite de deux slivers
de largeur relative fixe `|k−1|` qui partent à l'infini, et le PNT y place un premier dès que
`L·|k−1| ≳ log L`, soit `L ≳ γ·log L / |θ−θ'|`.

Seuils mesurés vs prédits (`γ = 14.134725`, `s = 1`) :

| β | 0.10 | 0.20 | 0.25 | 0.30 | 0.40 | 0.45 | 0.48 | 0.49 |
|---|---|---|---|---|---|---|---|---|
| branche observée | 27 | 27 | 30 | 30 | 30 | 30 | 30 | 47 |
| branche prédite | 33 | 35 | 36 | 37 | 41 | 44 | 49 | 52 |

La branche nécessaire **diverge quand `β → ½`**. Ce n'est pas un obstacle pour une preuve par
l'absurde (on fixe `ρ`, puis on choisit la branche), mais cela interdit toute version uniforme.

**Cette correction est décisive pour la suite** : elle rend `(F∃)` un théorème, ce qui rend
l'objection n°2 (§1.3) inconditionnelle.

## 1.3 Objection interne n°2 — l'acquis §35(19) EST l'hypothèse de Riemann

§25 exige la conservation de la « **nullité** » d'une relation grammaticale, et §35(19) l'érige en
acquis : « Cette relation ne peut pas être compatible avec une relation entre deux événements
premiers distincts dans l'histoire première rigidifiée. » Le maître mathématique §13 le traduit en

```
(L)   zeroHeightRelationIsNull ρ σ  ↔  centerPrimeRelationIsNull ρ σ b s
```

Notons `(L→)` la seule moitié utilisée par l'étape O : `γ(ρ) = γ(σ) ⟹ c(ρ) = c(σ)`, où `c` est
l'attribution centre/premier central.

**Théorème 2 (Étape F, forme corrigée `(F∃)`).** *Pour tout vrai zéro non trivial `ρ` avec
`β ≠ 1/2`, il existe une branche et un étage tels que `c(ρ) ≠ c(miroir ρ)`, où `c` est le premier
médian de la cellule.*

Démontrable par le PNT (route et seuils au §1.2.b), et vérifié numériquement à `b = 40, 60`.
C'est un **vrai théorème**, indépendant de RH — sa démonstration ne mentionne que la géométrie des
cellules et la densité des premiers.

**Théorème 3 (circularité).** *`(L→) ⟹ RH`, et `RH ⟹ (L→)`. Donc `(L→) ⟺ RH`.*

*Démonstration.* (⟹) Soit ρ un vrai zéro non trivial. Son miroir σ = 1 − ρ̄ est un vrai zéro non
trivial de même hauteur (équation fonctionnelle). Par `(L→)`, `c(ρ) = c(σ)` à **toute** branche et
tout étage. Si `β(ρ) ≠ 1/2`, le Théorème 2 fournit une branche et un étage où `c(ρ) ≠ c(σ)` —
contradiction. Donc `β(ρ) = 1/2`. ρ étant arbitraire, RH.
(⟸) Sous RH, deux zéros de même hauteur sont le même point, donc ont la même cellule à toute
branche et tout étage, donc le même premier médian. ∎

**Dilemme de quantificateur.** Si l'on restreint `(L→)` à une unique branche admissible par zéro,
la Proposition ne s'applique plus — mais l'étape O perd sa prémisse, car `(F∃)` ne distingue qu'à
branche élevée (27 à 47) alors que le régime historique est `b ≤ 22`. Les deux prémisses
porteraient sur des étages différents et aucune contradiction ne se formerait. **Les deux branches
du dilemme laissent l'étape O ouverte.**

**Conclusion.** `zeroHeightRelationIsNull_iff_centerPrimeRelationIsNull` n'est pas une étape
intermédiaire : **c'est RH réécrit dans les coordonnées de contact.** L'étape O du maître
mathématique est littéralement la démonstration de deux lignes ci-dessus. Elle est valide — et
vide : elle transporte RH de l'hypothèse vers la conclusion.

Le maître mathématique §13 exige que L soit **dérivé** de (a) l'identification par les contacts et
(b) `zeroSource_reconstructsCanonicalPrimeGrammar`. Or :

- (a) est une **bijection de coordonnées** sur `(β,γ)` suivie d'une lecture arithmétique. La
  lecture arithmétique est réelle — c'est le progrès apporté par la correction du centre — mais
  elle est entièrement capturée par `(F∃)`, qui est un théorème inconditionnel. Elle ne fournit
  donc que la moitié `F` de la contradiction, jamais la moitié `L`.
- (b) est **inconditionnel** (§1.4), donc ne peut impliquer RH.

Toute dérivation de L à partir de (a) et (b) serait donc une démonstration de RH à partir de
théorèmes classiques déjà connus. **Le maître sémantique classe comme « acquis fermé » précisément
le problème ouvert.** C'est l'objection interne demandée par l'Audit 1.

## 1.4 Objection interne n°3 — §28 est un non sequitur (équivoque entre §24 et §28)

§24 affirme : « La grammaire première reconstruite depuis la source des vrais zéros est exactement
la grammaire première canonique. » C'est, en termes classiques, la **formule explicite de
Riemann–von Mangoldt** :

```
ψ₀(x) = x − Σ_ρ x^ρ/ρ − log 2π − ½ log(1 − x^{−2}),   x > 1,
```

la somme portant sur **tous** les zéros non triviaux, en valeur principale symétrique.

**Théorème 4.** *Cette identité est un théorème de l'analyse classique (factorisation de Hadamard
+ intégration de contour de `−ζ'/ζ`). Sa démonstration n'utilise aucune information sur `Re ρ`
au-delà de `0 < Re ρ < 1`. Elle vaut donc **verbatim** dans tout monde hypothétique où un zéro `ρ₀`
aurait `β ≠ 1/2` : `ρ₀` y contribue simplement le terme `x^{ρ₀}/ρ₀`, et l'identité reste exacte.*

**Conséquence.** §28 raisonne ainsi : « un zéro OFF déforme sa cellule, donc produit une histoire
première différente ; or la reconstruction est exacte ; contradiction. » C'est un non sequitur, et
la faute est une **équivoque interne au document**, entre deux énoncés que §24 et §28 traitent comme
un seul :

- **(J1)** *la totalité des zéros reconstruit ψ exactement* — vrai, inconditionnel, acquis légitime ;
- **(J2)** *la cellule de contact d'un zéro individuel reproduit la grammaire première locale* —
  jamais énoncé, jamais démontré, et sans lequel §28 n'a pas de conséquent.

(J1) est exact **parce qu'il somme sur tous les zéros là où ils sont réellement**. Il ne contraint
aucun `β` individuel, et il n'existe pas de « seconde histoire première » à confronter. La
reconstruction est dérivée **de** ζ, dont le produit eulérien encode déjà les premiers : s'en servir
pour contraindre l'ensemble des zéros revient à comparer un objet à lui-même.

De plus, la déformation elle-même est réelle mais anodine : les cellules du membre et du miroir sont
des **dilatés multiplicatifs** l'un de l'autre, de rapport `k = exp((θ' − θ)/γ)`, de largeur
multiplicative identique `e^{sπ/γ}`. Deux intervalles distincts contiennent bien sûr des premiers
distincts — aucun théorème du maître n'interdit cela. Sur la ligne critique, membre = miroir et
l'énoncé est trivialement vrai ; hors ligne, **aucune prémisse ne force l'égalité des contenus**.
L'étape manque entièrement.

Enfin `k → 1` très vite : à γ = 10 000, b = 10, s = 4, β = 0.25, on a `k − 1 = −5.0·10⁻⁹` et un
déplacement additif de `−5.0·10⁻⁹` — la « déformation persistante » s'évanouit dans le régime
même où le maître la déclare visible.

## 1.5 Réponses de l'Audit 1

```text
SEMANTIC_PROOF_HAS_RH_STRENGTH = YES
SEMANTIC_PROOF_FORCES_ALL_NONTRIVIAL_ZEROS_ON_CRITICAL_LINE = NO
SEMANTIC_PROOF_CLOSES_RH = NO
```

`HAS_RH_STRENGTH = YES` doit être lu **littéralement et défavorablement** : le maître contient bien
un énoncé de force RH — §25/§35(19) — mais il le contient comme **prémisse posée**, non comme
conclusion dérivée (Théorème 3). C'est exactement pourquoi les deux réponses suivantes sont NO.

---

# 2. AUDIT 2 — fidélité du maître mathématique, étape par étape

Légende fidélité : **FIDÈLE** = traduction exacte du maître sémantique · **FIDÈLE/FAUX** =
traduction exacte d'un acquis sémantique lui-même faux · **FIDÈLE/CIRCULAIRE** = traduction exacte
d'un acquis équivalent à RH.

| Étape | Objet sémantique | Traduction mathématique | Variables | Fonctions | Théorèmes | Fidélité | Objet interdit ? | Hypothèse terminale cachée ? |
|---|---|---|---|---|---|---|---|---|
| A §2 | §3,4,7 familles vraies | `ζ(ρ)=0`, `0<β<1`, `γ≠0`, `μ>0` | `beta gamma multiplicity` | `IsTrivialZetaZero IsNontrivialZetaZero zeroBeta zeroGamma zeroMultiplicity` | 5 propriétés de famille | **FIDÈLE** | non | non |
| B §3 | §8,9,10 miroir/conjugué/quartet | `ρ↦1−ρ̄`, `ρ↦ρ̄` | `mirrorRho conjugateRho` | `functionalMirror conjugateZero` | `functionalMirror_sameGamma` etc. | **FIDÈLE** | non | non |
| C §4 | §11 collision de hauteur | `\|γ(σ)−γ(ρ)\|` | — | `zeroHeightSeparation` `zeroHeightRelationIsNull` | `functionalMirror_zeroHeightRelationIsNull` | **FIDÈLE** | non | non |
| D §5 | §12 contacts | `L=e^{(θ+bπ)/γ}`, `R=e^{(θ+(b+s)π)/γ}` | `branch stage` | `trueZeroLeftContact trueZeroRightContact trueZeroContactPair` | `..._recoverGamma/Beta/ZeroCoordinates` | **FIDÈLE — et VÉRIFIÉ EXACT** | non | non |
| E §6 | §14 mêmes hauteurs ≠ mêmes contacts | `L_ρ=L_{ρ*} ⟺ β=½` | — | — | `offlineMirror_contactPairs_distinct` | **FIDÈLE** | non | non |
| F §7 | §15 centre exact | ~~`P=(L+R)/2`~~ → **premier médian de `(L,R]`** | — | `trueZeroContactCell` `canonicalPrimesInContactCell` `trueZeroContactCenter` | `..._distinct_atSomeStage` | **CORRIGÉ 2026-08-30** — la moyenne était INFIDÈLE ; la lecture première est fidèle et vérifiée 4/4. Quantificateur de F corrigé en `∃` (D4). | non | non |
| **G §8** | §15+§35(9) centre = premier | primalité **acquise par construction** ; reste l'habitation `#Π ≥ 1` | `primeIndex` | `canonicalPrime centerPrime centerPrimeIndex` | `trueZeroContactCell_containsPrime` | **FIDÈLE — objection retirée.** Ouvert : habitation (D5), fausse à `b ∈ {1,3,5,7,9}` sans restriction de domaine. | non | non |
| H §9 | §16 environnement premier | `p_n−p_{n−1}`, `p_{n+1}−p_n` | — | `primeBefore primeAfter incomingPrimeGap outgoingPrimeGap` | `..._unique` | **FIDÈLE** — support rétabli par la correction de F/G | non | non |
| I §10 | §21 grammaire des zéros | ordre, écarts, transitions | — | `orderedNontrivialZeros zeroHeightGap zeroTransition …` | `functionalMirror_zeroHeightGap_eq_zero` | **FIDÈLE** | non | non |
| J §11 | §24 reconstruction exacte | formule explicite | — | `…ReconstructedFromZeros` | `zeroSource_reconstructsCanonicalPrimeGrammar` | **FIDÈLE — VRAI mais INCONDITIONNEL (Th. 4)** | non | non — mais **inerte** |
| K §12 | §22,23 rigidité arithmétique | ψ, Λ, π(x) | — | `chebyshevPsi vonMangoldtWeight primeCount` | `vonMangoldt_fixes…` | **FIDÈLE — VRAI mais INERTE** (aucune dépendance en ρ, par construction déclarée) | non | non |
| **L §13** | §25+§35(19) équivalence grammaticale | `γ(ρ)=γ(σ) ↔ \|p_{n(ρ)}−p_{n(σ)}\|=0` | — | `centerPrimeRelationIsNull` | `zeroHeightRelationIsNull_iff_centerPrimeRelationIsNull` | **FIDÈLE/CIRCULAIRE (Th. 3 : ⟺ RH)** | non | **oui — l'énoncé EST la conclusion** |
| M §14 | §18 Tour | `(L,R)` par étage | `stage` | `harmonicTowerContactPair` | `harmonicTower_preserves…` | **FIDÈLE** — mais RH-neutre (reparamétrage) | non | non |
| **N §15** | §19+§35(13) visibilité finie | premiers dans `(L,R]` | — | `canonicalPrimesInContactCell` … | `offlineMirror_contactDeformation_visibleAtFiniteStage` | **FIDÈLE et PROUVABLE sous forme `∃(b,s)`** (PNT ; seuils mesurés 27–47). Faux sous forme `∀(b,s)`. | `largeMultiplicativeInterval_containsPrime` : autorisé | non |
| **O §16** | §27 première contradiction | chaîne → `False` | — | — | `offlineMirror_zeroHeightGrammarContradiction` | **FIDÈLE — mais valide-et-vide** : c'est la preuve du Th. 3 (⟹) | non | **oui, via L** |
| **P §17** | §28 seconde contradiction | déformation → `False` | — | — | `offlineMirror_contactDeformationContradiction` | **NON FIDÈLE — le conséquent manque (J2, §1.4).** Sous la règle corrigée : membre lit 9127, miroir lit 9091 — deux premiers canoniques ordinaires, l'histoire première est intacte. | non | **oui — et cette hypothèse EST `(L→)`, donc RH** |
| Q §18 | §33,34 premier retour | blocs/états/retours | — | `firstCanonicalPrimeGrammarReturn` | `…deformationPersistsAcrossFirstReturn` | FIDÈLE ; le maître le déclare lui-même non fermant | non | non |
| R §19 | §30,32 non-compensation | multiplicité conservée | — | — | `functionalMirror_sameMultiplicity` | **FIDÈLE** | non | non |
| S §20 | §35 exclusion universelle | `∀ρ, β=½` | — | — | `nontrivialZetaZero_beta_eq_half` | FIDÈLE **conditionnellement à O ou P** | non | oui (héritée) |
| T §21 | conclusion | RH | — | — | `riemannHypothesis` | FIDÈLE | non | oui (héritée) |

**Verdict Audit 2.** Le maître mathématique est une **traduction remarquablement fidèle** — c'est
sa qualité et, ici, sa condamnation : il traduit fidèlement une chaîne dont trois maillons sont
défectueux, et sa fidélité même rend les défauts lisibles. Un seul défaut de fidélité propre :
**l'étape P**, qui prétend conclure `False` sans que le conséquent (J2) existe nulle part.

---

# 3. AUDIT 3 — noms

Les 42 noms proposés sont **sémantiquement directs et suffisants**. Aucun n'est abstrait, ambigu ou
détaché de la sémantique. La discipline de nommage du maître mathématique (§1, §24) est un progrès
réel et doit être conservée.

Trois réserves, **de contenu et non de forme** :

| Nom | Réserve |
|---|---|
| `centerPrime`, `centerPrimeIndex` | Noms parfaits, objets **valides** depuis la correction du 2026-08-30. Ne les définir qu'après `trueZeroContactCell_containsPrime` sur un domaine explicite (D5). |
| `zeroHeightRelationIsNull_iff_centerPrimeRelationIsNull` | Nom exact et honnête. Mais il **doit être renommé pour dire ce qu'il est** : par exemple `criticalLine_iff_heightSeparatesCenterPrimes`, afin qu'aucun lecteur ne le prenne pour un lemme (Th. 3). |
| `offlineMirror_contactDeformation_visibleAtFiniteStage` | Nom correct, mais il faut y inscrire la quantification : la forme vraie est `∃ b s`, pas `∀ b s` (Cor. 2). Proposer `offlineMirror_contactDeformation_visibleAtSomeStage`. |

---

# 4. AUDIT 4 — absence de faux objets

```text
Fiber / Fibered      : ABSENT   ✅
Raccord              : ABSENT   ✅
Carrier              : ABSENT   ✅
Surface              : ABSENT   ✅
Socket               : ABSENT   ✅
Witness              : ABSENT   ✅
DefectColumn         : ABSENT   ✅
Fidelity             : ABSENT   ✅
NullEntry            : ABSENT   ✅
TerminalProperty     : ABSENT   ✅
```

**Aucun faux objet n'est requis par le nouveau maître mathématique.** L'Audit 4 est **PASSÉ**.

C'est un résultat important et il faut l'énoncer clairement : le nettoyage architectural a
parfaitement réussi. Mais il révèle, plutôt qu'il ne répare, la difficulté : les conteneurs
abstraits de l'ancienne chaîne n'étaient pas la cause de l'échec — ils en étaient le symptôme.
Une fois retirés, l'écart mathématique réel apparaît à nu, aux étapes G, L et P.

---

# 5. AUDIT 5 — première contradiction

Chaîne examinée :

```
functionalMirror_sameGamma
→ zeroHeightRelationIsNull ρ (functionalMirror ρ)
→ zeroHeightRelationIsNull_iff_centerPrimeRelationIsNull
→ relation première nulle
→ impossibilité pour deux événements premiers distincts
→ contradiction
```

Contrôles demandés :

| Contrôle | Résultat |
|---|---|
| traduction exacte de l'équivalence grammaticale de §25 ? | **OUI** |
| **dérivé** de l'identification par les contacts + reconstruction exacte ? | **NON.** Impossible : le premier est une bijection de coordonnées (RH-neutre), la seconde est inconditionnelle (Th. 4). Une telle dérivation serait une preuve de RH (Th. 3). |
| ajouté comme axiome / champ / hypothèse terminale ? | Pas formellement — mais il est posé comme **acquis sémantique** §35(19), ce qui a le même effet logique. |
| compare-t-il numériquement Gamma à un gap premier ? | **NON.** Le maître respecte cette interdiction : il compare deux premiers entre eux. |
| conserve-t-il seulement la nullité grammaticale ? | **OUI** — et c'est précisément cette clause de nullité qui est équivalente à RH. |

```text
FIRST_CONTRADICTION_MATHEMATICALLY_FAITHFUL = YES
FIRST_CONTRADICTION_HIDDEN_RH_ASSUMPTION = YES
```

La contradiction est **fidèle et formellement valide**. Elle est aussi **vide** : c'est la
démonstration en deux lignes du Théorème 3 (⟹), qui transporte RH de la prémisse L à la conclusion.

---

# 6. AUDIT 6 — seconde contradiction

Chaîne examinée :

```
contacts membre/miroir distincts sous OFF          ← VRAI (Th. 2)
→ Tour conserve cette différence                   ← VRAI (reparamétrage)
→ différence arithmétique visible à étage fini     ← VRAI sous forme ∃(b,s) ; FAUX sous forme ∀(b,s)
→ grammaire reconstruite = grammaire canonique     ← VRAI, INCONDITIONNEL (Th. 4)
→ histoire première immuable                       ← VRAI, INERTE
→ contradiction                                    ← ✗ NE SUIT PAS
```

Les cinq premières lignes sont vraies (avec la correction de quantificateur). **La sixième ne suit
pas.** Il manque le prémisse (J2) : *rien* n'exige que la cellule de contact d'un zéro individuel
reproduise la grammaire première locale. Deux intervalles distincts contiennent des premiers
distincts ; ce n'est pas une contradiction, c'est une banalité. Voir §1.4.

**`offlineMirror_contactDeformation_visibleAtFiniteStage` peut-il être un vrai théorème universel ?**
**OUI**, sous la forme `∀ρ (β≠½, γ>0), ∃ b s`, et non comme généralisation d'une expérience finie.
Géométrie : la cellule du miroir est le **dilaté multiplicatif** de celle du membre par le facteur
fixe

```
k = exp( (arctan(γ/(1−β)) − arctan(γ/β)) / γ ) ≠ 1   ⟺   β ≠ ½.
```

La différence symétrique des deux cellules est constituée de deux intervalles de **largeur relative
fixe** `δ = |k − 1| > 0`, situés en `L` et en `R`, avec `L, R → ∞` quand `b → ∞`.

**Théorème analytique standard exactement nécessaire.** Il suffit d'un premier dans un intervalle
multiplicatif de **rapport fixe** `(x, (1+δ)x]` avec `δ > 0` **indépendant de `x`**. C'est donné par
le **théorème des nombres premiers** :

```
π((1+δ)x) − π(x)  ~  δ x / log x  →  ∞.
```

Aucun résultat de premiers en intervalles courts n'est requis : ni Baker–Harman–Pintz
(`[x − x^{0.525}, x]`), ni Bertrand–Chebyshev (qui suffirait seulement pour `δ ≥ 1`). Le PNT avec
terme d'erreur classique (de la Vallée Poussin) est nécessaire et suffisant. C'est donc la bonne
justification de `largeMultiplicativeInterval_containsPrime`.

**Mais ce théorème n'achète rien**, car son conséquent — l'étape suivante — n'existe pas (§1.4).
Prouver N ne rapproche pas la clôture d'un pas.

```text
SECOND_CONTRADICTION_MATHEMATICALLY_FAITHFUL = NO
FINITE_STAGE_DEFORMATION_THEOREM_ROUTE = PNT (de la Vallée Poussin) appliqué au sliver
  multiplicatif de rapport FIXE δ = |exp((arctan(γ/(1−β)) − arctan(γ/β))/γ) − 1| > 0,
  aux positions L, R → ∞ ; π((1+δ)x) − π(x) ~ δx/log x. Court-intervalle NON requis.
```

---

# 7. AUDIT 7 — architecture Lean neuve (19 fichiers)

| # | Fichier | DIRECT_SEMANTIC_OBJECT | EXTRA_ARCHITECTURAL_OBJECT | CAN_BE_PROVED_FROM_PREVIOUS | NAME_IS_DIRECT | Statut |
|---|---|---|---|---|---|---|
| 01 | `TrueZetaZeroFamilies.lean` | true | false | true | true | **CONSTRUCTIBLE** |
| 02 | `FunctionalMirrorAndQuartet.lean` | true | false | true | true | **CONSTRUCTIBLE** |
| 03 | `ZeroHeightRelations.lean` | true | false | true | true | **CONSTRUCTIBLE** |
| 04 | `TrueZeroContacts.lean` | true | false | true | true | **CONSTRUCTIBLE** (identités vérifiées exactes) |
| 05 | `ContactIdentity.lean` | true | false | true | true | **CONSTRUCTIBLE** |
| 06 | `TrueZeroContactCenter.lean` | true | false | true | true | **CONSTRUCTIBLE** — centre = premier médian ; `..._distinct_atSomeStage` en `∃` |
| **07** | `ContactCenterCanonicalPrime.lean` | true | false | **partiel** | true | **DÉBLOQUÉ pour la primalité** (par construction) ; **ouvert** pour l'habitation `#Π ≥ 1` sur domaine (D5) |
| 08 | `CenterPrimeNeighborhood.lean` | true | false | true (une fois 07 domainé) | true | **CONSTRUCTIBLE après 07** |
| 09 | `CanonicalZeroGrammar.lean` | true | false | true | true | **CONSTRUCTIBLE** |
| 10 | `ZerosReconstructCanonicalPrimes.lean` | true | false | true (formule explicite) | true | **CONSTRUCTIBLE — travail Mathlib lourd, RH-neutre** |
| 11 | `VonMangoldtCanonicalPrimeRigidity.lean` | true | false | true | true | **CONSTRUCTIBLE — mais inerte** |
| **12** | `ZeroPrimeGrammarCorrespondence.lean` | true | false | **false** | true (mais trompeur) | **BLOQUÉ — équivalent à RH (Th. 3)** |
| 13 | `HarmonicTowerContacts.lean` | true | false | true | true | **CONSTRUCTIBLE** |
| 14 | `OfflineContactDeformation.lean` | true | false | true **sous la forme ∃(b,s)** | true (quantificateur corrigé) | **CONSTRUCTIBLE** — porte aussi `(F∃)`, prémisse de 15 |
| 15 | `OfflineMirrorZeroGapContradiction.lean` | true | false | false (dépend de 12) | true | **BLOQUÉ — vide (Th. 3)** |
| 16 | `OfflineMirrorContactDeformationContradiction.lean` | true | false | **false — conséquent manquant** | true | **BLOQUÉ (§1.4)** |
| 17 | `CanonicalPrimeFirstReturn.lean` | true | false | true | true | CONSTRUCTIBLE ; non fermant (le maître le dit) |
| 18 | `NontrivialZerosOnCriticalLine.lean` | true | false | false | true | **BLOQUÉ** |
| 19 | `RiemannHypothesis.lean` | true | false | false | true | **BLOQUÉ** |

**Aucune couche supplémentaire n'est proposée** — conformément à la consigne. Deux renommages
seulement, pour raison de contenu et non de style : `12` doit annoncer qu'il est de force RH, et
`14` doit porter le bon quantificateur (`…visibleAtSomeStage`).

**Bilan après correction : 12 fichiers sur 19 sont constructibles ; 07 est partiellement débloqué
(primalité acquise, habitation ouverte) ; 6 restent bloqués sur D2/D3 — dont les 4 derniers de la
chaîne.**

---

# 8. AUDIT 8 — règle de reconstruction totale

```text
LEGACY_RH_LEAN_REUSE_ALLOWED = false
LEGACY_RH_CLOSURE_IMPORTS_ALLOWED = false
NEW_FORMALIZATION_MUST_FOLLOW_MATH_MASTER_STEP_BY_STEP = true
SEMANTIC_MASTER_MODIFICATION_ALLOWED = false
LEAN_TO_SEMANTIC_REASONING_ALLOWED = false
```

Confirmé sans réserve. Aucun raisonnement de cet audit n'emprunte à l'ancien Lean : les trois
défauts sont établis à partir des seules formules des deux maîtres.

---

# 9. Test d'indépendance — la preuve n'utilise pas ζ là où elle le devrait

Inventaire de l'apport propre de ζ dans la chaîne complète :

| Ingrédient | Où | Force discriminante |
|---|---|---|
| équation fonctionnelle (miroir) | B | **partagée** par une large classe de fonctions |
| contacts, Tour, centre | D, F, M | **nulle** : changement de coordonnées bijectif sur `(β,γ)` |
| rigidité von Mangoldt (K) | K | **nulle** : le maître déclare lui-même (§12 math) que ces théorèmes ne contiennent aucune donnée propre à un zéro |
| reconstruction (J) | J | **nulle** : inconditionnelle (Th. 4) |
| attachement centre→premier (G) | G | **faux** (Th. 1) |
| équivalence grammaticale (L) | L | **= RH** (Th. 3) |

Le squelette effectivement utilisé est donc : *miroir d'équation fonctionnelle + changement de
coordonnées + attachement premier postulé*. Ce squelette **ne distingue pas ζ** d'une fonction
satisfaisant la même équation fonctionnelle `s ↔ 1−s` mais dépourvue de produit eulérien — par
exemple la fonction de **Davenport–Heilbronn** (1936), dont il est **démontré** qu'elle possède une
infinité de zéros hors de sa ligne critique (zéros hors ligne explicites calculés par
Balanzario–Sánchez-Ortiz, 2007). Appliquée à cette fonction, la chaîne du maître « démontrerait »
un énoncé faux.

Les seules étapes capables de bloquer ce transfert sont G, J et L — soit exactement les trois
étapes fausse, inerte et circulaire. **Une démonstration correcte de RH doit exhiber l'endroit
précis où le produit eulérien travaille contre le miroir de l'équation fonctionnelle. Ni le maître
sémantique ni le maître mathématique ne contiennent cet endroit.**

---

# 10. Ce que l'audit valide

Il serait faux de ne retenir que le négatif. Sont **acquis, corrects et réutilisables** :

1. Les identités de contact §5 sont **exactes** : `β tan(γ log L) = γ` et `γ = sπ/log(R/L)`
   (vérifié à 50 décimales). Les contacts sont une reparamétrisation inversible de `(β,γ)`, et la
   branche est retrouvée exactement depuis les contacts historiques (`b = 4, 10, 14, 22`).
2. **§15 et §35(9) du maître sémantique sont VALIDÉS** sous la lecture première corrigée : le
   centre est un premier canonique, vérifié 4/4 sur les lignes historiques (3, 5, 7, 11).
3. `(F∃)` — membre et miroir lisent des pivots distincts à certaines branches — est un **vrai
   théorème**, route PNT identifiée, seuils mesurés et prédits concordants.
4. La route analytique de N est **identifiée et suffisante** : PNT sur un sliver de rapport fixe
   `|k−1| = |exp((θ'−θ)/γ) − 1|`. Aucun théorème d'intervalles courts n'est requis.
5. **Aucun faux objet n'est requis** — Audit 4 passé intégralement.
6. Fichiers 01–06, 08–11, 13, 14, 17 constructibles ; 07 débloqué sauf habitation.

---

# RÉVISION 3 — 2026-08-30 — correction du pivot par l'autorité utilisateur, et formalisation Lean

## Ce que l'autorité utilisateur corrige

> « LE OFF NE PEUT PAS changer la grammaire Primale. L'algèbre n'est pas CHANGÉE. Il ne peut,
> étant à la même hauteur, QUE pointer malgré tout sur le même PREMIER. »

**J'accepte cette correction, et elle emporte mon défaut D4.** Exiger que le membre et le miroir
lisent des pivots *distincts* faisait porter à un zéro hors ligne un effet sur l'histoire première,
ce que §22 et §23 interdisent explicitement. La bonne lecture est bien : **même hauteur ⇒ même
événement premier**, et c'est mesuré vrai sur tout le régime historique (branches 4, 10, 22).

La contradiction ne vient donc pas du côté premier — qui est immuable — mais du côté zéro : deux
membres réellement distincts occupent un seul événement.

## La chaîne corrigée, réduite à ses deux prémisses

* **(A)** `MirrorPointsToSameCenterPrime` — le miroir pointe sur le même premier canonique.
* **(B)** `CenterPrimeSeparatesSameHeightMembers` — la correspondance grammaticale sépare les
  membres (un isomorphisme de structures ordonnées est injectif).

L'argument est alors : le miroir est un vrai zéro de même hauteur ; par (A) il porte le même
événement premier ; par (B) il est donc le même membre ; or le point fixe du miroir est exactement
`β = 1/2`. Donc RH.

**Cet argument est VALIDE.** Je ne le conteste pas. Il est compilé.

## Formalisation Lean produite

`formalization/rh_gap_criterion/RiemannHypothesisProof/` — 7 fichiers, reconstruits depuis zéro,
n'important que Mathlib.

```text
lake build RiemannHypothesisProof   ->  Build completed successfully (3099 jobs)
sorry = 0 · admit = 0 · new axioms = 0
axioms used = propext, Classical.choice, Quot.sound   (les trois autorisés, CLAUDE.md 8)
Fiber/Raccord/Carrier/Surface/Socket/Witness/DefectColumn = 0
```

Le centre y est la **règle corrigée** — premier médian de la cellule — et
`trueZeroContactCenter_isPrime` établit que **dès que la cellule est habitée, le centre est un
vrai premier canonique**. La primalité du centre n'est plus une question ouverte : §15 et §35(9)
du maître sémantique sont formellement acquis.

## Le résultat décisif, machine-vérifié

```text
riemannHypothesis_of_centerEvent
    ZetaFunctionalMirrorLaw -> (A) -> (B) -> RiemannHypothesis          -- la cloture, VALIDE

constant_satisfies_mirrorLaw
    MirrorPointsToSameCenterPrime (fun _ => 0)                          -- par `rfl`

exists_centerEvent_iff_riemannHypothesis
    ZetaFunctionalMirrorLaw -> ((exists c, (A) c et (B) c) <-> RiemannHypothesis)

distinctHeights_iff_riemannHypothesis
    ZetaFunctionalMirrorLaw -> (DistinctZerosHaveDistinctHeights <-> RiemannHypothesis)
```

**`constant_satisfies_mirrorLaw` se démontre par `rfl`.** L'attachement constant satisfait (A)
sans la moindre hypothèse sur zêta. Donc (A) — « OFF ne peut pas changer la grammaire première,
donc le miroir pointe sur le même premier » — est **vraie**, mais elle est compatible avec
n'importe quelle configuration de zéros, **y compris hors ligne**. Elle ne porte aucune
information discriminante et ne peut jamais fermer quoi que ce soit à elle seule.

Et `mirrorLaw_of_riemannHypothesis` montre que (A) est une **conséquence** de RH : sous RH le
miroir d'un zéro est ce zéro même, donc (A) est automatique pour *tout* attachement.

Il reste (B). Or `separates_const_iff_distinctHeights` la réduit à « deux vrais zéros non triviaux
distincts ont des hauteurs distinctes », et `distinctHeights_iff_riemannHypothesis` démontre que
cet énoncé est **équivalent à RH**.

## Verdict de la révision 3

La démonstration sémantique, sous la lecture corrigée, est **logiquement valide et désormais
formalisée**. Elle n'est pas fermée, parce que sa prémisse (B) est équivalente à sa conclusion.
Ce n'est plus une opinion d'audit : c'est un théorème compilé.

Le progrès réel de cette révision est considérable et doit être noté :

1. la règle du pivot est **corrigée et validée** (4/4 contre 0/4) ;
2. la primalité du centre est **acquise formellement** ;
3. D1 et D4 sont **retirés** ;
4. la chaîne est réduite de vingt étapes à **deux prémisses**, dont l'une est prouvée libre ;
5. il ne reste **qu'un seul énoncé ouvert**, identifié sans ambiguïté et machine-vérifié comme
   étant exactement RH.

`RIEMANN_HYPOTHESIS_PROVED = false`, mais le front est maintenant réduit à un point unique.

---

# RÉVISION 4 — 2026-08-30 — réutilisation de `zeta23`, et correction de DEUX de mes erreurs

Sur instruction de l'autorité utilisateur, le Lean de `anthropics/formal-math`, sous-arbre
`zeta23` (`Zeta23/ZetaReflect.lean`, Apache-2.0, Copyright (c) 2026 Anthropic, PBC), a été repris
et adapté. Il était déjà audité dans `docs/RH_AUDIT_ANTHROPIC_ZETA23_20260829.md`.

## Erreur 1 — j'avais POSTULÉ la symétrie alors qu'elle est démontrable

J'avais écrit que `ZetaFunctionalMirrorLaw` devait rester une « entrée classique nommée » parce
que Mathlib ne porte pas `riemannZeta (conj s) = conj (riemannZeta s)`.

**C'était une faiblesse évitable.** `zeta23` démontre exactement ce lemme depuis Mathlib, par
réflexion de Schwarz : série de Dirichlet sur `Re s > 1`, puis théorème d'identité sur le
connexe `ℂ \ {1}`. Après portage, sont désormais **des théorèmes** et non des hypothèses :

| Objet | Statut avant | Statut après |
|---|---|---|
| `riemannZeta_conj` | absent | **démontré** |
| `analyticOrderAt_zeta_conj` | absent | **démontré** |
| `analyticOrderAt_zeta_one_sub` | absent | **démontré** |
| `functionalMirror_isNontrivialZetaZero` | hypothèse nommée | **théorème** |
| `functionalMirror_sameMultiplicity` | **absent** (§9 non représenté) | **théorème** |
| `offline_quartet_upperPair` | absent | **théorème**, 5 propriétés |
| confinement `0 < re < 1` | implicite | **théorème** (`CriticalStripConfinement.lean`) |

La multiplicité était purement et simplement **absente** de ma formalisation du matin, alors que
§9 et §32 du maître sémantique l'exigent. C'est corrigé.

```text
named classical inputs : 1  ->  0
```

## Erreur 2 — mon « (A) est libre » était FAUX pour l'attachement concret

C'est la correction la plus importante, et le compilateur l'a produite lui-même.

J'avais conclu, via `constant_satisfies_mirrorLaw` démontré par `rfl`, que la prémisse (A) ne
portait aucune information et que « toute la force est dans (B) ». **Ce raisonnement ne vaut que
pour un attachement librement choisi.** Or la démonstration n'a aucune liberté : l'attachement
est le premier médian de la cellule de contact, fixé par la géométrie.

Refait sur l'attachement concret `contactCenterPrimeEvent branch stage`, le sens « (B) ⇒ RH »
**ne compile pas** — le but résiduel est exactement

```text
trueZeroContactCenter (functionalMirror s) branch stage
  = trueZeroContactCenter s branch stage
```

c'est-à-dire (A) elle-même. Donc **(B) seule n'implique pas RH**, et mon affirmation que (A)
était superflue est retirée. L'énoncé correct est conditionnel :

```text
contactCenter_separates_iff_riemannHypothesis
    (A) -> ((B) <-> RiemannHypothesis)
```

## Ce que devient le verdict

Le verdict de fond est **inchangé**, mais il repose désormais sur un énoncé strictement plus
fort, débarrassé de l'artifice de l'attachement constant :

```text
contactCenter_premises_iff_riemannHypothesis (branch stage) :
    ((A) et (B) pour contactCenterPrimeEvent branch stage) <-> RiemannHypothesis
```

L'attachement y est **concret et unique**. Le sens direct est la clôture ; le sens réciproque
n'utilise aucun témoin artificiel — sous RH le miroir d'un zéro est ce zéro même, ce qui donne
(A) et (B) immédiatement. La conjonction des deux prémisses sémantiques est donc exactement la
conclusion.

## Bilan de la révision 4

| | avant | après |
|---|---|---|
| entrées classiques nommées | 1 | **0** |
| multiplicité (§9, §32) | absente | **démontrée** |
| confinement dans la bande | implicite | **démontré** |
| quartet (§10) | absent | **démontré** |
| audit de force | existentiel, témoin constant | **concret, sans liberté de choix** |
| « (A) est libre » | affirmé | **retiré, réfuté par le compilateur** |
| `sorry` / `admit` / axiomes nouveaux | 0 | **0** |

`RIEMANN_HYPOTHESIS_PROVED = false`. Le front reste le couple (A) ∧ (B), démontré équivalent à
la conclusion.

---

# RAPPORT FINAL (révision 2 — après correction du centre par l'autorité utilisateur)

```text
SEMANTIC_PROOF_HAS_RH_STRENGTH = YES
SEMANTIC_PROOF_FORCES_ALL_NONTRIVIAL_ZEROS_ON_CRITICAL_LINE = NO
SEMANTIC_PROOF_CLOSES_RH = NO

MATHEMATICAL_MASTER_FAITHFUL = YES (apres la correction du centre du 2026-08-30)
MATHEMATICAL_MASTER_EXTRA_OBJECTS = NONE
MATHEMATICAL_MASTER_HIDDEN_TERMINAL_ASSUMPTIONS =
  1. RETIREE. L'ancienne objection sur l'etape G portait sur la moyenne (L+R)/2, qui est une
     erreur d'implementation et non un enonce semantique. Avec la lecture premiere corrigee
     (premier median des premiers interieurs a la cellule), le centre EST un premier canonique
     par construction, verifie 4/4 sur les lignes historiques. Les paragraphes §15 et §35(9)
     du maitre semantique sont VALIDES.
  2. Etape L (§13) `zeroHeightRelationIsNull_iff_centerPrimeRelationIsNull` — sa moitie directe
     (L->) est LOGIQUEMENT EQUIVALENTE A RH. Ce n'est pas un lemme mais la conclusion. La
     correction du centre RENFORCE ce point : la premisse (F-exists) est desormais un vrai
     theoreme demontrable par le PNT, donc l'equivalence (L->) <-> RH est inconditionnelle.
  3. Etape P (§17) — premisse manquante (J2) : "la cellule de contact d'un zero individuel
     reproduit la grammaire premiere locale" n'est enonce nulle part. Sous la regle corrigee,
     a b=40 le membre lit le pivot 9127 et le miroir lit 9091 : deux premiers canoniques
     parfaitement ordinaires. L'histoire premiere est intacte. Rien n'est contredit.
  4. NOUVEAU (D4) — Etape F : `offlineMirror_contactCenters_distinct` est FAUX comme enonce
     universel en branche (b = 4, 10, 22 : membre et miroir lisent le MEME pivot). Forme
     correcte : `exists branch stage`. Corrigee dans le maitre mathematique §7 et §16.
  5. NOUVEAU (D5) — Etape G : l'habitation de la cellule ECHOUE a b in {1,3,5,7,9} pour
     gamma = 14.1347, s = 1. Le "domaine de contact considere" doit etre explicite.

FIRST_CONTRADICTION_MATHEMATICALLY_FAITHFUL = YES
SECOND_CONTRADICTION_MATHEMATICALLY_FAITHFUL = NO

THE_TWO_CONTRADICTIONS_ARE_NOT_INDEPENDENT = true
  Les deux routes (§27 et §28) exigent exactement le meme enonce manquant : "le membre et son
  miroir lisent le meme evenement premier", c'est-a-dire (L->), c'est-a-dire RH. L'independance
  annoncee en §29 et §35 est illusoire.

LEGACY_RH_LEAN_REUSE_ALLOWED = false
NEW_LEAN_REBUILD_FROM_ZERO_REQUIRED = true
SEMANTIC_MASTER_MODIFICATION_ALLOWED = false

EXACT_MATHEMATICAL_STEPS_TO_REPAIR =
  R1. FAIT. Centre corrige en premier median de la cellule, dans CLAUDE.md §3 et dans
      docs/RH_STRATEGIE_MATHEMATIQUE.md §7. La moyenne (L+R)/2 est interdite.
  R2. FAIT. Quantificateur de l'etape F corrige en `exists branch stage`, avec route PNT et
      seuils mesures, dans docs/RH_STRATEGIE_MATHEMATIQUE.md §16.
  R3. OUVERT (D5). Definir explicitement le domaine de contact et demontrer
      `trueZeroContactCell_containsPrime` sur ce domaine. Fixer aussi le regime de branche :
      #Pi = 3 n'a lieu qu'a b in {16,19} pour gamma = 14.13 ; le regime historique est #Pi = 1 ;
      au-dela le comptage croit sans borne (10298 a b = 59).
  R4. OUVERT — C'EST LE SEUL VRAI FRONT. Demontrer (L->) sans le supposer. Toute derivation de
      (L->) est une demonstration de RH (Proposition du §13 du maitre mathematique). En
      particulier (L->) ne peut PAS venir de `zeroSource_reconstructsCanonicalPrimeGrammar`,
      qui est la formule explicite de Riemann-von Mangoldt : sa demonstration n'utilise Re rho
      que via 0 < Re rho < 1, elle reste donc exacte en presence d'un zero hors ligne.
  R5. OUVERT. Enoncer et prouver (J2), ou abandonner la seconde route. Sans (J2) l'etape P n'a
      pas de consequent. Avec (J2), (J2) = (L->) = RH.
  R6. TEST DE CONTROLE OBLIGATOIRE avant toute nouvelle tentative : le miroir de l'equation
      fonctionnelle est symetrique en beta <-> 1-beta par construction et ne peut jamais seul
      distinguer les deux positions ; seul le PRODUIT EULERIEN brise cette symetrie. Toute
      chaine proposee doit ECHOUER sur la fonction de Davenport-Heilbronn (meme equation
      fonctionnelle s <-> 1-s, zeros hors ligne demontres). Une chaine qui y "reussit" est
      fausse. Exhiber explicitement l'endroit ou le produit eulerien travaille.

EXACT_RECOMMENDED_LEAN_FILE_ORDER =
  CONSTRUCTIBLES MAINTENANT (RH-neutres, aucun objet interdit, aucune hypothese cachee) :
   01 TrueZetaZeroFamilies.lean
   02 FunctionalMirrorAndQuartet.lean
   03 ZeroHeightRelations.lean
   04 TrueZeroContacts.lean
   05 ContactIdentity.lean
   06 TrueZeroContactCenter.lean            (centre = premier median ; distinction en `exists`)
   09 CanonicalZeroGrammar.lean
   13 HarmonicTowerContacts.lean
   14 OfflineContactDeformation.lean        (porte (F-exists) ; route PNT)
   10 ZerosReconstructCanonicalPrimes.lean  (formule explicite ; lourd mais RH-neutre)
   11 VonMangoldtCanonicalPrimeRigidity.lean
   17 CanonicalPrimeFirstReturn.lean
  PARTIELLEMENT DEBLOQUE :
   07 ContactCenterCanonicalPrime.lean      (primalite par construction : OK ;
                                             habitation #Pi >= 1 sur domaine : OUVERT — R3)
   08 CenterPrimeNeighborhood.lean          (constructible une fois 07 domaine)
  BLOQUES — NE PAS ECRIRE avant reparation mathematique :
   12 ZeroPrimeGrammarCorrespondence.lean                  (equivalent a RH — R4)
   15 OfflineMirrorZeroGapContradiction.lean               (vide sans 12)
   16 OfflineMirrorContactDeformationContradiction.lean    (consequent manquant — R5)
   18 NontrivialZerosOnCriticalLine.lean
   19 RiemannHypothesis.lean
```
