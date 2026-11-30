# Exécution Astra → Luna : résultats causaux

Date : 23 octobre 2026. Branche : `main`. Base contrôlée : `b34b909a4346c4202ebe3e5714e86b6cb22dd1a1` (`origin/main` identique au début de l'exécution). Aucun changement distant n'était à intégrer. Les modifications locales de la matrice et les deux TDD présents au démarrage ont été préservés et audités.

## Verdict

Cette exécution produit un raccord Lean nouveau entre le signal arithmétique complet et les coefficients spectraux : dans toute représentation admissible, le support des poids non nuls est exactement l'ensemble des zéros non triviaux, et le coefficient porté à chaque point est le résidu fixé par sa multiplicité. La compilation locale ne dépend que de `propext`, `Classical.choice` et `Quot.sound`.

Cela élimine la liberté de choisir des amplitudes ou phases complexes arbitraires à support spectral fixé, ainsi que celle d'ajouter un point actif qui ne soit pas un zéro. Cela ne choisit pas une partie réelle parmi les zéros, ne détermine pas un zéro suivant depuis un écart premier et ne conserve pas le lieu ON par passage.

Les identités divisorielles donnent une décomposition exacte en partie entière et résidu fractionnaire, avec un résidu compris entre zéro et la masse de von Mangoldt correspondante. Cette borne reste du même ordre que la masse arithmétique totale disponible; elle ne fournit aucun gain démontré sur la masse commune centrée. Aucun exposant du reste ni aucune prémisse du but terminal n'a été amélioré.

## 1. Représentation complète : amplitudes et phase à point fixé

La signature source est `PrimeSignalRepresentation` dans `Terminal/GeneratedFrequency.lean`. Une famille `Rep` donne des points distincts, des poids, la convergence et la reproduction exacte de `smoothedRemainder x` pour tout réel `x>1`. La conversion `Rep.toSpectral` permet d'appliquer `SpectralRepresentation.fibre_balance`, `contains_member` et `no_intruder` de `Terminal/SpectralUniqueness.lean`.

Le nouveau théorème `AstraPrimeWeights.active_support_iff_zero (Rep) (i)` dans `experiments/TDD_AstraPrimeWeights.lean` établit :

```lean
Rep.weight i ≠ 0 ↔ IsNontrivialZetaZero (Rep.point i)
```

Le lemme associé `nonzero_weight_is_exact_zero_residue` retrouve explicitement un indice `ρ : ExplicitIndex` tel que le point soit `ρ` et le poids soit `−zetaZeroMultiplicity ρ`. La preuve compose la balance des fibres avec l'injectivité des points et l'absence d'intrus; elle n'ajoute aucune hypothèse de localisation.

La conséquence causale précise est une rigidité des coefficients du signal complet : à point spectral fixé, le coefficient n'est plus un paramètre complexe libre. Comme la multiplicité est un entier strictement positif, le coefficient est un réel négatif non nul; son module et sa phase sont fixés ensemble par la même donnée. Ce n'est pas deux causes indépendantes. Les points de poids nul peuvent rester dans l'indexation, mais ils ne constituent pas du support actif.

La limite logique est tout aussi précise : la conclusion dit quels points portent les coefficients dans toute représentation de la fonction complète, mais elle ne déduit pas `Re (Rep.point i)=1/2` depuis la grammaire des écarts. L'unicité globale de la représentation n'est pas une loi locale du successeur.

## 2. Identités de diviseurs et terme commun

`experiments/TDD_AstraDivisorMass.lean` compile les énoncés suivants :

* `mangoldt_divisor_mass`: pour tout entier `n`, la somme de `Λ d` sur les diviseurs de `n` vaut `log n`;
* `quotient_mass_exact`: chaque terme `Λ(d)·(N/d)` se décompose exactement en partie `Λ(d)·floor(N/d)` et partie fractionnaire `Λ(d)·fract(N/d)`;
* `quotient_mass_floor_plus_exact_fraction`: la même décomposition après sommation finie;
* `quotient_fraction_mass_bounds`: le résidu fractionnaire total est non négatif et majoré par `Σ_{d≤N} Λ(d)`.

La positivité de `Λ` justifie chaque inégalité. Le résidu conserve toute l'information de reste des quotients; il n'a pas été annulé ni remplacé par une approximation.

Cette tentative supprime la possibilité d'un résidu quotient de signe arbitraire et établit une borne exacte par la masse de von Mangoldt. Elle ne contrôle pas `primeMass(N)−N²/2`: le raccord avec cette masse triangulaire exige encore la somme des identités de diviseurs sur `k≤N`, le réarrangement exact en `floor(N/d)`, puis une estimation du résidu après centrage. Aucune annulation de Möbius ou borne critique ne découle de la seule positivité. L'inversion `Λ(n)=Σ_{d|n} μ(d) log(n/d)` n'a pas livré ici de majoration nouvelle; la valeur absolue terme à terme perd précisément les compensations qu'il faudrait estimer.

Les équations de différences finies du défaut intégré ne sont pas nouvelles dans cette livraison : `PrimeCellError.goalError_succ`, `goalError_eq_sum`, `goalError_sub_eq_sum` et la décomposition premiers / puissances / bord sont déjà dans la bibliothèque. Elles donnent une identité de dérivée discrète, pas une borne de son accumulation.

## 3. Transformée exacte : signes et domaines

Pour `Re(s)>1`, posons `D(s)=Σ_{n≥1} Λ(n)n^(−s)=−ζ'(s)/ζ(s)`, `ψ(x)=Σ_{n≤x}Λ(n)`, `Rψ(x)=ψ(x)−x`, `A(x)=Σ_{n<x}Λ(n)(x−n)=∫₁ˣψ(t)dt` et `E(x)=A(x)−x²/2`. L'intégration par parties donne

```text
D(s) = s ∫₁∞ ψ(x) x^(−s−1) dx,
D(s) − s/(s−1) = s ∫₁∞ Rψ(x) x^(−s−1) dx.
```

En échangeant somme et intégrale dans le demi-plan de convergence absolue, le noyau vaut

```text
∫ₙ∞ (x−n) x^(−s−2) dx = n^(−s)/(s(s+1)).
```

Ainsi

```text
∫₁∞ E(x) x^(−s−2) dx = D(s)/(s(s+1)) − 1/(2(s−1)).
```

Le terme soustrait a le signe négatif et `E(1)=−1/2`. Une borne `E(x)=O(x^(1+α))` assure la convergence absolue de cette dernière intégrale pour `Re(s)>α`; la domination uniforme sur les compacts de ce demi-plan justifie l'holomorphie. La formule de noyau et les signes sont vérifiés par intégration directe. L'identité arithmétique établit le prolongement seulement dans le demi-plan où sa convergence est démontrée. Postuler l'holomorphie de `D(s)−s/(s−1)` au-delà des pôles OFF serait déjà le verrou, et n'est pas compté comme cause.

À un zéro `ρ` de multiplicité `m`, `−ζ'/ζ` a résidu `−m`. Dans le signal intégré, le facteur de transfert change ce coefficient en `−m/(ρ(ρ+1))`, conformément au noyau lissé Lean. La phase dépend donc du canal choisi; la preuve de poids Lean porte sur le canal réellement compilé et ne transpose pas implicitement le coefficient du canal non lissé.

## 4. Contre-modèles symboliques et suffisance

Les contre-modèles ci-dessous testent la suffisance des hypothèses abstraites, pas l'arithmétique authentique des premiers.

**Canal commun.** Pour une suite abstraite de poids `b(n)=c>0`, la masse triangulaire est `A_b(N)=cN(N−1)/2`, donc le défaut centré `E_b(N)=A_b(N)−N²/2=(c−1)N²/2−cN/2` vérifie `Δ²E_b=c−1`. Un mot d'états binaires peut en même temps alterner et garder son bilan signé borné. Ainsi positivité, seconde différence de forme locale et oscillation signée ne bornent pas le terme commun. Ce modèle ne satisfait pas les identités de diviseurs de `Λ`; la propriété multiplicative reste une donnée non exploitée, pas un résultat déjà suffisant.

**Incidences.** `experiments/TDD_AstraIncidenceFreedom.lean` formalise que pour tout `r>0` et `M≥0`, il existe `T>0` tel que `rT/π=M+1`. L'équation de portée seule permet donc toute incidence positive et ne borne pas `T`. Ce contre-modèle algébrique élimine exactement toute déduction de budget à partir de `r` sans une donnée arithmétique indépendante qui fixe le nombre de cellules.

**Sauts de succession.** Pour toute suite positive prescrite `b_n`, la récurrence abstraite `T_{n+1}=T_n+b_n+1` est strictement croissante avec un saut supérieur à `b_n`. L'ordre et la cofinalité ne donnent aucune borne supérieure uniforme sur les accroissements.

**Phase.** Les mêmes différences de contacts `v` restent invariantes sous le changement de coordonnées `(u,j) ↦ (u+kv,j−k)` quand l'indexation est translatée avec elles. La convention de branche peut éliminer certaines représentations reindexées, mais aucune donnée arithmétique indépendante ne fixe ici l'origine de phase. Les contacts calculés depuis un zéro ne sont pas des contacts reconstruits depuis les premiers.

## 5. Conséquence sur la conservation ON et le but terminal

Les résultats nouveaux sur les poids ne fournissent aucune relation entre l'admissibilité du passage authentique et celle de son reflet. Les diviseurs et le résidu de quotient ne donnent pas de contrainte indépendante sur la phase ou la position radiale. Par conséquent :

* prémisses du but terminal éliminées : **0**;
* nouvelle preuve de `J_E=0 → J_L=0` : **aucune**;
* meilleure borne indépendante sur le reste : inchangée, exposant `1`;
* dernière obligation arithmétique concrète pour la route exponentielle : démontrer depuis `Λ` et ses identités multiplicatives, uniformément pour tout `N≥2`, une borne `|primeMass(N)−N²/2| ≤ C_ε N^(3/2+ε)` (ou un résultat plus fort) sans supposer RH. `remainder_growth_of_blocks` la transporterait ensuite au reste lissé. La route de propagation ON aurait besoin, séparément, d'une loi arithmétique exhaustive de conservation du lieu nul.

Le build réel `lake build RHV6Fresh` retourne le code 1. Il s'arrête sur le but historique `authentic_engaged_cascade_forbids_insertion` dans `Terminal/DemonstrationChain.lean:854:39`. Le contexte suppose une arrivée basse hors ligne, une histoire antérieure ON et un passage horizontal gelé; le but est `False`, mais aucune contrainte indépendante sur le raccord ou la masse commune n'en découle dans le contexte Lean courant. Le build déclare également `RHV6Fresh.riemannHypothesis_terminal` et `mirror_domination_premise_iff_riemannHypothesis` dépendants de `sorryAx`; ils ne sont pas des preuves certifiées.

## 6. Compilation, axiomes et journaux

Depuis `formalization/RHV6Fresh` :

| Commande | Code | Axiomes des résultats ciblés |
|---|---:|---|
| `lake env lean experiments/TDD_AstraPrimeWeights.lean` | 0 | `propext`, `Classical.choice`, `Quot.sound`; aucun `sorryAx` |
| `lake env lean experiments/TDD_AstraDivisorMass.lean` | 0 | `propext`, `Classical.choice`, `Quot.sound`; aucun `sorryAx` |
| `lake env lean experiments/TDD_AstraIncidenceFreedom.lean` | 0 | `propext`, `Classical.choice`, `Quot.sound`; aucun `sorryAx` |
| `lake build RHV6Fresh` | 1 | but non résolu à 854:39; les deux résultats terminaux ci-dessus portent `sorryAx` |

Les résultats Lean ne sont pas encore importés depuis l'umbrella `RHV6Fresh.lean`; ils restent des TDD compilés individuellement. Le journal global compressé, son code retour et son extrait filtré sont conservés sous `experiments/root_cause_validation/astra_luna_full_build.log.gz`, `astra_luna_full_build.exit` et `astra_luna_build_summary.log`.

## 7. État causal corrigé

* **Démontré depuis le signal arithmétique complet :** support actif et résidus à multiplicité fixés, à représentation admissible complète donnée.
* **Démontré arithmétiquement mais sans sélection spectrale :** identité de diviseurs, décomposition quotient entier/fractionnaire et positivité du terme fractionnaire.
* **Mécanisme partiel :** oscillation des transitions croisées, contrôles G1–G3, nécessité globale de fréquences non bornées, rigidité conditionnelle contre l'effacement spectral d'un OFF.
* **Toujours ouvert :** contrôle du canal commun centré; sélection locale de fréquence, phase ou partie réelle; conservation `J_E=0 → J_L=0`; but terminal sans `sorryAx`.

Aucun résultat de RH n'est revendiqué par cette itération.
