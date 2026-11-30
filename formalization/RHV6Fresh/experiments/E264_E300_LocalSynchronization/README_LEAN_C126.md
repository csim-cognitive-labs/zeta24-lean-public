# C126 — formalisation Lean : `Terminal/LocalPrimeGapSynchronization.lean` (2026-10-14)

Module FERMÉ (43 théorèmes, 14 objets, axiomes standard `propext`, `Classical.choice`, `Quot.sound`), importé par `RHV6Fresh.lean` ;
`Terminal/DemonstrationChain.lean` n'est PAS modifié (même but `:399`, même signature). Variable `t = log x`.

## Objets
| Nom | Définition | Rôle (mission) |
|---|---|---|
| `PrimeGapInterval` (`rank`, `lower = p_n`, `upper = p_{n+1}`, `a = log p_n`, `b = log p_{n+1}`) | écart premier `I_n` | `PrimeGapInterval` |
| `countingDensity ρ t = e^{ρt}/t` | densité du canal de comptage (`x^{ρ−1}/log x`) | — |
| `countingGapTerm ρ a b = ∫_a^b e^{ρt}/t dt` | contribution locale d'un point au canal J (`= li(e^{bρ}) − li(e^{aρ})` ; `Ei` absent de Mathlib, l'intégrale est la définition) | `ZeroLocalContribution` (forme intégrale) |
| `zeroLocalContribution ρ I = −2 Re countingGapTerm ρ I.a I.b` | contribution signée regroupée avec le conjugué | `ZeroLocalContribution` |
| `smoothedLocalContribution ρ I = (−m_ρ/(ρ+1))·gapTerm ρ I.a I.b` | contribution locale du vrai zéro `ρ` au canal lissé | `ZeroLocalContribution` (canal démontré) |
| `localArithmeticTarget I = R(p_{n+1}) − R(p_n)` | incrément du reste lissé des premiers (aucun zéro dans la définition) | `LocalArithmeticTarget` |
| `localReconstructionResidual s I` | cible − somme sur une famille FINIE `s` | `LocalReconstructionResidual` |
| `realCountingDensity ρ t = −2 e^{βt} cos(Tt)/t` | densité locale réelle de l'auteur `D_j(x) = −2x^{β−1}cos(T log x)/log x` | densité locale |
| `densitySignChangeLog T k = (π/2 + kπ)/T` | logarithme de `x_{j,k} = exp((π/2 + kπ)/T_j)` | changements de signe |
| `LocalOnScale z` | `‖e^{ρt}‖ = e^{t/2}` pour tout `t > 0` | lecture ON des contributions locales |

`LocalBackgroundContribution` n'est pas un objet séparé : le fond est déjà retranché dans `smoothedRemainder` (définition
`smoothedVonMangoldtSum − smoothedZeroBackground`) ; la cible locale est l'incrément du reste, fond compris.

## Théorèmes (tous sans hypothèse sur la position radiale, sauf mention)
Faits indépendants de RH :
- `one_lt_lower`, `one_lt_upper`, `lower_lt_upper`, `a_pos`, `a_lt_b` : `1 < p_n < p_{n+1}`, `0 < a < b` ;
- `countingDensity_continuousOn`, `countingDensity_intervalIntegrable`, `countingDensity_norm` (`‖e^{ρt}/t‖ = e^{βt}/t`) ;
- `countingGapTerm_add` : **télescopage** `C[a,b] + C[b,c] = C[a,c]` (aucune compensation entre écarts n'est masquée) ;
- `countingGapTerm_norm_le` : **enveloppe** `‖C[a,b]‖ ≤ (b−a) e^{βb}/a` (`0 ≤ β`) ;
- `countingGapTerm_hasDerivAt` : **dérivée exacte** `∂_b C[a,b] = e^{ρb}/b` ;
- `marginal_contribution_re` : `Re(e^{ρt}/t) = e^{βt} cos(Tt)/t` : le **signe marginal** à une borne est celui du cosinus de la phase
  `T·log p`, pour toute `β` (relation exacte contacts/phase/contribution : E270) ;
- `mirror_pair_density`, `countingGapTerm_mirror_pair` : **facteur hyperbolique** `e^{(ρ₀−d)t} + e^{(ρ₀+d)t} − 2e^{ρ₀t} = 2(cosh(dt)−1)e^{ρ₀t}`
  et `C_{ρ₀−d} + C_{ρ₀+d} − 2C_{ρ₀} = ∫_a^b 2(cosh(dt)−1)e^{ρ₀t}/t dt` (E268) ;
- `realCountingDensity_eq`, **`zeroLocalContribution_eq_real_integral`** : **formule exacte de l'auteur**
  `C_ρ(a,b) = −2∫_a^b e^{βt}cos(Tt)/t dt` (= `−2∫ x^{β−1}cos(T log x)/log x dx`) ; `partialContribution_hasDerivAt` : la contribution
  partielle `C_ρ(p_n, x)` a pour dérivée la densité `D_ρ(x)` ;
- **`realCountingDensity_eq_zero_iff`** : `D_ρ(t) = 0 ⟺ ∃k, t = (π/2 + kπ)/T` (points `x_{j,k}`, hauteur seule) ;
  `densitySignChange_beta_independent` : communs à `ρ₀`, `ρ₀ ± d` ; **`contact_vs_densitySignChange`** : contact de phase `C_k`
  et zéro de densité `x_k` diffèrent de `log(C_k/x_k) = −arctan(β/T)/T` (trois familles distinctes : `C_k`, `x_k`, croisements de li) ;
- `smoothedLocalContribution_eq`, `smoothedLocalContribution_summable` : contribution = incrément du terme de résidu, famille sommable ;
- **`localSynchronization`** (C126, canal lissé) : `localArithmeticTarget I = Σ'_ρ smoothedLocalContribution ρ I` pour CHAQUE écart,
  somme sur TOUS les vrais zéros (réécriture de `prime_gap_synchronization`) ;
- **`localResidual_eq_tail`**, `localResidual_eq_zero_iff` : le résidu d'une troncature finie EST la queue infinie (jamais une
  contradiction) ; `finite_truncation_tautology` : un résidu défini par différence rend toute décomposition finie vraie (aucun contenu) ;
- `smoothedLocalContribution_finset_sum` (linéarité), `localArithmeticTarget_window` (télescopage de la cible sur une fenêtre) ;
- `exp_eq_on_ray_imp_eq`, **`local_contribution_rigidity`** : deux points de mêmes contributions locales sur tous les écarts
  `[a,b]`, `b > a`, sont égaux (identifiabilité d'un point isolé, E269) ; `gapTerm_rigidity` (canal lissé) ;
- **`rigidity_identifies_any_radial`** : la rigidité identifie `1/4 + iT` aussi sûrement que `1/2 + iT` : identifier n'est pas contraindre ;
- **Sensibilité radiale (audit prioritaire de l'auteur)** : `countingDensity_radial_hasDerivAt` (`∂_β[e^{(β+iT)t}/t] = e^{(β+iT)t}`),
  **`countingGapTerm_radial_hasDerivAt`** (`∂_β C_{β,T}(a,b) = ∫_a^b e^{(β+iT)t}dt`, dérivation sous l'intégrale),
  **`zeroLocalContribution_radial_derivative`** (forme fermée de l'auteur `−2Re[(e^{bρ} − e^{aρ})/ρ]`, soit `−2Re[(b^ρ − a^ρ)/ρ]`),
  `radial_sensitivity_density_ne_zero` (non identiquement nulle), `exists_cos_ne_zero_in_Ioo`, **`density_radial_injective`**
  (théorème A : même densité individuelle sur `]u,v[` à `T` fixé ⟹ `β₁ = β₂`), **`radial_inversion_two_points`** (inversion exacte
  de `β` depuis deux valeurs de la densité, variable `t = log x`) ;
- `c126_holds_any_radial` : sur tout passage, synchronisation locale + rigidité du membre atteint, sans mention de sa partie réelle.

Rapport au but `:399` :
- `localOnScale_iff` : lecture ON des contributions locales ⟺ `β = 1/2` (CARACTÉRISATION) ;
- `localOnScale_closes` : départ ON + lecture ON de l'arrivée ⟹ `radialFactor = 1` (c'est le but écrit sur les contributions) ;
- `local_on_law_iff_riemannHypothesis` : la loi quantifiée sur les passages d'historique ON ⟺ RH sous l'ancre.

## Audit prioritaire « la contribution locale n'est pas aveugle à β » (réponse point par point)
1. Théorèmes qui ÉLIMINENT `β` : `realCountingDensity_eq_zero_iff`, `densitySignChange_beta_independent` (positions `x_k`,
   hauteur seule) ; `contact_vs_densitySignChange` fait au contraire LIRE `β` par le décalage `−arctan(β/T)/T`. Aucun autre.
2. `localSynchronization`, `local_contribution_rigidity`, `countingGapTerm_add`, `countingGapTerm_norm_le` : vrais POUR TOUTE `β`,
   la dépendance est dans les termes (`e^{βt}`), elle n'est pas effacée. La formule « rigidité aveugle à β » de la première version
   désignait « la rigidité identifie n'importe quelle β » ; le théorème est renommé `rigidity_identifies_any_radial`.
3. Sensibilité radiale formalisée : `countingGapTerm_radial_hasDerivAt`, `zeroLocalContribution_radial_derivative`.
4. Injectivité en `β` de la densité sur un intervalle ouvert à `T` fixé : `density_radial_injective` (théorème A).
5. Inversion à deux points : `radial_inversion_two_points` (variable `t = log x` : `x^{β−1}dx = e^{βt}dt`, exposant `β`).
6. Mesure numérique sur les 300 zéros : campagne E274 / E274bis (forme fermée contre différences finies, fraction d'annulations
   oscillatoires, inversion avec bruit) : voir `README_E268_E288.md`.
7. Liaison identifiabilité individuelle ⟹ conservation au passage (théorème B) : NON trouvée ; l'unicité spectrale compilée
   (`recovers_member`) identifie déjà chaque `β` individuel depuis la somme totale de la famille authentique, et aucune des
   identités locales ne fixe sa valeur ; la forme qui le ferait est `LocalOnScale` de l'arrivée (⟺ but, ⟺ RH quantifié).
   Contre-exemple des maillons démontrés : tout point `β ≠ 1/2` satisfait synchronisation, sensibilité, injectivité et inversion.

## Chaîne candidate de la mission
```
Progression verticale (acquise : engaged_regime_kept, VerticalPassage)
  ⟹ contributions individuelles locales          : DÉMONTRÉ pour toute β  (countingGapTerm, smoothedLocalContribution)
  ⟹ synchronisation exacte sur chaque écart       : DÉMONTRÉ pour toute β  (localSynchronization, localResidual_eq_tail)
  ⟹ rigidité des contributions                    : DÉMONTRÉ pour toute β  (local_contribution_rigidity, rigidity_identifies_any_radial)
  ⟹ β_suivant = 1/2                               : NON DÉMONTRÉ ; forme fermante = LocalOnScale ⟺ β = 1/2 ⟺ (quantifiée) RH
```
La quatrième implication n'est pas déclarée : elle est écrite (`localOnScale_closes`) et montrée équivalente au but et à RH.
Contre-modèle des trois premiers maillons avec un zéro OFF : tout point `β ≠ 1/2` les satisfait (`rigidity_identifies_any_radial`,
`c126_holds_any_radial` ; monde témoin `W_δ` : loi locale avec ses poids, E284) ; l'hypothèse analytique authentique manquante est la
lecture ON de l'arrivée elle-même (ou toute forme équivalente : bande sans zéro, borne `√x`, `ΔD = 0`).

## Sonde hors build et contrôle TDD
`ProbeE264_LocalSync.lean` (hypothèses exactes de `radial_conservation_anchored`) : synchronisation locale, queue, rigidité,
facteur hyperbolique, lecture ON, équivalence avec RH en contexte ; but inchangé `⊢ radialFactor ⟨p.zLaterMember, hL⟩ = 1`
(`ProbeE264_LocalSync.out.txt`, une erreur volontaire). Contrôle `probe_ProbeE264_control` : `LocalOnScale` en hypothèse ferme
le corps (caractérisation, pas une preuve).

## Critères de qualité
`lake build RHV6Fresh` : EXIT=1, une erreur, `DemonstrationChain.lean:399` (le but ouvert, inchangé) ; `SORRY=0`, `ADMIT=0` ; aucun axiome
ajouté (`#print axioms` sur quinze théorèmes du module : standard) ; aucune définition renforcée ; aucune prémisse ⟺ RH posée ;
`RH_FOUND=FALSE`.
