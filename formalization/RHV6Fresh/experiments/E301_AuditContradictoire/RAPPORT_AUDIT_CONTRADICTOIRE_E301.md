> **Note de tête (2026-10-30, décision de l'auteur).** Les conclusions de cet audit sont déclarées FAUSSES par l'auteur. Le dossier est conservé tel quel (rien n'est retiré). Ce que la bibliothèque compilée établit au contraire, sur le porteur OFF authentique et au point de rencontre de son écart (amplitude OFF sous la ligne, miroir au-dessus, paire en excès, trois signaux distincts, raccords fixés), est dans `RHV6Fresh/Terminal/OffCarrier.lean` (section 5bis) et au §19.9 de `RHV6final_STRATEGIE_SEMANTIQUE.md`.

# E301 — Audit contradictoire de RHV6Fresh : la synchronisation locale peut-elle contraindre la première arrivée hors ligne ?

Date : 2026-10-14. Base : `5f83016d`. But audité : `DemonstrationChain.lean:399`, `radial_conservation_anchored`,
`⊢ radialFactor ⟨p.zLaterMember, hL⟩ = 1` sous `hBelow`, `hLowFiber` (signature 643740d74406, inchangée).
Aucune définition, aucun énoncé existant, aucune hypothèse du but n'est modifié. Aucune hypothèse `LocalOnScale`,
`AmplitudeStableSync` ou égalité de normes n'est ajoutée.

Livrables du dossier :

| Fichier | Contenu |
|---|---|
| `../../RHV6Fresh/Terminal/SynchronizationAudit.lean` | 8 théorèmes, 1 objet, dans le build, axiomes standard (A, B) |
| `DepGraph.lean`, `dep_graph.tsv` | méta-programme Lean hors build : type et dépendances de PREUVE transitives de 336 théorèmes |
| `ChainSync.lean`, `ChainSync.out.txt` | chaîne de dépendances de `localSynchronization` et `localResidual_eq_tail` |
| `extract_rigidities.py`, `classify.py`, `graph_report.py`, `fig_graph.py` | inventaire R1–R136 + C126, classement, graphe |
| `rigidity_classes.csv`, `theorem_classes.json`, `graph_summary.json`, `rigidity_graph.dot` | résultats (C) |
| `ProbeE301_Goal399.lean`, `ProbeE301_Goal399.out.txt` | cinq sondes du but, hors build (E) |
| `e301_audit_numerique.py`, `e301_metrics.json` | trois expériences numériques séparées (F) |
| `figures/E301_graphe_rigidites.png`, `figures/E301_F2_F3.png` | figures |

## A. La synchronisation locale

**Définitions Lean complètes** (`Terminal/LocalPrimeGapSynchronization.lean`) :

```lean
noncomputable def smoothedLocalContribution (ρ : ExplicitIndex) (I : PrimeGapInterval) : ℂ :=
  (-(zetaZeroMultiplicity (ρ : ℂ) : ℂ) / ((ρ : ℂ) + 1)) * gapTerm ρ I.a I.b          -- :254
noncomputable def localArithmeticTarget (I : PrimeGapInterval) : ℂ :=
  smoothedRemainder I.upper - smoothedRemainder I.lower                                -- :258 (premiers seuls)
noncomputable def localReconstructionResidual (s : Finset ExplicitIndex) (I : PrimeGapInterval) : ℂ :=
  localArithmeticTarget I - ∑ ρ ∈ s, smoothedLocalContribution ρ I                    -- :262 (par soustraction)
theorem localSynchronization (I : PrimeGapInterval) :
    localArithmeticTarget I = ∑' ρ : ExplicitIndex, smoothedLocalContribution ρ I :=
  prime_gap_synchronization I.rank                                                     -- :281
```

**Chaîne des dépendances (lue sur les termes de preuve, `ChainSync.out.txt`)** :
`localSynchronization` → `prime_gap_synchronization` → `smoothed_gap_synchronization` →
{`smoothedRemainder_eq_tsum_residueTerm`, `nontrivial_zero_residue_series_summable`, `residueTerm_gap_eq`} →
`channel_eq_arithmetic` (formule explicite lissée de rhv3_lean). Fermeture : 301 théorèmes RHV6Fresh/RHV3Lean, aucun
ne mentionne `RiemannHypothesis`.

**Réponse.** (1) `localSynchronization` n'est PAS une contrainte indépendante sur le prochain zéro. (2) C'est une
identité démontrée pour la collection des VRAIS zéros (`ExplicitIndex`), automatiquement satisfaite quelle que soit leur
position radiale. Démonstration compilée : `gap_synchronization_any_family` (la synchronisation par écart vaut pour TOUTE
famille `Σ c_i x^{r_i}`, c'est la linéarité de la somme) et `localSynchronization_from_explicit_formula` (la seule entrée
propre à ζ est la formule explicite lissée aux deux bornes). Sa cible, elle, est arithmétique (aucun zéro dans
`smoothedRemainder`) : l'identité n'est pas une tautologie, mais elle relie la cible à la famille authentique, et la famille
authentique est la seule qui la satisfait (unicité spectrale) ; elle ne dit rien de plus sur `β`.

## B. La queue

`localReconstructionResidual` est **défini par soustraction** (`:262`). `localResidual_eq_tail` (`:287`) n'ajoute aucune
contrainte : il découle de `localSynchronization` et du seul fait générique « cible − somme finie = somme du complément »
(`residual_eq_tail_any_family`, `localResidual_eq_tail_of_sync`, compilés). Sans `localSynchronization`, une décomposition
à résidu par différence est une tautologie (`finite_truncation_tautology`, déjà compilé).

**Borne analytique recherchée** (uniforme en l'écart, indépendante du zéro testé, sans RH) — **démontrée** :
`localHeightResidual_bound` : après retrait de tous les zéros de hauteur `≤ H`,
`‖résidu_H(I_n)‖ ≤ budget(H)·(p_n + p_{n+1})`, constante `budget(H) = Σ_{|Im ρ|>H} m_ρ/|ρ(ρ+1)|` indépendante de l'écart et
de toute position radiale (preuve par `Re ρ ≤ 1` seulement ; `localHeightResidual_eq_tail_increment` l'identifie à
l'incrément de la queue). **Elle n'est pas discriminante** : `tail_bound_any_family` (même borne pour toute famille de
partie réelle `≤ 1`) et `tail_bound_admits_offline_point` (un point de partie réelle `1/4` la satisfait). Une borne
d'exposant `θ < 1 − β_l` uniforme en l'écart serait une bande sans zéro (`prime_blocks_iff_zero_free`, `RemovalExponent`,
déjà compilés) : de nature RH ; la meilleure borne inconditionnelle connue (région sans zéro de la Vallée Poussin) ne
donne aucun exposant `< 1`.

## C. Les 136 rigidités et C126

Méthode : `DepGraph.lean` lit, pour 336 théorèmes porteurs (R1–R136, C126, faits du contexte de `:399`), leur TYPE compilé
et leurs dépendances de PREUVE transitives ; `classify.py` classe chaque théorème d'après son type (règles écrites en tête
du script, 51 reclassements manuels justifiés un à un dans `OVERRIDE`).

| Classe (théorèmes) | Nombre | Exemples |
|---|---|---|
| identité universelle (vraie pour toute position radiale) | 217 | `localSynchronization`, `gap_signature_constraint_vacuous`, registre, grammaire |
| identifiabilité (retrouve `(β, T)`, ne l'impose pas) | 19 | `local_contribution_rigidity`, `recovers_member`, `inversion_radial`, `replacement_not_reconstruct` |
| caractérisation de `β = 1/2` d'un membre | 19 | `radialFactor_eq_one_iff`, `localOnScale_iff`, `mirror_annulled_iff_onLine`, `prime_blocks_iff_zero_free` |
| caractérisation ⟺ RH | 15 | `local_on_law_iff_riemannHypothesis`, `noRegimeChange_iff_riemannHypothesis`, `riemannHypothesis_iff_remainder_sqrt_growth` |
| conditionnel / fermeture conditionnelle | 19 | `localOnScale_closes`, `amplitudeStableSync_closes`, `junction_vertical_vertical`, `riemannHypothesis_of_counting` |
| contrainte indépendante (propre à ζ, sans RH) | 20 | bande, `Re ρ ≤ 1`, symétries de multiplicité, `N = N₀ + 2W`, arrivée `≤ 1/2`, côté haut exclu, queue d'exposant 1 |
| contre-modèle | 6 | `regimeWitness_*`, `engagedBreakWorld_line_then_twins`, `shiftedCompleted_one_sub`, `reducedContactSystem_not_identifying` |
| définitions, conséquence de RH | 21 | |

Par rigidité (classe majoritaire, `rigidity_classes.csv`) : 97 identités, 7 identifiabilités, 7 caractérisations de
`β = 1/2`, 2 caractérisations ⟺ RH, 3 conditionnels, 7 contraintes indépendantes (R2, R4, R5, R46, R88, R89 et le contexte
de `:399`), 1 contre-modèle, 1 définition, 13 sans aucun théorème (observations ou certificats externes). C126 : identité
universelle (11 théorèmes), identifiabilité (4), une caractérisation, une équivalence avec RH.

**Aucune des 20 contraintes indépendantes n'exclut `hLowFiber`** : leur conjonction, instanciée à l'arrivée, est
satisfaite par `β_l = 1/4` (`probe_consistency`, fermé).

**Doublons logiques** : R32 ≡ R50 (mêmes porteurs `towerRaccordOf`, `towerRaccord_eq`) ; R83 ≡ R93 (même porteur
`off_pair_density_exceeds_line`) ; R34 et R37 partagent `primeGap_eq_magnitude_class` ; 18 théorèmes portés par plusieurs
rigidités. **Cycles** : au niveau des théorèmes, Lean garantit un graphe sans cycle ; les quatre composantes cycliques au
niveau des rigidités (tailles 23, 3, 2, 2) viennent du regroupement de théorèmes de couches différentes sous un même
numéro, pas d'une preuve circulaire. **Circularité logique réelle** : les 15 équivalences avec RH sont deux à deux
équivalentes ; passer de l'une à l'autre sans entrée indépendante est circulaire. **Hypothèses qui contiennent la
conclusion** : `localOnScale_closes` (`LocalOnScale` ⟺ `β = 1/2`), `amplitudeStableSync_closes` (⟺ `β_l = β_e`),
`junction_vertical_vertical` dans la chaîne (« le passage suivant monte » ⟺ arrivée ON, `no_translation_iff_next_winds`),
`riemannHypothesis_of_first_field`, `riemannHypothesis_of_same_exponent`, `inside_field_forces_line`. Les quatre
contraintes qui utilisent `radial_le_of_remainder_growth` (`financing_ledger`, `remainderExponent_mem_bracket`, …)
l'instancient avec la borne démontrée d'exposant 1 : pas de circularité.

## D. Définitions et modèles réduits

Définitions vérifiées contre leur énoncé : `VerticalPassage` (hauteur strictement croissante, rien sur `β`) ;
`TZeroPassage` (deux membres consécutifs dans l'ordre « hauteur, puis partie réelle » : l'arrivée sur une fibre mixte est
son membre de plus petite partie réelle, d'où `hBelow` pour toute première arrivée hors ligne) ; `radialFactor`
(`exp((phase − phase de ligne)/T)`, `= 1` ⟺ `β = 1/2`) ; `lowFiberCount` (multiplicités des membres de partie réelle
`< 1/2` à la hauteur `T`) ; `localArithmeticTarget` (premiers seuls). **Écarts sémantiques** : voir G (E1–E3).

| Modèle réduit | Conserve de ζ | Omet | Statut |
|---|---|---|---|
| `regimeWitness` (polynôme) | `f(1−s) = f(s)`, conjugaison, réalité sur la ligne | produit eulérien, série de Dirichlet, formule explicite, infinité de zéros, ordre 1, `N(T)` | contre-modèle d'une loi « symétries ⟹ régime gardé » |
| `shiftedCompleted δ` (`W_δ`) | équation fonctionnelle, produit eulérien, ordre 1, infinité de zéros, formule explicite à poids `Λ(n)(n^δ+n^{−δ})` | taille exacte des poids `Λ(n)`, pôle simple en 1, `N(T)` (doublé) | contre-modèle de toute loi qui ne lit pas la taille exacte des poids |
| `engagedBreakWorld` | zéros de ζ plus des translatés, produit eulérien à poids modifiés | équation fonctionnelle de ζ, consécutivité non compilée | contre-modèle de lectures locales |
| `ReducedContactSystem` | inégalités de phase et de contacts en `(β, T)` | toute la fonction | contre-modèle de la grammaire des contacts |

Ce sont des contre-modèles de LOIS candidates (une loi qui y est vraie ne peut pas impliquer `β = 1/2`), jamais des
contre-exemples à RH.

## E. Le but `:399`

Sondes hors build (`ProbeE301_Goal399.lean`, `lake env lean`, 5 erreurs `unsolved goals` volontaires, 1 contrôle fermé).
Conséquence la plus forte de chaque route, sous `hBelow` et `hLowFiber`, sans RH :

| Route | Conséquence démontrée | Contradiction avec `hLowFiber` ? |
|---|---|---|
| comptage | `N(T_e) + 2 ≤ N(T_l)` (fibre `≥ 2`) | non : aucune borne supérieure de `N(T_l) − N(T_e)` hors des boîtes certifiées (15, 22, 28) |
| symétrie | miroir de même hauteur, `1/2 < 1 − β_l` | non |
| produit eulérien | `ζ ≠ 0` sur `Re ≥ 1` (Mathlib) au miroir : `β_l > 0` | non |
| formule explicite | synchronisation sur chaque écart, queue `≤ budget(T_e)(p_n + p_{n+1})` | non : la paire OFF y est admise (`tail_bound_admits_offline_point`) |
| progression | `β_l ≤ 1/2`, arrivée minimale de sa fibre, trois sondes équivalentes | non |
| conjonction | `0 < β < 1/2`, `1/2 < 1 − β < 1`, `max(β, 1 − β) ≤ 1` | satisfaite par `β = 1/4` (`probe_consistency`) |

Une implication indépendante de RH vers la contradiction exigerait l'une de : borne de `N(T_l) − N(T_e)` à la hauteur
d'arrivée (certificat local, jamais uniforme) ; borne de la queue d'exposant `< 1 − β_l` (bande sans zéro) ; lecture de
`N₀` indépendante de la position des zéros. Aucune n'est démontrée ; les deux dernières sont de nature RH.

## F. Audit numérique (canal lissé, celui de `localSynchronization`)

| Expérience | Résultat | Discriminante ? |
|---|---|---|
| F1 contributions authentiques, 300 × 1000, reconstruction de `ΔR(I)` (premiers seuls) avec 5000 zéros | résidu médian 3,4e−5 (relatif 2,2e−3), maximum 4,6e−4 ; 1000/1000 écarts sous la borne démontrée `budget(T_5000)(p_n + p_{n+1})` | non : teste l'identité, vraie pour toute `β` |
| F2 paire OFF à la place de l'arrivée, 4999 autres contributions FIGÉES | détection (|Δ| > 3 × résidu) 73–99,6 % des écarts ; contrôles ON détectés aussi : double ON 63–98 %, ON décalé de 0,01 en hauteur 11–80 % | non : lit toute modification ; le gel des autres contributions n'est pas justifié (l'unicité spectrale garantit déjà la détection d'un remplacement) |
| F3 queue variable soumise à la borne démontrée (écart par écart et toute fenêtre télescopée) | compensation `−Δ` exigée admissible dans les 15 cas (`j` = 1, 10, 50, 150, 299 ; `d` = 0,1 ; 0,25 ; 0,4) : rapport maximal 0,073 (écart), 0,073 (fenêtre) | non sous la borne démontrée ; le deviendrait sous une borne d'exposant `< 1 − β_l` (bande sans zéro, non démontrée) |

Seule F3 a la forme d'un test discriminant ; elle ne l'est qu'avec une borne de nature RH. Aucune contradiction n'est
tirée d'une perturbation à contributions figées.

## G. Verdict : erreurs détectées

| # | Fichier : ligne | Théorème / objet | Énoncé sémantique attendu | Énoncé démontré | Contre-modèle | Correction | Conséquence pour `:399` |
|---|---|---|---|---|---|---|---|
| E1 | `LocalPrimeGapSynchronization.lean:85`, `:281` | `zeroLocalContribution`, `localSynchronization` | C126 : sur chaque écart, fond `li` + contributions de COMPTAGE + termes correctifs + queue = `ΔJ₀` | reconstruction démontrée dans le canal LISSÉ seulement ; `zeroLocalContribution` n'entre dans aucune identité de reconstruction | — | docstring d'en-tête corrigé ; formaliser la formule explicite de `J` (absente de Mathlib) ou restreindre l'énoncé au canal lissé | aucune : les deux canaux sont des identités vraies pour toute `β` |
| E2 | `:354` | `local_contribution_rigidity` | les contributions sur les ÉCARTS PREMIERS identifient le zéro | hypothèse sur un continu de bornes `∀ b > a` | — | docstring corrigé ; identifiabilité depuis les seuls écarts premiers non démontrée | aucune (identifier n'est pas contraindre) |
| E3 | `:603` | `c126_holds_any_radial` | « ce que C126 démontre » | troisième composant = `lt_trichotomy`, sans contenu | — | docstring corrigé | aucune |
| E4 | `:287` | `localResidual_eq_tail` | « le résidu de troncature exclut une modification radiale » | `localSynchronization` + fait générique sur `tsum` | toute famille sommable (`residual_eq_tail_any_family`) | requalifié identité ; borne `localHeightResidual_bound` ajoutée | aucune : la borne admet la paire OFF |
| E5 | `:558`, `:577` | `LocalOnScale`, `localOnScale_closes` | lecture locale indépendante | `LocalOnScale` ⟺ `β = 1/2` ; l'hypothèse contient la conclusion | — | classé caractérisation ; jamais hypothèse d'une fermeture | c'est le but réécrit |
| E6 | `AUDIT_CONTRAINTES_C126.md`, colonne « Dép. RH » | 126 rigidités « indépendant » | contrainte indépendante | « démontré sans RH » seulement | `β = 1/4` satisfait les 20 contraintes | note de correction ajoutée ; classement par type compilé | aucune |
| E7 | SEM §12 | R32/R50, R83/R93, R34/R37 | 136 rigidités distinctes | doublons de porteurs | — | signalé (fusion à décider par l'auteur) | aucune |
| E8 | `DemonstrationChain.lean:399` | `radial_conservation_anchored` | conservation du régime à la première arrivée | but ouvert, inchangé | `β_l = 1/4` satisfait toutes les conséquences extraites (E) | aucune implication analytique indépendante trouvée ; formes suffisantes connues de nature RH | but inchangé, signature 643740d74406 |

**Architecture corrigée** (aucune équivalence circulaire dans la route) : couche 0, faits propres à ζ sans RH (bande,
symétries, formule explicite lissée, produit eulérien sur `Re ≥ 1`, boîtes certifiées 15/22/28, ordre et arrivée
`≤ 1/2`, queue d'exposant 1) ; couche 1, identités (synchronisation, queue = complément, grammaire, contacts) ; couche 2,
identifiabilité (rigidité, inversion, unicité spectrale) ; couche 3, caractérisations du but (exclues de toute
hypothèse). La flèche manquante va de la couche 0 à `False` sous `hLowFiber` ; aucune des couches 1–3 ne la porte.

Compilateur : `lake build RHV6Fresh` EXIT=1, une erreur, `DemonstrationChain.lean:399`, même but, même signature.
