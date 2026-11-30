# E212 — Matrice de fidélité sémantique (RHV6Fresh + rhv3_lean), 2026-10-13

Lecture seule, HEAD dcc25340. Chemins relatifs à `formalization/` ; `R = rhv3_lean/RHV3Lean`, `S = RHV6Fresh/RHV6Fresh`.
Contrôles annexes : aucun `axiom`, `sorry`, `admit` dans `S` (grep, hors commentaires) ; aucune redéfinition locale de
`RiemannHypothesis` (grep `def/abbrev RiemannHypothesis` : vide dans `S` et `R`).

| # | Étape sémantique | Objet mathématique | Définition Lean (fichier:ligne) | Théorème clé | Hypothèses | Verdict |
|---|---|---|---|---|---|---|
| 1 | Les objets sont de vrais zéros de ζ | zéro de ζ dans la bande ouverte ; moitié supérieure | `R/Objects/TrueZero.lean:63,69,72,80,83` ; `S/CleanTerminal.lean:16` | `riemannHypothesis_iff_strip` ; `thm_inOpenStrip_of_mathlibHypotheses` | aucune | FIDÈLE AVEC RÉSERVE |
| 2 | La RH finale est celle de Mathlib | `∀ s, ζ s = 0 → ¬trivial → s ≠ 1 → Re s = 1/2` | Mathlib ; `S/Terminal/RiemannHypothesisDefinition.lean:20` ; `S/Terminal/DemonstrationChain.lean:1198` | `riemannHypothesis_iff_strip` (fermé) | — | FIDÈLE (objet) ; terme terminal NON établi |
| 3 | Les transitions n'excluent pas les fibres mixtes | ordre lex (hauteur, puis β), consécutivité | `R/Objects/ZeroGapGrammar.lean:89,93,149` ; `R/Objects/Passage.lean:68` ; `S/Terminal/RegimeChange.lean:46,50` | `thm_zeroMemberPrecedes_iff_height_radial_lex`, `passage_regime_dichotomy`, `exists_fiberSuccessor` | aucune | FIDÈLE AVEC RÉSERVE |
| 4 | Les multiplicités sont transportées | ordre analytique ; comptages pondérés | `R/Objects/ZetaZeroMultiplicity.lean:111` ; `S/Terminal/AnchorStructure.lean:114,139` ; `S/Terminal/CountingDeficit.lean:40,44,48` ; `S/Terminal/ArrivalFiberHypotheses.lean:27` ; `S/Terminal/OnRegimeInduction.lean:77` | `zetaZeroMultiplicity_mirrorPoint` (`CountingDeficit.lean:83`), `upperCount_eq_on_add_low_add_high` | `PIsNonTrivialZetaZero ρ` | FIDÈLE AVEC RÉSERVE |
| 5 | Conjugaison et réflexion distinctes | `ρ ↦ ρ̄` ; `ρ ↦ 1 − ρ̄` ; `ρ ↦ 1 − ρ` | `R/Objects/UpperRepresentative.lean:56` ; `R/Objects/FunctionalMirror.lean:59,106,128` ; `S/Direct/MirrorCount.lean:48` ; `R/Objects/ZetaHeightReflection.lean:79` ; `S/Foundation/ZetaReflect.lean:70` ; `S/Terminal/RegimeWindow.lean:160` | `mirrorMember_ordinate`, `mirrorMember_radial` | — | FIDÈLE AVEC RÉSERVE (noms) |
| 6 | Membres de même hauteur bien classés | clé injective `(T, β)` | `R/Objects/ZeroGapGrammar.lean:89` | `thm_zeroOrderKey_injective`, `thm_distinctZeroMembers_comparable` | — | FIDÈLE |
| 7 | L'ordre lex n'invente pas une dynamique | passage = couple consécutif d'un ensemble statique | `R/Objects/Passage.lean:68` ; `R/Objects/MemberZeroSourceOccurrence.lean:83` | `engaged_regime_kept` (`S/Terminal/RegimeTrigger.lean:123`) | `VerticalPassage p`, `β = 1/2` | FIDÈLE AVEC RÉSERVE (vocabulaire) |
| 8 | Tour définie par β et T | `x^ρ/ρ`, amplitude, contacts | `S/Terminal/ExplicitFormulaLink.lean:67` ; `S/Terminal/OnRadialRing.lean:43` ; `S/Terminal/FirstGainPremise.lean:109,165` ; `S/Terminal/TowerWinding.lean:33` | `authentic_contacts` (`S/Terminal/AuthenticPassageProfile.lean:80`) | — | FIDÈLE AVEC RÉSERVE |
| 9 | κ et m ne sont pas des données indépendantes | `κ_q(d) = 2(cosh(d log q) − 1)` ; `m = ord_ρ ζ` | `S/Terminal/PairCurvature.lean:40` ; `R/Objects/ZetaZeroMultiplicity.lean:111` ; `S/Terminal/FirstGainPremise.lean:493` | `radialCurvature_ge_sq`, `rupture_window_curvature_floor` (`S/Terminal/FiniteGrammarLayer.lean:132`) | `d` LIBRE | FIDÈLE AVEC RÉSERVE |
| 10 | Les premiers ne sont pas injectés dans le producteur analytique | occurrence = premier de rang | `S/CleanTerminal.lean:18` ; `R/Objects/MemberSensitiveMZCorrespondence.lean:82,91` ; `S/Grammar/ExpectedMinimum.lean:14` ; `R/Objects/MemberZeroSourceOccurrence.lean:116` | `occurrence_is_rank_label` (`S/Terminal/OneZeroOnePrime.lean:33`) ; `thm_memberMZOccurrence_eq_canonicalAnchor_unconditional` | — | FIDÈLE |
| 11 | Le champ collectif n'est pas remplacé par un terme isolé | reste lissé = Σ sur tous les zéros | `S/Terminal/ArithmeticReading.lean:452` ; `R/Objects/ZetaNontrivialZeroResidueSeriesP4_5.lean:20` ; `S/Terminal/RemainderRepresentation.lean:91,210` | `smoothedRemainder_eq_tsum_residueTerm` (`:77`), `channel_eq_arithmetic` (`S/Terminal/SpectralUniqueness.lean:354`), `residueTerm_eq_zeroTerm` | `1 < x` | FIDÈLE |
| 12 | Formules explicites dans leur domaine exact | lissé (x > 1, convergence absolue) / brut (non prouvé) | `R/Objects/ZetaPerronLineIdentity.lean:39` ; `R/Objects/ZetaSmoothedZeroFormulaP5.lean:30` ; `R/Objects/ZeroSourceExplicitFormulaChannel.lean:124,156` | `smoothedRemainder_eq_tsum_residueTerm` ; `PM9aMidpointIdentity` jamais prouvée ni supposée | `1 < x` | FIDÈLE AVEC RÉSERVE |
| 13 | Canal de comptage (π, li) ≠ canal ψ (Λ) | `π − li₂` ; `Λ(p) = log p` ; `−2Re li(x^ρ)` | `S/Terminal/JointParameterReading.lean:418,447` ; `S/Terminal/BackgroundModulation.lean:32,36,47` ; `S/Terminal/CountingFieldContacts.lean:60` | `countingDeficit_step` (`:455`), `primeCounting_step` (`:397`), `psi_jump_at_prime` (`:402`), `counting_pair_hasDerivAt` (`BackgroundModulation.lean:62`), `counting_modulation_eq_raw_derivative` (`:119`) | primitive locale `F` de `e^w/w` en HYPOTHÈSE | FIDÈLE AVEC RÉSERVE |

---

## Détail par point

### 1. Vrais zéros — FIDÈLE AVEC RÉSERVE
```lean
def PIsNonTrivialZetaZero (cPoint : ℂ) : Prop :=
  riemannZeta cPoint = 0 ∧ 0 < cPoint.re ∧ cPoint.re < 1          -- R/Objects/TrueZero.lean:63
def TNonTrivialZetaZero := {cPoint : ℂ // PIsNonTrivialZetaZero cPoint}   -- :69
def TUpperNonTrivialZetaZero := {zZero : TNonTrivialZetaZero // 0 < zZero.1.im}   -- :72
abbrev TrueZero := TUpperNonTrivialZetaZero                        -- S/CleanTerminal.lean:16
def rZeroHeight (zZero) : ℝ := (cZeroSupport zZero).im             -- :80
def rZeroRadialPosition (zZero) : ℝ := (cZeroSupport zZero).re     -- :83
```
- « Non trivial » est défini par la BANDE OUVERTE, pas par « ζ = 0 ∧ ¬ trivial ∧ s ≠ 1 ». La forme de Mathlib existe à part :
  `IsNontrivialZetaZero ρ := riemannZeta ρ = 0 ∧ ¬ IsTrivialZetaZero ρ ∧ ρ ≠ 1` (`R/Objects/ZetaZeroMultiplicity.lean:73`), utilisée
  par `ExplicitIndex` (`S/Terminal/HeightPacket.lean:35`) et `nontrivialZeroResidueTerm`. Les deux sont reliées par
  `thm_inOpenStrip_of_mathlibHypotheses` (zéro non trivial de Mathlib ⟹ bande ouverte) et `memberIndex`/`zeroPoint_isNontrivial`.
  Le choix de la bande est donc correct (sans perte), mais il faut ce pont : c'est la réserve.
- Aucune définition ne suppose RH : la partie réelle est un champ libre de `(0,1)`. Les théorèmes qui prennent `RiemannHypothesis` en
  hypothèse (`heightOnly_of_riemannHypothesis`, `conservation_of_riemannHypothesis`, …) sont conditionnels et nommés ainsi.
- Réserve mineure : `TZeroPassage` porte sur `TNonTrivialZetaZero` (moitié inférieure comprise) ; les théorèmes supérieurs
  réintroduisent `0 < rZeroHeight`.

### 2. RH de Mathlib — FIDÈLE (objet) ; terme final non établi
```lean
theorem riemannHypothesis_iff_strip :
    RiemannHypothesis ↔ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2   -- RiemannHypothesisDefinition.lean:20
theorem riemannHypothesis_terminal : RiemannHypothesis :=
  riemannHypothesis_of_captivity_onLine anchor_canonical_one universal_captivity_anchored  -- DemonstrationChain.lean:1198
```
`RiemannHypothesis` est le nom de Mathlib (aucune redéfinition dans `S` ni `R`, aucun `open` qui le masque). Mais
`riemannHypothesis_terminal` dépend, par `universal_captivity_anchored` → `all_upper_onLine` → `canonical_all_onLine`, de
`radial_conservation_anchored` (`:395`), qui contient le but ouvert (`:399`, build EXIT=1). Le terme est élaboré avec un but non
fermé : il est CONDITIONNEL, pas un théorème démontré. `regime_persists` (`:1203`) utilise `riemannHypothesis_terminal` : même statut.

### 3. Fibres mixtes — FIDÈLE AVEC RÉSERVE
```lean
def fnZeroOrderKey (zZero) : Lex (ℝ × ℝ) := toLex (rZeroHeight zZero, rZeroRadialPosition zZero)  -- ZeroGapGrammar.lean:89
def PZeroMemberPrecedes (zEarlier zLater) : Prop := fnZeroOrderKey zEarlier < fnZeroOrderKey zLater  -- :93
def PZeroMembersConsecutive (e l) : Prop := PZeroMemberPrecedes e l ∧ ¬ ∃ b, PZeroMemberPrecedes e b ∧ PZeroMemberPrecedes b l  -- :149
structure TZeroPassage where zEarlierMember zLaterMember hConsecutive   -- Passage.lean:68
def VerticalPassage (p) : Prop := rZeroHeight p.zEarlierMember < rZeroHeight p.zLaterMember   -- RegimeChange.lean:46
def HorizontalPassage (p) : Prop := rZeroHeight p.zEarlierMember = rZeroHeight p.zLaterMember -- RegimeChange.lean:50
```
Aucune définition n'exclut plusieurs zéros à la même hauteur : aucune injectivité de `rZeroHeight` (grep vide) ; le passage
horizontal est un régime défini, `exists_fiberSuccessor` (`S/Voyage/FiberSuccessor.lean:23`) construit un successeur de même
hauteur ; `passage_regime_dichotomy` est exhaustive. Réserves : (a) un membre est un POINT : un zéro multiple est un seul membre,
la consécutivité ne voit pas la multiplicité (elle n'est portée que par les comptages, point 4) ; (b) à l'intérieur d'une fibre
l'ordre est la convention « β croissant » : les conclusions « l'arrivée horizontale est à droite du départ » (`horizontal_regime`)
et « un membre ON atteint en montant est quitté en montant » (`engaged_regime_kept`) sont des conséquences de cette convention
(et du miroir), pas des faits sur ζ.

### 4. Multiplicités — FIDÈLE AVEC RÉSERVE
```lean
noncomputable def zetaZeroMultiplicity (ρ : ℂ) : ℕ := analyticOrderNatAt riemannZeta ρ   -- ZetaZeroMultiplicity.lean:111
noncomputable def upperCountWithMultiplicity (T) : ℕ := ∑ ρ ∈ upperWindow T, zetaZeroMultiplicity ρ  -- AnchorStructure.lean:139
noncomputable def lowFiberCount (T) : ℕ := ∑ ρ ∈ ((upperWindow T).filter (·.im = T)).filter (·.re < 1/2), zetaZeroMultiplicity ρ  -- OnRegimeInduction.lean:77
```
`upperWindow T` (`:114`) = fenêtre symétrique finie de rhv3_lean filtrée par `0 < Im`, membres caractérisés exactement
(`mem_upperWindow`, `mem_upperWindow_iff`). `onCount`/`lowCount`/`highCount` (`CountingDeficit.lean:40,44,48`) et
`fiberCountWithMultiplicity` (`ArrivalFiberHypotheses.lean:27`) sont des sommes de multiplicités sur des filtres de la même
fenêtre ; `zetaZeroMultiplicity_pos` garantit `m ≥ 1`. Transport par le miroir démontré :
`zetaZeroMultiplicity (1 - conj ρ) = zetaZeroMultiplicity ρ` (`CountingDeficit.lean:83`, par conjugaison puis `ρ ↦ 1 − ρ`).
Les contributions pondérées (`canonicalContributions`, `FirstGainPremise.lean:493` ; `nontrivialZeroResidueTerm`, `followingWeight`)
portent `m`. Réserves : `pairAmplitude` et `zeroTerm` sont SANS multiplicité (par unité de multiplicité, documenté) ; la valeur
`analyticOrderNatAt` vaut 0 en un ordre infini, exclu ici par `riemannZeta_analyticOrderAt_ne_top`. Convention fermée `Im ≤ T`
(Mathlib/Kadiri : ouverte), reliée par `upperCount_open_le_closed`.

### 5. Conjugaison / réflexion — FIDÈLE AVEC RÉSERVE (collisions de noms)
```lean
noncomputable def zConjugateZero (z) := ⟨(starRingEnd ℂ) (cZeroSupport z), …⟩   -- UpperRepresentative.lean:56   (ρ ↦ ρ̄, hauteur −T)
def cMirrorSupport (z) : ℂ := 1 - (starRingEnd ℂ) (cZeroSupport z)              -- FunctionalMirror.lean:59     (ρ ↦ 1 − ρ̄, même T)
noncomputable def mirrorMember (z : TrueZero) : TrueZero := zUpperMirrorZero z   -- S/Direct/MirrorCount.lean:48
```
Les trois applications sont bien distinctes et correctement employées (`mirrorMember_ordinate` : même hauteur ;
`mirrorMember_radial` : `1 − β`). Réserves de nommage, sans erreur mathématique constatée :
- `RHV3Lean.zetaReflect ρ = 1 − ρ` (`R/Objects/ZetaHeightReflection.lean:79`, hauteur `−T`) et `RHV6Fresh.zetaReflect ρ = 1 − conj ρ`
  (`S/Foundation/ZetaReflect.lean:70`, hauteur `T`) : même nom, deux applications ; `CountingDeficit.lean:87` écrit
  `RHV3Lean.zetaReflect (conj ρ)` pour obtenir `1 − ρ̄`, correct.
- `mirrorPoint (T d : ℝ) : ℂ := (1/2 + d) + T·i` (`S/Terminal/RegimeWindow.lean:160`) est un point PARAMÉTRIQUE (pas un zéro), alors
  que `zetaZeroMultiplicity_mirrorPoint` (`CountingDeficit.lean:83`) parle de `1 − conj ρ` : homonymie trompeuse.

### 6. Classement à même hauteur — FIDÈLE
`thm_zeroOrderKey_injective : Function.Injective fnZeroOrderKey` (`ZeroGapGrammar.lean`, après `:93`) : `(T, β)` détermine le point ;
`thm_distinctZeroMembers_comparable` : deux membres distincts sont toujours comparables ; ordre strict total. Une fibre finie
(`thm_zeroHeightFiber_finite`) est rangée par β croissant ; aucun membre n'est perdu ni fusionné (hors multiplicité, point 3a).

### 7. Pas de dynamique inventée — FIDÈLE AVEC RÉSERVE (vocabulaire)
« Passage » = couple consécutif pour l'ordre lex (`TZeroPassage`) ; « historique » = `sUpperZerosBelow z := {w | 0 < T_w ∧ w ≺ z}`
(`R/Objects/MemberZeroSourceOccurrence.lean:83`) ; « arrivée » = `zLaterMember` ; « vertical/horizontal » = comparaison des
hauteurs. Tous les théorèmes portent sur un ensemble statique ; aucun énoncé Lean n'affirme une transition physique ou causale
(ex. `engaged_regime_kept` est un fait d'ordre : si `l` est ON et atteint par hauteur croissante, sa fibre est `{l}`, sinon son miroir
bas le précèderait). Réserve : le vocabulaire des docstrings et des maîtres (« la Tour s'enroule », « régime engagé », « production »,
« transmission », « conservation ») suggère une évolution ; il doit être lu comme relations entre points voisins de l'ordre lex, dont
le départage intra-fibre est conventionnel (point 3b).

### 8. Tour par β et T — FIDÈLE AVEC RÉSERVE
```lean
noncomputable def zeroTerm (z : TrueZero) (q : ℝ) : ℂ := (q : ℂ) ^ zeroPoint z / zeroPoint z      -- ExplicitFormulaLink.lean:67
noncomputable def normalizedRadius (z : TrueZero) (x : ℝ) : ℝ := ‖zeroTerm z x‖ / Real.sqrt x     -- OnRadialRing.lean:43
noncomputable def pairAmplitude (z : TrueZero) (x : ℝ) : ℝ := 2 * normalizedRadius z x            -- FirstGainPremise.lean:165
noncomputable def windingContact (β T k : ℝ) : ℝ := Real.exp ((Real.arctan (T / β) + k * Real.pi) / T)  -- TowerWinding.lean:33
```
`zeroTerm` dépend du seul point `ρ = β + iT` ; `authentic_contacts` (`AuthenticPassageProfile.lean:80`) démontre
`C_k = exp((arctan(T/β) + kπ)/T)` et `log(C_{k+1}/C_k) = π/T` pour les contacts lus sur la Tour (`contactMinusAt`, `S/Tower/Incidences.lean:17`).
Réserves : `windingContact` est une fonction de paramètres réels `(β, T)` libres (pas de zéro), à n'interpréter comme Tour d'un zéro
qu'une fois instanciée ; `zeroTerm` est le terme BRUT, sans multiplicité ni facteur `−1/(ρ+1)` du canal lissé (relié par
`residueTerm_eq_zeroTerm`, `S/Terminal/OnCrossReadings.lean:400`).

### 9. κ et m — FIDÈLE AVEC RÉSERVE
```lean
noncomputable def radialCurvature (q d : ℝ) : ℝ := 2 * (Real.cosh (d * Real.log q) - 1)   -- PairCurvature.lean:40
noncomputable def pairOverDouble (q T d : ℝ) : ℂ :=
  (q : ℂ) ^ mirrorPoint T d + (q : ℂ) ^ mirrorPoint T (-d) - 2 * (q : ℂ) ^ mirrorPoint T 0   -- :44
```
κ est une fonction de `(q, d)` et `m` est l'ordre analytique de ζ : aucun n'est une donnée indépendante posée sur un zéro. Mais
AUCUN théorème n'instancie `d = β − 1/2` d'un vrai zéro (grep : `radialCurvature` n'apparaît jamais avec `rZeroRadialPosition`,
`zeroPoint` ou `TrueZero`) ; `d` reste un paramètre libre de comparaison (paire hypothétique contre double ON, coefficients
implicites 1, 1, 2, dénominateurs omis), et `rupture_window_curvature_floor` (`FiniteGrammarLayer.lean:132`) prend `q = p_{n+m}/p_n`
et `d` libre. Fidèle comme modèle de comparaison, à ne pas lire comme donnée de ζ.

### 10. Premiers non injectés — FIDÈLE
```lean
noncomputable def occurrence (z : TrueZero) : ℕ := nMemberMZOccurrence z                         -- CleanTerminal.lean:18
noncomputable def nMemberMZOccurrence (z) : ℕ := (fnReconstructGrammar rPsiZeroChannel).primeAt (nZeroSourceIndex z.1)  -- MemberSensitiveMZCorrespondence.lean:82
noncomputable def nZeroSourceIndex (z) : ℕ := (thm_upperZerosBelow_finite z).toFinset.card       -- MemberZeroSourceOccurrence.lean:116
noncomputable def expectedMinimumPrime (z : TrueZero) : ℕ := fnPrimeSuccessor (nZeroSourceIndex z.1)  -- ExpectedMinimum.lean:14
```
`occurrence_is_rank_label` (`OneZeroOnePrime.lean:33`) : `occurrence z = Nat.nth Nat.Prime (#membres supérieurs strictement en dessous)`.
C'est une étiquette de rang (rang compté en POINTS, pas en multiplicité ; départage lex). Le producteur analytique (`zeroTerm`,
`nontrivialZeroResidueTerm`) ne contient aucun premier ; les premiers n'entrent que par le côté arithmétique (`smoothedVonMangoldtSum`)
ou comme abscisses de lecture. Le premier est relu depuis le canal `ψ` reconstruit par les zéros (`rPsiZeroChannel`) et identifié au
premier de rang par `thm_memberMZOccurrence_eq_canonicalAnchor_unconditional` : aucune injection.

### 11. Champ collectif — FIDÈLE
```lean
noncomputable def smoothedRemainder (x : ℝ) : ℂ := smoothedVonMangoldtSum x - smoothedZeroBackground x   -- ArithmeticReading.lean:452
noncomputable def nontrivialZeroResidueTerm (x : ℝ) (ρ : {ρ // IsNontrivialZetaZero ρ}) : ℂ :=
  -(zetaZeroMultiplicity (ρ : ℂ) : ℂ) * Perron.f x (ρ : ℂ)                                            -- R/…ResidueSeriesP4_5.lean:20
noncomputable def followingSum (H x : ℝ) : ℂ := ∑' σ : ExplicitIndex, followingWeight H σ * (x : ℂ) ^ (σ : ℂ)  -- RemainderRepresentation.lean:91
```
`smoothedRemainder_eq_tsum_residueTerm` (`RemainderRepresentation.lean:77`, `1 < x`) : le reste des premiers est la somme sur TOUS les
zéros non triviaux (conjugués compris, avec multiplicité) ; `precedingSum` (`:210`) + `followingSum` découpent sans perte
(`remainder_eq_preceding_add_following`). Les énoncés sur une seule Tour (`zeroTerm`) sont nommés comme tels ; aucune identité ne
remplace la somme par un terme isolé.

### 12. Domaine des formules explicites — FIDÈLE AVEC RÉSERVE
```lean
noncomputable def smoothedVonMangoldtSum (x : ℝ) : ℂ := ∑ n ∈ Finset.range ⌈x⌉₊, (Λ n : ℂ) * (1 - (n : ℂ) / (x : ℂ))  -- R/ZetaPerronLineIdentity.lean:39
def PM9aMidpointIdentity : Prop := ∀ r, 1 < r → rPsiZeroMidpointChannel r = (1/2) * (ψ r + limUnder (𝓝[<] r) ψ)   -- R/ZeroSourceExplicitFormulaChannel.lean:156
```
Canal lissé (Riesz, `ψ₁(x)/x`) démontré pour `x > 1`, convergence absolue (`channel_eq_arithmetic`). `PM9aMidpointIdentity` (canal brut)
n'est ni prouvée ni supposée (grep : seulement docstrings et `#check`). Réserves : (a) le vecteur brut `normalizedRawRemainderVector`
et la prémisse `hGain` vivent sur le canal BRUT, dont la représentation est absente — les relations collectives y prennent `HasSum` en
hypothèse ; (b) `rPsiZeroChannel` vaut 0 pour `x ≤ 1` par convention.

### 13. Canal π/li contre canal ψ/Λ — FIDÈLE AVEC RÉSERVE
```lean
noncomputable def offsetLogIntegral (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t                 -- JointParameterReading.lean:418
noncomputable def countingDeficit (n : ℕ) : ℝ := (Nat.primeCounting n : ℝ) - offsetLogIntegral n    -- :447
noncomputable def countingModulationDensity (z) (t) : ℝ := -2 * t ^ (β - 1) * Real.cos (T * Real.log t) / Real.log t  -- BackgroundModulation.lean:32
```
Séparation tenue : `countingDeficit` déclaré « non relié au reste lissé » ; `primeCounting_step` (π saute de 1) et
`psi_jump_at_prime_power` (ψ saute aussi aux puissances) distinguent les événements ; `counting_modulation_eq_raw_derivative` relie
explicitement les deux (`b_ρ'·log x` = dérivée de la contribution brute de `ψ`) sans les identifier ; `CountingFieldContacts.lean`
déclare non formalisés la formule explicite de `J` et `Ei`. Réserves : (a) `psi_jump_at_prime` (`:402`) ne démontre que
`Λ(p) = log p`, pas un saut de `ψ` (nom plus fort que l'énoncé) ; (b) `counting_pair_hasDerivAt` prend la primitive locale `F` de
`e^w/w` en HYPOTHÈSE : `li(x^ρ)` (et sa branche) n'est pas défini dans Lean ; (c) `b_ρ = −2 Re li(x^ρ)` est sans multiplicité ;
(d) aucun objet ne représente `J` (Riemann) ni `π(x^{1/k})/k` : le passage `J ↔ π` n'est pas compilé.

---

## Verdict global
Aucune INFIDÉLITÉ constatée : les objets sont les vrais zéros de ζ (bande ouverte, reliée à la définition de Mathlib), la RH finale
est celle de Mathlib, les fibres mixtes et les multiplicités sont admises, la conjugaison et la réflexion sont distinctes, les premiers
sont des étiquettes de rang, le champ collectif et les domaines sont respectés. Réserves principales :
1. `riemannHypothesis_terminal` dépend du but ouvert `DemonstrationChain.lean:399` : terme conditionnel, pas une preuve.
2. Un membre = un point : la consécutivité, l'occurrence et le rang ignorent la multiplicité (portée seulement par les comptages et
   les coefficients).
3. Le départage intra-fibre « β croissant » est une convention ; les énoncés « dynamiques » (passage, arrivée, régime) sont des faits
   d'ordre sur un ensemble statique.
4. Homonymies : `zetaReflect` (deux applications), `mirrorPoint` (point paramétrique) contre `zetaZeroMultiplicity_mirrorPoint`
   (`1 − ρ̄`), `psi_jump_at_prime` (énoncé plus faible que le nom).
5. κ, `windingContact`, `pairOverDouble` : objets paramétriques jamais instanciés sur un vrai zéro (κ) ; modèles de comparaison.
6. Canal brut (`PM9aMidpointIdentity`) et canal `J` absents : toute relation qui les utilise est conditionnelle.
