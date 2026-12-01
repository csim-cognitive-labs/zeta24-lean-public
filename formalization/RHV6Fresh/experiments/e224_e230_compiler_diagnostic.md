# E224–E230 — diagnostic du compilateur pour le but `DemonstrationChain.lean:399` (2026-10-13)

## 1. Commande exacte de compilation

```
cd formalization/RHV6Fresh && lake build RHV6Fresh
```

Sortie complète : `experiments/audit_semantique/main_build_error_20261005.txt`, dernière ligne `EXIT=1`. Sondes de cette
mission : `lake env lean <fichier>`, hors du graphe de build.

## 2. Version de Lean

`Lean (version 4.33.0-rc2, x86_64-unknown-linux-gnu, commit d8b18978322d, Release)` ; `lean-toolchain` :
`leanprover/lean4:v4.33.0-rc2`. Mathlib lue dans `rhv2_fresh/.lake/packages/mathlib`.

## 3. SHA du dépôt

- `HEAD_INITIAL = 80e09480` (= origin/main au début de la mission).
- Le build de référence est relancé APRÈS l'ajout de `Terminal/HarmonicRestoringLaw.lean` : une seule erreur, signature
  `643740d74406`, identique.

## 4. Ligne exacte

`RHV6Fresh/Terminal/DemonstrationChain.lean:399:81: error: unsolved goals`. La colonne 81 est le `by` du théorème
`radial_conservation_anchored`. Le but est laissé ouvert par `refine absurd ?_ (ne_of_gt hLambda)`, dernière ligne du
corps.

## 5. Le théorème complet

```lean
theorem radial_conservation_anchored (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = rZeroRadialPosition p.zEarlierMember
```

La signature est inchangée depuis la mission E212.

Structure de la preuve :
1. `rw [hOn]`, puis `apply le_antisymm hLe`. Le côté haut `β_l ≤ 1/2` est démontré (`engaged_passage_profile`, par le miroir).
2. `by_contra h` donne `hBelow : β_l < 1/2`, d'où `hLambda : 1 < radialFactor ⟨l, hL⟩` (`radialFactor_gt_one_iff`).
3. Environ 1000 lignes de faits composés (§8).
4. `refine absurd ?_ (ne_of_gt hLambda)`.

Le but affiché `radialFactor ⟨p.zLaterMember, hL⟩ = 1` est donc, DANS CE CONTEXTE, équivalent à `False` : il contredit
`hLambda`. Le fermer, c'est dériver une contradiction de la première rupture.

## 6. Contexte complet du but résiduel

Contexte tel que Lean l'écrit, dans l'ordre (noms seuls ; énoncés complets dans `main_build_error_20261005.txt`) :

h₁ p hE hV hOn hHist hL hNoDeficitBelow hBottom hT₁e hT₁l hField hDomRatio hRemoved hRemovedSupport hContacts₁ hPhases₁
hRelPhase hMirror hFixed hLe hSucc hBond hContacts hEnvelope hEvents hCouplingIff h hBelow hMirrorFollows hDeficitAtArrival
hLambda s hsH hCons hq hNoRenew hTranslate hSecond hRenewIff hRatioL hRec hArith hSummable hAlternate hInversion hPitch
hSigned hWe hOnMono hCountE hCountL hRuptureCost hCountStepCloses hPrecOn hSplit hBudgetIff hBudgetCloses hPrecBound hExpected
hExpectedEnvelope hTail hTailVanishes hStage hFiberCloses hHistoryCut hJoint hFixedCut hInversionSingular hWindowIdentity
hComplementWindow hDiscriminable hRuptureFloor hLowEnvelope hSymE hNotSymL hMirrorAnn hTwoSym hAllConstraints hRescaled
hCentralIff hSymWindIff hWholeWindIff hOffTower hRegimeChar hEntryDiag hFibreIff hEvent hRingEmpty hEnvelopeL hDominatedIff
hNotAxis hLeavesRing hRadiusDecr hRadiusStepIff hRingTopE hRingFloor hPrison hNotInsideIff hCaptiveMargin hFirstStageE
hHistStages hStageTrans hKinematics hBreak hStageCloses hCaptiveNoOn hGainDomination Clin hClin hFiberCap hHistoryJoint
hJointRequires hJointCloses hGroupFinite hConsumed hMirrorNotCompensated hGroupLinear hGroupCloses hGroupIsFinite
hRemainderCloses hCover hBlocksCompose hBlockLinear hPrimeSplit hPower hFourTransitions hTransitionNonneg hGrammarUpper
hBlocksStrip hPastOn hBlocksIff hFutureIff hMirrorViolates hMirrorAbove hBoundary hTransExplicit hUpperAcquired
hLowerAcquired hCellStep hCellExact hWindow hWindows hWindowProfile hAccumulate hCumulative hPowersSeparated hGlobalRoute
hWindowPoints hPrimeEvents hRemovedLocal hWindowSplit hMargin hNoExactSep hThirdInHistory hCertPart hCertRemoved hCertPrime
hCertSplit hCertMargin hCertOnly hHistOnW hHwL hWindowShift hWindowChain hCertGroupOn hArrivalChain hTransIncr hRemovalIncr
hEstCloses hRemovalTail hRemovalExpIff hRemovalReadsArrival hStripCloses heCanon hlCanon hIdxSucc hWindowCorr
hOccurrenceOrder hWindowRaccord hArrivalFiber hFiberFinite hGroupComplement hWindowGroup hMatrix hMatrixCompensation hPolar
hIncrementBounds hOnIncrement hNormalization hLiStep hSameQuantity hSepContra hYPrimes hFiberSplit hHHl hFibHeights hFibT
hIdxIm hArrivalUp hUpperMinoration hLowerOscillation hGrammarWindowCloses hTriangularRequires hSharedPrime hRankL hWindowGaps
hWindowClassFloor hWindowAlternation hWindowTelescope hWindowFloor hMirrorFiber hPairMinoration hPairFloor hGroupRe
hRemovalMinusGroup hComplementPhases hComplementResidual hRemovalPrimeSide hComplementBound hComplementVsMargin hHistoryBound
hLowerControl hLowerTerms hGeneralCloses hNormReduction hRemovalRe hPrimeFilterRe hHistorySeries hLowerRe hLowerReTerms
hSignedCloses hSignedWeaker hComparisonReversed hRuptureConsequences hPassageObligations hLambdaOfCount hStepFiber hStepIff
hFiberLow hGridAdmissible hGridIff hRankBlind hFiberCard hCountIff hDoubleOn hInversionShift hT₁le hT₁lt hFirstComparison
hUpperOneOnly hUpperOneOnlyEngaged hFactorLeOfContact hCellRestitution hLineDefect hDefectRupture hLambdaOfDefect hDefectFiber
hDefectIff hOnFiber hNoSignChange hTransitionRaccord hRuptureRigidity hCountingField hCountingOffset hGapLedger
hGapEnvelopeLow hContactGeometry hRegimeProbes hFiberParity hLowFiber

`⊢ radialFactor ⟨p.zLaterMember, hL⟩ = 1`

## 7. Définitions dépliées

Forme `pp.all` de la variante A, reproduite par la sonde `e224_e230_compiler_probe/GoalDiagnostic.lean` (`probe_raw.log`) :

```
⊢ @Eq.{1} Real (RHV6Fresh.radialFactor (@Subtype.mk.{1} RHV3Lean.TNonTrivialZetaZero
      (fun (zZero : RHV3Lean.TNonTrivialZetaZero) => 0 < Complex.im (zZero.val))
      (RHV3Lean.TZeroPassage.zLaterMember p) hL)) 1
```

Dépliage manuel jusqu'aux objets de rhv3_lean et Mathlib :
- `radialFactor z = exp((φ(z) − linePhase(T))/T)` (`Terminal/DiagonalPassage.lean:63`) ;
- `φ(z) = (towerMotionOf z).phase = arctan(T/β)` (`towerMotion_phase`) ;
- `linePhase T = arctan(2T)` ;
- `T = rZeroHeight z = Im ρ`, `β = rZeroRadialPosition z = Re ρ` (`RHV3Lean/Objects/TrueZero.lean:83`).

Donc `radialFactor z = 1 ⟺ arctan(T/β) = arctan(2T) ⟺ β = 1/2` (`radialFactor_eq_one_iff`).

## 8. Hypothèses disponibles

Par famille :
- **Comptage** : `hNoDeficitBelow`, `hDeficitAtArrival`, `hCountE/L`, `hRuptureCost`, `hLineDefect`, `hDefectRupture`,
  `hLowFiber`, `hFiberParity`, `hRegimeProbes`.
- **Ancre et premier zéro** : `hBottom`, `hT₁…`, `hField`, `hDomRatio`, `hRemoved…`, `hContacts₁`, `hPhases₁`, `hFirstComparison`.
- **Profil du passage** : `hMirror`, `hFixed`, `hLe`, `hSucc`, `hBond`, `hContacts`, `hEnvelope`, `hEvents`, `hCouplingIff`.
- **Rupture** : `hBelow`, `hLambda`, `hMirrorFollows`, `s`, `hCons`, `hNoRenew`, `hTranslate`, `hSecond`.
- **Reconstruction et reste** : `hRec`, `hArith`, `hSummable`, `hSplit`, `hPrecBound`, `hExpected…`, `hTail…`.
- **Fenêtres, grammaire, blocs, cellules, matrice, comparaison signée** : `hWindow…`, `hBlocks…`, `hCell…`, `hMatrix…`,
  `hSigned…`.
- **Géométrie des Tours** : `hSym…`, `hRing…`, `hStage…`, `hContactGeometry`.

Les hypothèses-fermetures (`h…Closes`, `hEstCloses`, `hStripCloses`) sont des IMPLICATIONS dont l'antécédent est l'obligation
manquante.

## 9. Hypothèses inutilisées

Le but n'est pas fermé, donc aucune hypothèse ne l'est « utilisée ». Le contexte contient UNE hypothèse contradictoire avec
le but : `hLambda : 1 < radialFactor ⟨l, hL⟩`. Toutes les autres, sauf les implications-fermetures, sont des identités vraies
pour toute position radiale de l'arrivée, ou des conséquences de `hBelow`. Aucune ne contredit une autre : le profil
`β_l = 1/4` les satisfait toutes (contre-modèle `reducedContactSystem_not_identifying`).

## 10. Dépendances exactes de `radialFactor`

- `towerMotionOf` et `linePhase` (`Terminal/DiagonalPassage.lean`, `Tower/…`) ;
- `rZeroHeight` et `rZeroRadialPosition` (rhv3_lean) ;
- `Real.exp`, `Real.arctan` (Mathlib).

Aucune dépendance à ζ autre que l'appartenance de `z` aux zéros non triviaux, par le sous-type `TrueZero`.

## 11. Théorèmes capables de transformer le but

Chacun transforme le but en une forme équivalente :
- `radialFactor_eq_one_iff` donne `β_l = 1/2` ;
- `regime_probes_equivalent` donne `ΔD = 0`, `mirror(l) = l` et `fibre_BASSE(T_l) = 0` ;
- `harmonicEnergy_flat_iff_radialFactor` donne l'énergie harmonique stationnaire (nouveau) ;
- `zero_mode_bounded_iff_radialFactor` donne un mode borné sur toute la droite `log x` (nouveau) ;
- `radialFactor_eq_one_iff_offset` ;
- `no_translation_iff_next_winds` donne : le passage sortant monte.

Les variantes A, B et C sont compilées dans la sonde avec leurs relations FERMÉES :
- `variantA_iff_B` : classement géométrique, aucune propriété de ζ ;
- `variantB_iff_original` ;
- `variantB_iff_C` : classement des membres et réflexion `β ↦ 1 − β`, donc équation fonctionnelle par le port zeta23.

## 12. Première obligation qu'aucun théorème ne couvre

Un fait démontré, indépendant de la position radiale de l'arrivée, qui est FAUX sous `β_l < 1/2` (ou faux pour sa paire
miroir). Toutes ses formes connues sont des caractérisations :
- `β_l = 1/2` ;
- `fibre_BASSE(T_l) = 0` ;
- énergie harmonique stationnaire ;
- mode borné.

Quantifiées sur tous les passages d'historique ON, elles équivalent à RH (`lineDefect_invariant_iff_riemannHypothesis`). Les
formes amont étudiées ici sont soit équivalentes à RH, soit réfutées par contre-modèle :
- positivité de `Re ξ'/ξ` (Lagarias) : équivalente à RH ;
- monotonie de `|ξ|` (Sondow–Dumitrescu) : équivalente à RH ;
- hyperbolicité des polynômes de Jensen : équivalente à RH ;
- positivité du noyau : réfutée par contre-modèle ;
- équation fonctionnelle : réfutée par contre-modèle.

## 13. Contre-modèles connus

- `reducedContactSystem_not_identifying` (profil `β = 1/4`) ;
- `W_δ = ζ(s − δ)ζ(s + δ)`, avec `Λ(s − δ)Λ(s + δ)`, `shiftedCompleted_one_sub` et `shiftedCompleted_zero_shift`. C'est la
  même équation fonctionnelle, avec un noyau positif pair `K_δ` et des zéros `1/2 ± δ + iγ` (E226, E227) ;
- le noyau `e^{−u²}(1 + ½cos 6u)` (E226) ;
- `e^{tu²}Φ` pour `t < 0` (de Bruijn–Newman, Rodgers–Tao) ;
- la matrice symétrique complexe (E228) ;
- la compensation libre sur fenêtre (E221, E225).

## 14. Blocage mathématique ou erreur d'implémentation

C'est un **blocage mathématique**, pas une erreur d'implémentation :
- la signature est celle de l'auteur ;
- la réduction A ⟺ B ⟺ C est confirmée par le compilateur ;
- le témoin `hMissing` ferme la conclusion (`control_hMissing_closes`) ;
- une propriété intermédiaire suffisamment forte ferme aussi (`control_intermediate_energy_closes`), mais c'est une
  caractérisation du but ;
- le reste de la chaîne compile sous l'obligation.

L'obligation résiduelle, quantifiée, équivaut à RH. Aucune définition n'est mal posée :
- `radialFactor` est la translation exacte de la grille ;
- `VerticalPassage` dit seulement que la hauteur monte ;
- `RiemannHypothesis` est celle de Mathlib (`riemannHypothesis_iff_strip`).
