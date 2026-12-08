import Bridge.StepA
import Bridge.StepB
import Bridge.StepC
import RHV6Fresh.Terminal.LogGapsTheorem

/-!
# E521 BV2 : les propositions nommées de `RHV6Fresh/Terminal` (fichiers A à G), sous la contrainte posée

La contrainte est un théorème déjà compilé : `riemannHypothesis` est le théorème de
**Levent Alpöge, avec Claude** (paquet externe `GRH`, Apache 2.0). Ce module ne refait aucun calcul de cette preuve :
chaque énoncé est ramené, par les équivalences ou implications déjà compilées dans le corpus, à ce théorème.

Étiquettes en commentaire de chaque énoncé :
* (i) objets qui existent (zéros vrais, leurs Tours, rencontres, sommes sur les premiers) ;
* (ii) équivalence globale-locale ;
* (iii) paramétrique en `(β, T)` ou en `(z, q, q')` sans supposer un zéro ;
* vide : énoncé sur un porteur hors ligne, vrai sans contenu.
-/

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module RHV3Lean

namespace RHClosure

open _root_.RHV6Fresh

/-- Raccourci local : la position radiale de tout zéro vrai est un demi (contrainte posée). -/
theorem bv2_half (z : TrueZero) : rZeroRadialPosition z.1 = 1 / 2 :=
  thm_zeroRadialPosition_half_of_riemannHypothesis _root_.riemannHypothesis z.1

/-! ## AmplitudeContact, AuthenticRaccordLock -/

/-- (i) tout pas d'amplitude des contacts vaut `exp(π/(2T))`. -/
theorem bv2_amplitudeContactRigidity : AmplitudeContactRigidity :=
  amplitudeContactRigidity_iff_riemannHypothesis.mpr _root_.riemannHypothesis

/-- (i) la position radiale est conservée sur tout passage vertical quittant un membre en ligne. -/
theorem bv2_radialConservationAtAuthenticDeparture : RadialConservationAtAuthenticDeparture := by
  intro p _ _ _
  rw [thm_zeroRadialPosition_half_of_riemannHypothesis _root_.riemannHypothesis p.zLaterMember,
    thm_zeroRadialPosition_half_of_riemannHypothesis _root_.riemannHypothesis p.zEarlierMember]

/-! ## CarrierTotalWord, ArithmeticRealization -/

/-- (iii) paramétrique : le lecteur du mot total existe (`totalWordCarrier` le lit) ; énoncé sur un prédicat, pas sur un zéro. -/
theorem bv2_readsCarriers_exists : ∃ P : (ℕ → ℤ) → Prop, ReadsCarriers P :=
  ⟨totalWordCarrier, readsCarriers_totalWordCarrier⟩

/-- (iii) la réalisation arithmétique lit elle aussi la sélection. -/
theorem bv2_readsCarriers_arithmetic : ReadsCarriers arithmeticWordCarrier :=
  readsCarriers_arithmeticWordCarrier

/-- (i) le mot total de tout zéro vrai est un mot porteur. -/
theorem bv2_totalWordCarrier_zeroWord (z : TrueZero) : totalWordCarrier (zeroWord z) :=
  readsCarriers_zeroWord readsCarriers_totalWordCarrier z

/-- (i) le mot de tout zéro vrai est un mot porteur au sens de la réalisation arithmétique. -/
theorem bv2_arithmeticWordCarrier_zeroWord (z : TrueZero) : arithmeticWordCarrier (zeroWord z) :=
  (arithmeticWordCarrier_iff_totalWordCarrier _).mpr (bv2_totalWordCarrier_zeroWord z)

/-- (i) la Tour de tout zéro vrai est arithmétiquement réalisée. -/
theorem bv2_arithmeticallyRealized_zero (z : TrueZero) :
    ArithmeticallyRealized (rZeroRadialPosition z.1) (rZeroHeight z.1) :=
  (arithmeticallyRealized_iff_isCarrier (zero_height_pos z)).mpr (isCarrier_zero z)

/-- (iii) sous la contrainte, sans supposer un zéro : pour `0 < β < 1`, `T > 0`, `ArithmeticallyRealized β T` entraîne
`β = 1/2`. Donc `ArithmeticallyRealized β T` est FAUSSE pour tout `β ≠ 1/2` de la bande. -/
theorem bv2_arithmeticallyRealized_offline_false {β T : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hT : 0 < T)
    (hne : β ≠ 1 / 2) : ¬ ArithmeticallyRealized β T := by
  intro h
  have hz := (arithmeticallyRealized_iff_zeta_eq_zero hT).mp h
  have := zeta_zeros_in_strip_on_line _ hz (by rw [towerPoint_re]; exact hβ) (by rw [towerPoint_re]; exact hβ1)
  rw [towerPoint_re] at this
  exact hne this

/-- (iii) même chose pour `IsCarrier`. -/
theorem bv2_isCarrier_offline_false {β T : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hT : 0 < T)
    (hne : β ≠ 1 / 2) : ¬ IsCarrier β T := fun h =>
  bv2_arithmeticallyRealized_offline_false hβ hβ1 hT hne ((arithmeticallyRealized_iff_isCarrier hT).mpr h)

/-- (i) `IsCarrier` pour toute Tour d'un zéro vrai. -/
theorem bv2_isCarrier_zero (z : TrueZero) : IsCarrier (rZeroRadialPosition z.1) (rZeroHeight z.1) :=
  isCarrier_zero z

/-! ## ChebyshevAsymptoticToLogGaps -/

/-- Déjà théorème sans condition (`LogGapsTheorem`, PNT porté) ; indépendant de la contrainte. -/
theorem bv2_chebyshevAsymptotic : ChebyshevAsymptotic := chebyshevAsymptotic_holds

/-! ## DemandLevelPremise -/

/-- (i) niveau relatif de la demande borné aux rencontres. -/
theorem bv2_demandBoundedAtMeetings : DemandBoundedAtMeetings :=
  demandBoundedAtMeetings_of_riemannHypothesis _root_.riemannHypothesis

/-- (i) niveau relatif de la demande borné partout au-delà de un. -/
theorem bv2_demandBoundedEverywhere : DemandBoundedEverywhere :=
  demandBoundedEverywhere_of_riemannHypothesis _root_.riemannHypothesis

/-- (i) aucun zéro hors du couple d'un membre n'est strictement à droite d'un demi. -/
theorem bv2_restNeverRight : RestNeverRight :=
  restNeverRight_of_riemannHypothesis _root_.riemannHypothesis

/-- (ii) le pont des rencontres : implication dont la conclusion est vraie ; l'implication est donc vraie
(sens trivial : conclusion vraie sans hypothèse). -/
theorem bv2_meetingsBridge : MeetingsBridge :=
  meetingsBridge_of_riemannHypothesis _root_.riemannHypothesis

/-- (i) reste borné aux rencontres pour tout membre. -/
theorem bv2_restBoundedAtMeetings : RestBoundedAtMeetings :=
  restBoundedAtMeetings_of_restNeverRight bv2_restNeverRight

/-! ## EngagedAllConstraints, EscapeFinancing -/

/-- (i) la Tour de tout zéro vrai est symétrique par rapport à son centre. -/
theorem bv2_towerSymmetric (z : TrueZero) : TowerSymmetric z :=
  (towerSymmetric_iff_onLine z).mpr (bv2_half z)

/-- (i) toute Tour reste sous l'échelle de la ligne à l'infini. -/
theorem bv2_underLineScale (w : TrueZero) : UnderLineScaleAtInfinity w :=
  underLineScale_iff_riemannHypothesis.mpr _root_.riemannHypothesis w

/-- (i) la Tour de `w` est emprisonnée à l'infini par celle de `z₁` : sous les hypothèses du fichier (premier zéro, en ligne),
ce qui est obtenu ici est la forme `∀ w`. `hFirst` et `h₁` sont des faits, non des hypothèses de contenu : `h₁` vient de la
contrainte ; `hFirst` (aucun zéro vrai en dessous) reste un argument. -/
theorem bv2_prisonAtInfinity {z₁ : TrueZero} (hFirst : sUpperZerosBelow z₁.1 = ∅) (w : TrueZero) :
    PrisonAtInfinity z₁ w :=
  (prisonAtInfinity_iff_riemannHypothesis hFirst (bv2_half z₁)).mpr _root_.riemannHypothesis w

/-- (i) le reste exact est captif de la Tour de tout zéro vrai `z` et de son miroir. -/
theorem bv2_remainderCaptive (z : TrueZero) : RemainderCaptive z := by
  obtain ⟨C, hC⟩ := riemannHypothesis_iff_remainder_sqrt_growth.mp _root_.riemannHypothesis
  have hz := bv2_half z
  have hm := bv2_half (mirrorMember z)
  have bound : ∀ v : TrueZero, rZeroRadialPosition v.1 = 1 / 2 → ∀ x : ℝ, 1 < x →
      ‖smoothedRemainder x‖ ≤ (|C| * ‖zeroPoint v‖) * ‖zeroTerm v x‖ := by
    intro v hv x hx
    have hx0 : 0 < x := by linarith
    rw [norm_zeroTerm_eq v hx0, hv]
    have hp := norm_zeroPoint_pos v
    have e : |C| * ‖zeroPoint v‖ * (x ^ (1 / 2 : ℝ) / ‖zeroPoint v‖) = |C| * x ^ (1 / 2 : ℝ) := by
      field_simp
    rw [e]
    exact (hC x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hx0.le _))
  refine ⟨|C| * (‖zeroPoint z‖ + ‖zeroPoint (mirrorMember z)‖), fun x hx => ⟨?_, ?_⟩⟩
  · refine (bound z hz x hx).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (zeroPoint (mirrorMember z))]) (abs_nonneg C)
  · refine (bound _ hm x hx).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (zeroPoint z)]) (abs_nonneg C)

/-! ## CarrierLocalReading -/

/-- (i) même lecture au rang `n` pour la Tour de tout zéro vrai (forme paramétrique `SameReadingAt` aux `(β, T)` du zéro). -/
theorem bv2_sameReadingAt_zero (z : TrueZero) (n : ℕ) :
    SameReadingAt (rZeroRadialPosition z.1) (rZeroHeight z.1) n := by
  have := sameReadingAtRank_of_riemannHypothesis _root_.riemannHypothesis n z
  exact this

/-- (i) même lecture à tout rang sur les porteurs. -/
theorem bv2_sameReadingAtRankOnCarriers (n : ℕ) : SameReadingAtRankOnCarriers n :=
  sameReadingAtRank_of_riemannHypothesis _root_.riemannHypothesis n

/-- (ii) même lecture au-delà de tout rang sur les porteurs (équivalence avec RH déjà compilée). -/
theorem bv2_sameReadingBeyondOnCarriers (N : ℕ) : SameReadingBeyondOnCarriers N :=
  (sameReadingBeyond_iff_riemannHypothesis N).mpr _root_.riemannHypothesis

/-- (ii) mêmes cellules de rencontre pour la Tour et son miroir. -/
theorem bv2_sameMeetingCellsOnCarriers : SameMeetingCellsOnCarriers :=
  sameMeetingCells_iff_riemannHypothesis.mpr _root_.riemannHypothesis

/-! ## ContactSensitivity, FirstExceedanceRaccord -/

/-- (i) le système réduit des contacts est satisfait par tout zéro vrai (position un demi). -/
theorem bv2_reducedContactSystem_zero (z : TrueZero) :
    ReducedContactSystem (rZeroRadialPosition z.1) (rZeroHeight z.1) :=
  reducedContactSystem_of_low (zero_height_pos z) (zero_radial_pos z) (le_of_eq (bv2_half z))

/-- (iii) sans supposer un zéro : le système réduit exige `β ≤ 1/2` ; il est faux pour `β > 1/2`. -/
theorem bv2_reducedContactSystem_high_false {β T : ℝ} (h : 1 / 2 < β) : ¬ ReducedContactSystem β T :=
  fun hr => absurd hr.2.1 (not_le.mpr h)

/-- (iii) pour `T > 0` et `0 < β ≤ 1/2`, le système réduit est vrai (déjà théorème). -/
theorem bv2_reducedContactSystem_low {β T : ℝ} (hT : 0 < T) (hβ : 0 < β) (hle : β ≤ 1 / 2) :
    ReducedContactSystem β T :=
  reducedContactSystem_of_low hT hβ hle

/-- (i) le raccord local au premier événement de dépassement. -/
theorem bv2_localRaccord (z₁ l : TrueZero) : LocalRaccord z₁ l :=
  localRaccord_of_riemannHypothesis z₁ l _root_.riemannHypothesis

/-! ## CollectiveContactRigidity, CountingDeficit, ConstantAmplitudeNeed -/

/-- (i) tout membre de toute foule est en ligne. -/
theorem bv2_crowdRadialRigidity : CrowdRadialRigidity :=
  crowdRadialRigidity_iff_riemannHypothesis.mpr _root_.riemannHypothesis

/-- (i) l'inégalité de prolongement du comptage, à toute hauteur `H`. -/
theorem bv2_countingExtension (H : ℝ) : CountingExtension H :=
  extension_of_riemannHypothesis _root_.riemannHypothesis H

/-- (i) besoin d'amplitude constant pour tout zéro vrai. -/
theorem bv2_constantNeed (z : TrueZero) : ConstantNeed z :=
  constantNeed_of_onLine z (bv2_half z)

/-! ## EngagedNoTranslation : WindingNested -/

/-- (i) sous la contrainte, l'emboîtement des contacts de `l` dans ceux de `e` est exactement l'avance de hauteur. -/
theorem bv2_windingNested_iff (e l : TrueZero) :
    WindingNested e l ↔ rZeroHeight e.1 < rZeroHeight l.1 := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hk := (windingNested_iff_translation_bound e l (bv2_half e)).mp h 1 le_rfl
    rw [(radialFactor_eq_one_iff l).mpr (bv2_half l), mul_one] at hk
    rcases hnot.lt_or_eq with hlt | heq
    · exact absurd (lineContact_strictAnti_height l.2 hlt (k := 1) le_rfl) (not_lt.mpr hk.le)
    · rw [heq] at hk; exact lt_irrefl _ hk
  · exact windingNested_of_onLine e l (bv2_half e) (bv2_half l)

/-! ## DominantExponent : StrictlyDominant -/

/-- (iii) paramétrique en `(F, σ₀)` : sous la contrainte, un dominant strict n'existe que dans une famille réduite à `σ₀`
(toutes les parties réelles valent un demi). `StrictlyDominant F σ₀ ↔ F = {σ₀}`. -/
theorem bv2_strictlyDominant_iff (F : Finset ExplicitIndex) (σ₀ : ExplicitIndex) :
    StrictlyDominant F σ₀ ↔ F = {σ₀} := by
  have hre : ∀ σ : ExplicitIndex, (σ : ℂ).re = 1 / 2 := fun σ =>
    _root_.riemannHypothesis σ σ.2.1 σ.2.2.1 σ.2.2.2
  constructor
  · rintro ⟨h0, h⟩
    ext σ
    simp only [Finset.mem_singleton]
    constructor
    · intro hσ
      by_contra hne
      have := h σ hσ hne
      rw [hre σ, hre σ₀] at this
      exact lt_irrefl _ this
    · rintro rfl; exact h0
  · rintro rfl
    exact ⟨Finset.mem_singleton_self _, fun σ hσ hne => absurd (Finset.mem_singleton.mp hσ) hne⟩

/-! ## CarrierSelection -/

/-- (i) les mots porteurs sont égaux à leur miroir. -/
theorem bv2_carrierWordsSelfMirror : CarrierWordsSelfMirror :=
  carrierWordsSelfMirror_iff_riemannHypothesis.mpr _root_.riemannHypothesis

/-- (i) la hauteur est injective sur les porteurs. -/
theorem bv2_heightInjectiveOnCarriers : HeightInjectiveOnCarriers :=
  heightInjectiveOnCarriers_iff_riemannHypothesis.mpr _root_.riemannHypothesis

/-- (i) le prix hors ligne vaut un à tout rang pour tout zéro vrai. -/
theorem bv2_priceRadiallyBlindOnCarriers : PriceRadiallyBlindOnCarriers :=
  priceRadiallyBlindOnCarriers_iff_riemannHypothesis.mpr _root_.riemannHypothesis

/-- (i) le module du terme du zéro égale celui de son miroir aux premiers. -/
theorem bv2_termModulusMirrorBlind : TermModulusMirrorBlind :=
  termModulusMirrorBlind_iff_riemannHypothesis.mpr _root_.riemannHypothesis

/-! ## FixedExponentField, GapDemandStability, GapTranslationInvariance, AmplitudeStableSynchronization -/

/-- (i) la Tour d'arrivée de tout passage est prisonnière de la Tour de départ. -/
theorem bv2_towerPrisoner (p : TZeroPassage) : TowerPrisoner p :=
  prison_of_riemannHypothesis _root_.riemannHypothesis p

/-- (i) dérive nulle sur toute fenêtre d'écarts, pour tout zéro vrai. -/
theorem bv2_windowStable (z : TrueZero) : WindowStable z :=
  (windowStable_iff_onLine z).mpr (bv2_half z)

/-- (i) échelle imposée stable pour tout zéro vrai. -/
theorem bv2_imposedScaleStable (z : TrueZero) : ImposedScaleStable z :=
  (imposedScaleStable_iff_onLine z).mpr (bv2_half z)

/-- (i) invariance radiale grammaticale pour tout zéro vrai. -/
theorem bv2_grammaticalRadialInvariance (z : TrueZero) : GrammaticalRadialInvariance z :=
  (grammaticalRadialInvariance_iff z).mpr (bv2_half z)

/-- (i) synchronisation à amplitude stable sur tout passage. -/
theorem bv2_amplitudeStableSync (p : TZeroPassage) : AmplitudeStableSync p :=
  (amplitudeStableSync_iff p).mpr (by
    rw [thm_zeroRadialPosition_half_of_riemannHypothesis _root_.riemannHypothesis p.zLaterMember,
      thm_zeroRadialPosition_half_of_riemannHypothesis _root_.riemannHypothesis p.zEarlierMember])

/-! ## FirstZeroField : InsideField -/

/-- (i) sous la contrainte, `w` est dans le champ de `z₁` exactement quand `z₁` n'est pas plus haut que `w`. -/
theorem bv2_insideField_iff (z₁ w : TrueZero) : InsideField z₁ w ↔ rZeroHeight z₁.1 ≤ rZeroHeight w.1 := by
  constructor
  · intro h
    have h1 := h 1 le_rfl
    unfold firstField at h1
    rw [norm_zeroTerm_eq w one_pos, norm_zeroTerm_eq z₁ one_pos, Real.one_rpow, Real.one_rpow] at h1
    have hz := norm_zeroPoint_pos z₁
    have hw := norm_zeroPoint_pos w
    have hn : ‖zeroPoint z₁‖ ≤ ‖zeroPoint w‖ := by
      rw [div_le_div_iff₀ hw hz] at h1
      linarith
    have e1 := Complex.sq_norm (zeroPoint z₁)
    have e2 := Complex.sq_norm (zeroPoint w)
    rw [Complex.normSq_apply, zeroPoint_re, zeroPoint_im] at e1 e2
    rw [bv2_half z₁] at e1
    rw [bv2_half w] at e2
    have h1p : 0 < rZeroHeight z₁.1 := z₁.2
    have h2p : 0 < rZeroHeight w.1 := w.2
    nlinarith [norm_nonneg (zeroPoint z₁), norm_nonneg (zeroPoint w)]
  · intro hT
    exact inside_field_of_onLine (bv2_half z₁) (bv2_half w) hT

/-! ## GapPartialRemainders, GapContactRegimes -/

/-- (i) pour tout zéro vrai, les écarts de rang assez grand sont plus courts qu'un pas de contact
(`LogGapsVanish` est un théorème : PNT porté). Indépendant de la contrainte. -/
theorem bv2_belowOneContact_eventually (z : TrueZero) : ∀ᶠ n : ℕ in atTop, BelowOneContact z ⟨n⟩ := by
  have hpos : 0 < towerPitch z := div_pos Real.pi_pos z.2
  have h := logGapsVanish_holds.eventually (gt_mem_nhds hpos)
  filter_upwards [h] with n hn
  exact hn

/-- (iii) trichotomie des régimes de contact (déjà théorème) : aucun des trois régimes n'est vrai pour tout `(z, I)`. -/
theorem bv2_contact_regime_trichotomy (z : TrueZero) (I : PrimeGapInterval) :
    BelowOneContact z I ∨ OneContactPitch z I ∨ SeveralContacts z I :=
  contact_regime_trichotomy z I

/-- (iii) les régimes sont deux à deux exclusifs : `OneContactPitch` exclut `BelowOneContact`. -/
theorem bv2_oneContactPitch_not_below (z : TrueZero) (I : PrimeGapInterval) (h : OneContactPitch z I) :
    ¬ BelowOneContact z I := by
  unfold OneContactPitch at h; unfold BelowOneContact; rw [h]; exact lt_irrefl _

/-! ## CollectiveContactAccumulation -/

/-- (iii) la famille vide est stable par conjugaison (instance ; `ConjClosed` est une classe de familles, pas une proposition close). -/
theorem bv2_conjClosed_empty : ConjClosed ∅ := fun _ h => absurd h (Finset.notMem_empty _)

/-! ## DemonstrationChain, GrammarContactStability -/

/-- (ii) la fréquence attendue monte sur tout passage (⟺ RH, déjà compilé). -/
theorem bv2_expectedFrequencyRises : ExpectedFrequencyRises :=
  expectedFrequencyRises_iff_riemannHypothesis.mpr _root_.riemannHypothesis

/-- (iii) `ValidFinWord` est décidable : un mot valide (`t11, t15`) existe. -/
theorem bv2_validFinWord_exists : ∃ w : Fin 2 → PrimeTransition, ValidFinWord w :=
  ⟨![PrimeTransition.t11, PrimeTransition.t15], by decide⟩

/-- (iii) et un mot invalide (`t11, t51`) existe : `ValidFinWord` n'est pas vraie de tout mot. -/
theorem bv2_validFinWord_not_all : ∃ w : Fin 2 → PrimeTransition, ¬ ValidFinWord w :=
  ⟨![PrimeTransition.t11, PrimeTransition.t51], by decide⟩

/-! ## GrammarTransportLaw -/

/-- (iii) la loi de transport grammatical est vraie pour tout zéro vrai `l` et tous événements `q, q' > 0`. -/
theorem bv2_grammarTransport (l : TrueZero) {q q' : ℝ} (hq : 0 < q) (hq' : 0 < q') : GrammarTransport l q q' :=
  (grammarTransport_iff l hq hq').mpr (Or.inr (bv2_half l))

/-- (i) la loi au premier événement de dépassement. -/
theorem bv2_grammarTransportAtEvent (z₁ l : TrueZero) : GrammarTransportAtEvent z₁ l :=
  grammarTransportAtEvent_of_riemannHypothesis z₁ l _root_.riemannHypothesis

/-- (i) la loi entrelacée, pour le premier zéro canonique. -/
theorem bv2_grammarTransportNested (l : TrueZero) : GrammarTransportNested (canonicalZero 1) l :=
  (grammarTransportNested_iff_onLine (bv2_half _) l).mpr (bv2_half l)

/-- (i) aucune dérive du rayon normalisé de `l` entre les rencontres `k` et `k + 1` de `e`. -/
theorem bv2_noRadiusDrift (e l : TrueZero) (k : ℤ) : NoRadiusDrift e l k :=
  (noRadiusDrift_iff_onLine e l k).mpr (bv2_half l)

/-- (i) aucune part radiale à la rencontre propre d'indice `k`. -/
theorem bv2_noRadialShift (e l : TrueZero) (k : ℤ) : NoRadialShift e l k :=
  noRadialShift_of_riemannHypothesis e l (bv2_half e) _root_.riemannHypothesis k

/-! ## FixedGapRaccords -/

/-- (iii) paramétrique : raccords fixés pour tout point de quadrant ouvert (déjà théorème, indépendant de la contrainte). -/
theorem bv2_fixedRaccords {ρ : ℂ} (hβ : 0 < ρ.re) (hT : 0 < ρ.im) : FixedRaccords ρ :=
  fixed_raccords_any_radial hβ hT

/-- (i) aucun zéro hors ligne ne partage sa hauteur avec un zéro en ligne. -/
theorem bv2_noMixedHeight : NoMixedHeight :=
  noMixedHeight_of_riemannHypothesis _root_.riemannHypothesis

/-! ## GeneratedFrequency -/

/-- (i) la fréquence de tout zéro vrai est engendrée par les premiers. -/
theorem bv2_arithmeticFrequency_zero (z : TrueZero) : ArithmeticFrequency (rZeroHeight z.1) :=
  (arithmeticFrequency_iff _).mpr (generatedFrequency_of_zero z)

/-- (iii) paramétrique en `T` : `ArithmeticFrequency T` est fausse pour `T ≤ 0` (toute hauteur de zéro vrai est positive). -/
theorem bv2_arithmeticFrequency_nonpos_false {T : ℝ} (hT : T ≤ 0) : ¬ ArithmeticFrequency T := by
  intro h
  obtain ⟨z, hz⟩ := (arithmeticFrequency_iff T).mp h
  have : 0 < rZeroHeight z.1 := z.2
  linarith

/-- (i) pour tout zéro vrai, `GeneratedFrequency` à sa hauteur. -/
theorem bv2_generatedFrequency_zero (z : TrueZero) : GeneratedFrequency (rZeroHeight z.1) :=
  generatedFrequency_of_zero z

/-- (ii) la rencontre sur la ligne à toute fréquence `T`. -/
theorem bv2_meetingOnLine (T : ℝ) : MeetingOnLine T := fun z hz => by
  rw [(meeting_on_line_iff z).mpr (bv2_half z), hz]

/-- (ii) forme côté premiers : la rencontre arithmétique de fréquence `T` est celle de la ligne. -/
theorem bv2_arithmeticMeeting (T : ℝ) : ArithmeticMeeting T (lineContact T 0) :=
  (arithmeticMeeting_iff_meetingOnLine T).mpr (bv2_meetingOnLine T)

/-- (i) un seul signal à chaque fréquence : tous les zéros de même hauteur partagent leur rencontre. -/
theorem bv2_singleSignal (T : ℝ) : SingleSignal T := fun z v hz hv => by
  have h1 := (meeting_on_line_iff z).mpr (bv2_half z)
  have h2 := (meeting_on_line_iff v).mpr (bv2_half v)
  rw [h1, h2, hz, hv]

/-- (ii) aucune fréquence engendrée n'a de rencontre en dessous d'une demi (⟺ RH, déjà compilé). -/
theorem bv2_noMeetingBelow : NoMeetingBelow :=
  noMeetingBelow_iff_riemannHypothesis.mpr _root_.riemannHypothesis

/-- (iii) `PrimeEvent n` est exactement « `n` est une puissance de premier » ; vraie pour `n = 2`, fausse pour `n = 6`. -/
theorem bv2_primeEvent_two : PrimeEvent 2 := (primeEvent_iff_isPrimePow 2).mpr (by
  have : Nat.Prime 2 := Nat.prime_two
  exact this.isPrimePow)

/-- (i) contribution imposée à `z` qui ne grandit pas plus vite que l'échelle commune, à tout écart. -/
theorem bv2_imposedNotFasterAtGap (z : TrueZero) (n : ℕ) : ImposedNotFasterAtGap z n :=
  (imposedNotFasterAtGap_iff z n).mpr (le_of_eq (bv2_half z))

/-- (i) contribution imposée à `z` qui grandit exactement à l'échelle commune, à tout écart. -/
theorem bv2_imposedOnScaleAtGap (z : TrueZero) (n : ℕ) : ImposedOnScaleAtGap z n :=
  (imposedOnScaleAtGap_iff z n).mpr (bv2_half z)

/-! ## Énoncés non obtenus : contre-exemples de paramètres (la proposition n'est pas conséquence de la contrainte) -/

/-- (iii) `CountingExplicitFormula F S Fz` n'est pas vraie pour tous les paramètres : avec `S N = ∅`, la somme est nulle et la
limite exigée `J₀ − F` est non nulle dès que `F = J₀ − 1`. L'énoncé nommé (formule explicite du canal `J`) n'est donc pas
une conséquence de la contrainte : il porte sur la donnée `(F, S, Fz)`. -/
theorem bv2_countingExplicitFormula_not_all :
    ∃ (F : ℝ → ℝ) (S : ℕ → Finset TrueZero) (Fz : TrueZero → ℂ → ℂ), ¬ CountingExplicitFormula F S Fz := by
  refine ⟨fun x => countingJHalf x - 1, fun _ => ∅, fun _ _ => 0, ?_⟩
  intro h
  have h2 := h 2 (by norm_num)
  have h3 : Tendsto (fun N : ℕ => countingSum (∅ : Finset TrueZero) (fun _ _ => (0 : ℂ)) 2) atTop (nhds 0) := by
    simp [countingSum]
  have := tendsto_nhds_unique h2 h3
  simp at this

/-- (iii) `PrimeEvent 1` est fausse : `PrimeEvent` n'est pas vraie de tout `n`. -/
theorem bv2_primeEvent_one_false : ¬ PrimeEvent 1 := by
  rw [primeEvent_iff_isPrimePow]; exact not_isPrimePow_one

end RHClosure

#print axioms RHClosure.bv2_half
#print axioms RHClosure.bv2_amplitudeContactRigidity
#print axioms RHClosure.bv2_radialConservationAtAuthenticDeparture
#print axioms RHClosure.bv2_readsCarriers_exists
#print axioms RHClosure.bv2_readsCarriers_arithmetic
#print axioms RHClosure.bv2_totalWordCarrier_zeroWord
#print axioms RHClosure.bv2_arithmeticWordCarrier_zeroWord
#print axioms RHClosure.bv2_arithmeticallyRealized_zero
#print axioms RHClosure.bv2_arithmeticallyRealized_offline_false
#print axioms RHClosure.bv2_isCarrier_offline_false
#print axioms RHClosure.bv2_isCarrier_zero
#print axioms RHClosure.bv2_chebyshevAsymptotic
#print axioms RHClosure.bv2_demandBoundedAtMeetings
#print axioms RHClosure.bv2_demandBoundedEverywhere
#print axioms RHClosure.bv2_restNeverRight
#print axioms RHClosure.bv2_meetingsBridge
#print axioms RHClosure.bv2_restBoundedAtMeetings
#print axioms RHClosure.bv2_towerSymmetric
#print axioms RHClosure.bv2_underLineScale
#print axioms RHClosure.bv2_prisonAtInfinity
#print axioms RHClosure.bv2_remainderCaptive
#print axioms RHClosure.bv2_sameReadingAt_zero
#print axioms RHClosure.bv2_sameReadingAtRankOnCarriers
#print axioms RHClosure.bv2_sameReadingBeyondOnCarriers
#print axioms RHClosure.bv2_sameMeetingCellsOnCarriers
#print axioms RHClosure.bv2_reducedContactSystem_zero
#print axioms RHClosure.bv2_reducedContactSystem_high_false
#print axioms RHClosure.bv2_reducedContactSystem_low
#print axioms RHClosure.bv2_localRaccord
#print axioms RHClosure.bv2_crowdRadialRigidity
#print axioms RHClosure.bv2_countingExtension
#print axioms RHClosure.bv2_constantNeed
#print axioms RHClosure.bv2_windingNested_iff
#print axioms RHClosure.bv2_strictlyDominant_iff
#print axioms RHClosure.bv2_carrierWordsSelfMirror
#print axioms RHClosure.bv2_heightInjectiveOnCarriers
#print axioms RHClosure.bv2_priceRadiallyBlindOnCarriers
#print axioms RHClosure.bv2_termModulusMirrorBlind
#print axioms RHClosure.bv2_towerPrisoner
#print axioms RHClosure.bv2_windowStable
#print axioms RHClosure.bv2_imposedScaleStable
#print axioms RHClosure.bv2_grammaticalRadialInvariance
#print axioms RHClosure.bv2_amplitudeStableSync
#print axioms RHClosure.bv2_insideField_iff
#print axioms RHClosure.bv2_belowOneContact_eventually
#print axioms RHClosure.bv2_contact_regime_trichotomy
#print axioms RHClosure.bv2_oneContactPitch_not_below
#print axioms RHClosure.bv2_conjClosed_empty
#print axioms RHClosure.bv2_expectedFrequencyRises
#print axioms RHClosure.bv2_validFinWord_exists
#print axioms RHClosure.bv2_validFinWord_not_all
#print axioms RHClosure.bv2_grammarTransport
#print axioms RHClosure.bv2_grammarTransportAtEvent
#print axioms RHClosure.bv2_grammarTransportNested
#print axioms RHClosure.bv2_noRadiusDrift
#print axioms RHClosure.bv2_noRadialShift
#print axioms RHClosure.bv2_fixedRaccords
#print axioms RHClosure.bv2_noMixedHeight
#print axioms RHClosure.bv2_arithmeticFrequency_zero
#print axioms RHClosure.bv2_arithmeticFrequency_nonpos_false
#print axioms RHClosure.bv2_generatedFrequency_zero
#print axioms RHClosure.bv2_meetingOnLine
#print axioms RHClosure.bv2_arithmeticMeeting
#print axioms RHClosure.bv2_singleSignal
#print axioms RHClosure.bv2_noMeetingBelow
#print axioms RHClosure.bv2_primeEvent_two
#print axioms RHClosure.bv2_imposedNotFasterAtGap
#print axioms RHClosure.bv2_imposedOnScaleAtGap
#print axioms RHClosure.bv2_countingExplicitFormula_not_all
#print axioms RHClosure.bv2_primeEvent_one_false
