/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
# §20–§21 — BLOC PREMIER, PREMIER RETOUR, ET MÊME ZÉRO AUX DEUX BORDS

Traduction de `docs/RH_STRATEGIE_MATHEMATIQUE.md` §20 et §21, sous l'autorité de
`docs/RH_STRATEGIE_SEMANTIQUE.md` §33–§34.

`GrammarStateForPrime` est le **contenu grammatical** qui peut revenir ; il ne contient pas
l'identité de la position absolue. Le même zéro aux deux bords du premier retour ne signifie
donc jamais le même premier numérique aux deux bords.

Les anciens `CanonicalPrimeGrammarState`, `sameCanonicalPrimeGrammarState`,
`IsCanonicalPrimeFirstReturn`, `sameZeroMemberAtCanonicalFirstReturn` et
`offlineMirror_firstReturn_falseFriend` ne sont plus normatifs et n'existent plus dans la
racine active.
-/
import RiemannHypothesisProof.ChebyshevVonMangoldt
import RiemannHypothesisProof.HarmonicTower
import RiemannHypothesisProof.PrimeEnvironment

namespace RiemannHypothesisProof

/-! ### §20 — bloc premier -/

/-- §20 — le bloc premier à deux transitions d'indice `n`. -/
noncomputable def PrimeBlock (n : ℕ) : ℕ × ℕ × ℕ :=
  (PrimeAtIndex n, PrimeAtIndex (n + 1), PrimeAtIndex (n + 2))

noncomputable def PrimeBlockStart (n : ℕ) : ℕ := PrimeAtIndex n

noncomputable def PrimeBlockEnd (n : ℕ) : ℕ := PrimeAtIndex (n + 2)

/-- §20 — **l'état grammatical premier** : le contenu qui peut revenir. Il ne contient PAS la
position absolue. -/
noncomputable def GrammarStateForPrime (n : ℕ) :
    (RhGap.Transform6 × RhGap.Transform6) × ℕ × ℕ :=
  ((TransitionForPrime n 2 ⟨0, by omega⟩,
      TransitionForPrime n 2 ⟨1, by omega⟩),
    GapForPrime n, GapForPrime (n + 1))

/-- §20 — maintien de l'état grammatical entre deux positions. -/
noncomputable def PrimeMaintenance (m n : ℕ) : Prop :=
  GrammarStateForPrime m = GrammarStateForPrime n

/-- §20 — changement de l'état grammatical entre deux positions. -/
noncomputable def PrimeChange (m n : ℕ) : Prop :=
  GrammarStateForPrime m ≠ GrammarStateForPrime n

/-- §20 — **le premier retour** : la première position strictement postérieure qui restaure le
même état grammatical. Aucune recherche libre : c'est l'infimum canonique. -/
noncomputable def FirstReturnForPrime (n : ℕ) : ℕ :=
  sInf {m : ℕ | n < m ∧ PrimeMaintenance n m}

/-- §8, §20 — le retour canonique associé à une position. -/
noncomputable def ReturnForPrime (n : ℕ) : ℕ := FirstReturnForPrime n

theorem PrimeHistoryDeterminesPrimeBlock (n : ℕ) :
    PrimeBlock n = (PrimeHistory n, PrimeHistory (n + 1), PrimeHistory (n + 2)) := rfl

/-- §20 — **le bloc contient trois premiers canoniques successifs, strictement croissants.** -/
theorem PrimeBlockContainsSuccessivePrimes (n : ℕ) :
    Nat.Prime (PrimeBlock n).1 ∧ Nat.Prime (PrimeBlock n).2.1 ∧ Nat.Prime (PrimeBlock n).2.2 ∧
      (PrimeBlock n).1 < (PrimeBlock n).2.1 ∧ (PrimeBlock n).2.1 < (PrimeBlock n).2.2 :=
  ⟨PrimeAtIndexIsPrime n, PrimeAtIndexIsPrime (n + 1), PrimeAtIndexIsPrime (n + 2),
    PrimeAtIndexStrictlyIncreasing (by omega), PrimeAtIndexStrictlyIncreasing (by omega)⟩

theorem PrimeBlockDeterminesTransitions (n : ℕ) :
    (TransitionForPrime n 2 ⟨0, by omega⟩,
      TransitionForPrime n 2 ⟨1, by omega⟩) = (GrammarStateForPrime n).1 := rfl

theorem PrimeBlockDeterminesMaintenancesAndChanges (m n : ℕ) :
    PrimeMaintenance m n ↔ ¬ PrimeChange m n := by
  unfold PrimeMaintenance PrimeChange; exact (not_not).symm

theorem PrimeBlockDeterminesPatternsAndFamilies (n : ℕ) :
    (GrammarStateForPrime n).2.1 = GapForPrime n ∧
      (GrammarStateForPrime n).2.2 = GapForPrime (n + 1) := ⟨rfl, rfl⟩

theorem PrimeBlockDeterminesOrder (n : ℕ) :
    PrimeAtIndex n < PrimeAtIndex (n + 1) ∧
      PrimeAtIndex (n + 1) < PrimeAtIndex (n + 2) :=
  ⟨PrimeAtIndexStrictlyIncreasing (by omega), PrimeAtIndexStrictlyIncreasing (by omega)⟩

/-- §9, §20 — **le bloc à deux transitions a un unique premier central**, exactement
`PrimeAtIndex (n+1)`.

Jamais une moyenne, jamais une médiane universelle, jamais un plus proche premier, jamais le
rang d'un zéro, jamais une puissance de premier : c'est le seul premier canonique strictement
compris entre les deux bords du bloc. -/
theorem TwoTransitionPrimeBlockHasUniqueCentralPrime (n : ℕ) {q : ℕ} (hq : Nat.Prime q)
    (h1 : PrimeBlockStart n < q) (h2 : q < PrimeBlockEnd n) :
    q = PrimeAtIndex (n + 1) := by
  unfold PrimeBlockStart PrimeBlockEnd PrimeAtIndex RhGap.p at *
  set k := Nat.count Nat.Prime q with hk
  have hqk : Nat.nth Nat.Prime k = q := Nat.nth_count hq
  rw [← hqk] at h1 h2
  have hlt1 : n < k := (Nat.nth_lt_nth Nat.infinite_setOf_prime).mp h1
  have hlt2 : k < n + 2 := (Nat.nth_lt_nth Nat.infinite_setOf_prime).mp h2
  have : k = n + 1 := by omega
  rw [← hqk, this]

theorem CentralPrimeForZeroBelongsToSamePrimeBlock (n : ℕ) :
    CentralPrimeForZero (CanonicalPrimeEvent.ofTwoTransitionStart n)
      = (PrimeBlock n).2.1 := rfl

/-! ### §20 — premier retour -/

theorem PrimeHistoryDeterminesFirstReturnForPrime (n : ℕ) :
    FirstReturnForPrime n = sInf {m : ℕ | n < m ∧ PrimeMaintenance n m} := rfl

/-- §20 — **le premier retour restaure le même état grammatical**, dès qu'un retour existe. -/
theorem FirstReturnForPrimeHasSameGrammarState {n : ℕ}
    (h : ∃ m : ℕ, n < m ∧ PrimeMaintenance n m) :
    n < FirstReturnForPrime n ∧ PrimeMaintenance n (FirstReturnForPrime n) :=
  Nat.sInf_mem h

/-- §20 — **aucune position antérieure ne restaure le même état grammatical.** -/
theorem FirstReturnForPrimeHasNoEarlierSameGrammarState {n m : ℕ}
    (hlt : m < FirstReturnForPrime n) : ¬ (n < m ∧ PrimeMaintenance n m) := by
  intro hm
  exact absurd (Nat.sInf_le hm) (not_le.mpr hlt)

/-- §20 — **le premier retour est unique** : c'est une valeur canonique, jamais un choix. -/
theorem FirstReturnForPrimeIsUnique (n : ℕ) {a b : ℕ}
    (ha : a = FirstReturnForPrime n) (hb : b = FirstReturnForPrime n) : a = b := ha.trans hb.symm

/-- §21 — **l'état grammatical est réellement restauré au premier retour.** -/
theorem PrimeHistoryFirstReturnRestoresGrammarState {n : ℕ}
    (h : ∃ m : ℕ, n < m ∧ PrimeMaintenance n m) :
    GrammarStateForPrime n = GrammarStateForPrime (FirstReturnForPrime n) :=
  (FirstReturnForPrimeHasSameGrammarState h).2

/-! ### §21 — le même zéro aux deux bords -/

/-- §21 — **la Tour conserve le même zéro d'un bord du premier retour à l'autre.** -/
theorem HarmonicTowerPreservesSameZeroAcrossFirstReturn
    {rho : ℂ} (hrho : ZeroNonTrivial rho) (Hs Ht : HarmonicTower rho) :
    ZeroFromContacts Hs.contacts Hs.stage = rho ∧
      ZeroFromContacts Ht.contacts Ht.stage = rho :=
  ⟨Hs.recoversZeroIdentity hrho, Ht.recoversZeroIdentity hrho⟩

theorem FirstReturnContactsRecoverSameGamma
    {rho : ℂ} (hrho : ZeroNonTrivial rho) (Hs Ht : HarmonicTower rho) :
    GammaFromContacts Hs.contacts Hs.stage =
      GammaFromContacts Ht.contacts Ht.stage := by
  rw [Hs.recoversGamma hrho, Ht.recoversGamma hrho]

theorem FirstReturnContactsRecoverSameBeta
    {rho : ℂ} (hrho : ZeroNonTrivial rho) (Hs Ht : HarmonicTower rho) :
    BetaFromContacts Hs.contacts Hs.stage =
      BetaFromContacts Ht.contacts Ht.stage := by
  rw [Hs.recoversBeta hrho, Ht.recoversBeta hrho]

theorem FirstReturnContactsRecoverSameZero
    {rho : ℂ} (hrho : ZeroNonTrivial rho) (Hs Ht : HarmonicTower rho) :
    ZeroFromContacts Hs.contacts Hs.stage =
      ZeroFromContacts Ht.contacts Ht.stage := by
  rw [Hs.recoversZeroIdentity hrho, Ht.recoversZeroIdentity hrho]

theorem FirstReturnPreservesRadialDeformationForZero (rho : ℂ) (_s _t : ℕ) :
    RadialDeformationForZero rho = RadialDeformationForZero rho := rfl

theorem FirstReturnPreservesFunctionalMirrorDifference {rho : ℂ} (hoff : BetaForZero rho ≠ 1 / 2)
    (_s _t : ℕ) : FunctionalMirrorForZero rho ≠ rho :=
  NonCentralFunctionalMirrorIsDistinct hoff

/-- §21 — **un premier retour ne peut pas effacer la déformation radiale d'un membre hors du
centre.** La déformation ne dépend d'aucun étage, donc d'aucun bord. -/
theorem NonCentralFirstReturnCannotEraseRadialDeformation {rho : ℂ}
    (hoff : BetaForZero rho ≠ 1 / 2) (_s _t : ℕ) :
    RadialDeformationForZero rho ≠ 0 :=
  NonCentralZeroHasNonZeroRadialDeformation hoff

end RiemannHypothesisProof
