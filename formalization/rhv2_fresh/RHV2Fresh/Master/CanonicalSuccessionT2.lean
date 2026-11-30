/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV2Fresh.Master.CanonicalProvenance
import RHV2Fresh.Master.PassageRigidities

/-!
# RHV2 Fresh — canonical succession, and T2 produced from it (V4)

Authority order: `docs/RHV2_STRATEGIE_SEMANTIQUE.md`, then
`docs/RHV2_STRATEGIE_MATHEMATIQUE.md` (§24 corridor, §§45–46, §§61–62), then
`docs/RHV2_STRATEGIE_LEAN.md` (V4 §§L–M).

`Master/CanonicalProvenance.lean` reduced the master's provenance list to two
prime-side residuals, `order` and `nullity`.  This module reduces both — and the
empty corridor with them — to a **single prime-free geometric property of the
canonical zeta/Tower output**:

```text
PCanonicalSuccession O :
  along every genuine passage,  C_-(Z_later) = C_+(Z_earlier).
```

This is the master's "canonical succession": the terminal contact of a member is
the entry contact of the next.  It mentions no prime, no `primeCount`, no `psi`,
no `C3` and no rank, so it respects the causal order exactly.

## What succession buys, all proved here

```text
succession                -> order              (thm_succession_order)
succession + T1           -> empty corridor     (thm_succession_corridor_empty)
succession                -> no null passage    (thm_succession_no_null_passage)
succession                -> nullity, vacuously (thm_succession_nullity)
succession + T1           -> TPassageRigidities (canonicalPassageRigidities)
succession + T1           -> RiemannHypothesis  (riemannHypothesis_of_canonicalSuccession)
```

## The geometric core

`thm_succession_forces_same_member` is the new fact that makes all of this work.
If two members of the *same height* are joined by succession then

    T log C_+(A) = phi_A + (kappa_A + m_A) pi ,
    T log C_-(B) = phi_B + kappa_B pi ,

so `phi_A - phi_B` is an integer multiple of `pi`.  But every tangential phase
of a genuine member lies in `(0, pi/2)`, so that multiple is `0`, hence
`phi_A = phi_B`, hence `beta_A = beta_B`, hence `A = B`.

Two *distinct* members therefore can never be joined by succession at one
height — which is exactly the OFF configuration.  The terminal contradiction of
the masters is thereby obtained on the same real passage, with `order` and
`nullity` both produced rather than assumed.

No `sorry`, no `admit`, no new `axiom`.
-/

namespace RHV2Fresh

namespace TZetaCanonicalTowerOperator

/-! ## 1. The geometric core -/

/-- **Succession separates heights.**  Two genuine members of the same height
joined by canonical succession are the same member.

Only Tower geometry enters: the two contact phase equations, the bound
`0 < phi < pi/2`, and injectivity of the tangential phase in `beta`. -/
theorem thm_succession_forces_same_member
    (O : TZetaCanonicalTowerOperator)
    {zEarlier zLater : TUpperNonTrivialZetaZero}
    (hHeight : rZeroHeight zEarlier.1 = rZeroHeight zLater.1)
    (hJoin : O.contactMinus zLater = O.contactPlus zEarlier) :
    zEarlier = zLater := by
  have hPi : 0 < Real.pi := Real.pi_pos
  have hHeightPos : 0 < rZeroHeight zEarlier.1 := thm_towerHeight_positive zEarlier
  -- the two contact phase equations, read at the same height and same point
  have hPlus := O.contactPlus_phaseEquation zEarlier
  have hMinus := O.contactMinus_phaseEquation zLater
  have hHeightEq : O.height zLater = O.height zEarlier := hHeight.symm
  rw [hJoin, hHeightEq] at hMinus
  -- hence the two phases differ by an integer multiple of pi
  have hPhaseDiff :
      rTowerPhase zEarlier +
          ((O.kappa zEarlier : ℝ) + (O.span zEarlier : ℝ)) * Real.pi =
        rTowerPhase zLater + (O.kappa zLater : ℝ) * Real.pi := by
    have hA : O.phase zEarlier = rTowerPhase zEarlier := rfl
    have hB : O.phase zLater = rTowerPhase zLater := rfl
    rw [hA] at hPlus
    rw [hB] at hMinus
    linarith [hPlus, hMinus]
  set nShift : ℤ :=
    O.kappa zEarlier + (O.span zEarlier : ℤ) - O.kappa zLater with hnShift
  have hShiftEq :
      (nShift : ℝ) * Real.pi = rTowerPhase zLater - rTowerPhase zEarlier := by
    rw [hnShift]
    push_cast
    linarith [hPhaseDiff]
  -- every genuine phase lies strictly inside (0, pi/2)
  have hEarlierLow : 0 < rTowerPhase zEarlier := thm_rTowerPhase_positive zEarlier
  have hEarlierHigh : rTowerPhase zEarlier < Real.pi / 2 :=
    thm_rTowerPhase_lt_piDivTwo zEarlier
  have hLaterLow : 0 < rTowerPhase zLater := thm_rTowerPhase_positive zLater
  have hLaterHigh : rTowerPhase zLater < Real.pi / 2 :=
    thm_rTowerPhase_lt_piDivTwo zLater
  -- so the integer multiple is zero
  have hLt : (nShift : ℝ) < 1 := by nlinarith [hShiftEq, hPi]
  have hGt : (-1 : ℝ) < (nShift : ℝ) := by nlinarith [hShiftEq, hPi]
  have hZero : nShift = 0 := by
    have h1 : nShift < 1 := by exact_mod_cast hLt
    have h2 : (-1 : ℤ) < nShift := by exact_mod_cast hGt
    omega
  have hPhaseEq : rTowerPhase zEarlier = rTowerPhase zLater := by
    rw [hZero] at hShiftEq
    push_cast at hShiftEq
    linarith
  -- equal tangential phase at equal height forces equal radial position
  have hTan :=
    congrArg Real.tan hPhaseEq
  rw [thm_rTower_tan_phase_eq_height_over_radialPosition,
    thm_rTower_tan_phase_eq_height_over_radialPosition] at hTan
  have hBetaEarlier : 0 < rZeroRadialPosition zEarlier.1 :=
    thm_towerRadialPosition_positive zEarlier
  have hBetaLater : 0 < rZeroRadialPosition zLater.1 :=
    thm_towerRadialPosition_positive zLater
  rw [hHeight] at hTan
  have hHeightLaterPos : 0 < rZeroHeight zLater.1 := by
    rw [← hHeight]; exact hHeightPos
  have hBeta :
      rZeroRadialPosition zEarlier.1 = rZeroRadialPosition zLater.1 := by
    rw [div_eq_div_iff hBetaEarlier.ne' hBetaLater.ne'] at hTan
    exact (mul_left_cancel₀ hHeightLaterPos.ne' hTan).symm
  -- same height and same radial position: the same complex point
  exact Subtype.ext
    (lem_sameComplexSupport_sameNonTrivialZetaZero
      (Complex.ext hBeta hHeight))

/-! ## 2. Canonical succession as a property of the output -/

/-- **Canonical succession.**  Along every genuine passage of positive-height
endpoints, the later member's entry contact is the earlier member's terminal
contact.

Prime-free, count-free, `psi`-free, `C3`-free: a statement about the canonical
Tower output alone. -/
def PCanonicalSuccession (O : TZetaCanonicalTowerOperator) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    O.contactMinus (tUpperPassageLater E hLater) =
      O.contactPlus (tUpperPassageEarlier E hEarlier)

variable {O : TZetaCanonicalTowerOperator}

/-- **No genuine passage is null.**  A null passage has equal endpoint heights,
so succession would identify its two distinct endpoints. -/
theorem thm_succession_no_null_passage
    (hSucc : PCanonicalSuccession O)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    ¬ PZeroPassageRelationNull E := by
  intro hNull
  have hSameHeight :
      rZeroHeight (tUpperPassageEarlier E hEarlier).1 =
        rZeroHeight (tUpperPassageLater E hLater).1 :=
    (thm_zeroPassage_heightGap_zero_iff_sameHeight E).mp hNull
  have hSame :=
    O.thm_succession_forces_same_member hSameHeight (hSucc E hEarlier hLater)
  exact thm_zeroPassage_members_distinct E (congrArg Subtype.val hSame)

/-- **Strict positivity of the zero-side height gap**, derived. -/
theorem thm_succession_heightGap_positive
    (hSucc : PCanonicalSuccession O)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    0 < rZeroHeightGap E :=
  lt_of_le_of_ne (thm_zeroPassage_heightGap_nonnegative E)
    (Ne.symm (thm_succession_no_null_passage hSucc E hEarlier hLater))

/-! ## 3. The two residual transports, now derived -/

variable {hT1 : O.PCanonicalT1}

/-- **Order transport, derived.**  The earlier place does not pass the earlier
terminal contact, which succession identifies with the later entry contact,
which the later place strictly passes. -/
theorem thm_succession_order
    (hSucc : PCanonicalSuccession O)
    (P : TCanonicalPassageLocalization O hT1) :
    P.earlier.place < P.later.place := by
  have hEarlierHigh :
      ((c3 hT1 (tUpperPassageEarlier P.passage P.earlierPositive) : ℕ) : ℝ) ≤
        O.contactPlus (tUpperPassageEarlier P.passage P.earlierPositive) :=
    (c3_spec hT1 _).2.2
  have hLaterLow :
      O.contactMinus (tUpperPassageLater P.passage P.laterPositive) <
        ((c3 hT1 (tUpperPassageLater P.passage P.laterPositive) : ℕ) : ℝ) :=
    (c3_spec hT1 _).2.1
  have hJoin := hSucc P.passage P.earlierPositive P.laterPositive
  rw [hJoin] at hLaterLow
  have hReal :
      ((c3 hT1 (tUpperPassageEarlier P.passage P.earlierPositive) : ℕ) : ℝ) <
        ((c3 hT1 (tUpperPassageLater P.passage P.laterPositive) : ℕ) : ℝ) := by
    linarith
  exact_mod_cast hReal

/-- **Empty corridor, derived.**  A prime strictly between the two places would
have to lie in one of the two canonical cells, contradicting T1 there.

The two cells cover the whole interval because succession makes them share the
contact `C_+(A) = C_-(B)`. -/
theorem thm_succession_corridor_empty
    (hSucc : PCanonicalSuccession O)
    (P : TCanonicalPassageLocalization O hT1)
    {q : ℕ} (hq : Nat.Prime q)
    (hLeft : P.earlier.place < q) (hRight : q < P.later.place) :
    False := by
  set zA := tUpperPassageEarlier P.passage P.earlierPositive with hzA
  set zB := tUpperPassageLater P.passage P.laterPositive with hzB
  have hJoin : O.contactMinus zB = O.contactPlus zA :=
    hSucc P.passage P.earlierPositive P.laterPositive
  have hPlaceA : P.earlier.place = c3 hT1 zA := rfl
  have hPlaceB : P.later.place = c3 hT1 zB := rfl
  rw [hPlaceA] at hLeft
  rw [hPlaceB] at hRight
  have hLeftReal : ((c3 hT1 zA : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hLeft
  have hRightReal : (q : ℝ) < ((c3 hT1 zB : ℕ) : ℝ) := by exact_mod_cast hRight
  have hALow : O.contactMinus zA < ((c3 hT1 zA : ℕ) : ℝ) := (c3_spec hT1 zA).2.1
  have hBHigh : ((c3 hT1 zB : ℕ) : ℝ) ≤ O.contactPlus zB := (c3_spec hT1 zB).2.2
  by_cases hInA : (q : ℝ) ≤ O.contactPlus zA
  · -- q sits inside the earlier member's own cell, so q = C3(A)
    have hEq := prime_in_cell_eq_c3 hT1 zA hq (by linarith) hInA
    omega
  · -- otherwise q is past the shared contact, hence inside the later cell
    push Not at hInA
    have hBLow : O.contactMinus zB < (q : ℝ) := by rw [hJoin]; exact hInA
    have hBIn : (q : ℝ) ≤ O.contactPlus zB := by linarith
    have hEq := prime_in_cell_eq_c3 hT1 zB hq hBLow hBIn
    omega

/-- **Nullity transport, derived.**  Under succession no genuine passage is
null, so the nullity implication holds with an empty antecedent. -/
theorem thm_succession_nullity
    (hSucc : PCanonicalSuccession O)
    (P : TCanonicalPassageLocalization O hT1) :
    PZeroPassageRelationNull P.passage →
      P.earlier.place = P.later.place := by
  intro hNull
  exact absurd hNull
    (thm_succession_no_null_passage hSucc P.passage P.earlierPositive
      P.laterPositive)

/-! ## 4. The T2 producer -/

/-- The member-attached prime image of the canonical output. -/
noncomputable def canonicalC3Image
    (O : TZetaCanonicalTowerOperator) (hT1 : O.PCanonicalT1) :
    TMemberPrimeImage :=
  fun z => c3 hT1 z

/-- **T2, produced.**  For every genuine passage, the §23 rigidity object is
*constructed* from the canonical zeta/Tower output, T1, and canonical
succession.  There is no `hT2`, no `hEvent`, no `hRigidities`, no
`hAllPositive`, and no RH-equivalent premise: every field is discharged by a
theorem of this development. -/
noncomputable def canonicalPassageRigidities
    (hT1 : O.PCanonicalT1)
    (hSucc : PCanonicalSuccession O)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    TPassageRigidities (canonicalC3Image O hT1) E hEarlier hLater :=
  letI P : TCanonicalPassageLocalization O hT1 := ⟨E, hEarlier, hLater⟩
  { earlierEndpoint := P.earlier.place
    laterEndpoint := P.later.place
    earlierEndpoint_eq := rfl
    laterEndpoint_eq := rfl
    earlierIsPrime := prov_presence P.earlier
    laterIsPrime := prov_presence P.later
    orderPreserved := fun _ => thm_succession_order hSucc P
    corridorEmpty := fun _q hq hLeft hRight =>
      thm_succession_corridor_empty hSucc P hq hLeft hRight
    nullityPreserved := thm_succession_nullity hSucc P
    nonNullityPreserved := fun _ =>
      Nat.ne_of_lt (thm_succession_order hSucc P) }

/-! ## 5. Terminal composition: OFF contradiction and RH -/

/-- **The OFF contradiction, on the canonical output.**  A genuine off-critical
upper zero produces a same-height consecutive passage; succession forbids it. -/
theorem thm_canonicalSuccession_offUpperZero_impossible
    (hSucc : PCanonicalSuccession O)
    (zOffUpper : TOffCriticalLineUpperZero) : False := by
  obtain ⟨E, hEarlierFiber, hLaterFiber, _hDistinct, _hSameHeight,
      hGapZero, _hNull⟩ :=
    thm_offCriticalLineUpperZero_existsConsecutiveSameHeightPassage zOffUpper
  obtain ⟨hEarlierPositive, hLaterPositive⟩ :=
    offPassage_endpoints_positive' zOffUpper E hEarlierFiber hLaterFiber
  exact thm_succession_no_null_passage hSucc E hEarlierPositive hLaterPositive
    hGapZero

/-- Centrality of every genuine upper zero, from canonical succession alone. -/
theorem thm_canonicalSuccession_allUpperOnCriticalLine
    (hSucc : PCanonicalSuccession O)
    (zZero : TUpperNonTrivialZetaZero) :
    rZeroRadialPosition zZero.1 = 1 / 2 := by
  by_contra hOff
  exact thm_canonicalSuccession_offUpperZero_impossible hSucc ⟨zZero, hOff⟩

/-- **`RiemannHypothesis` from canonical succession alone.** -/
theorem riemannHypothesis_of_canonicalSuccession
    (hSucc : PCanonicalSuccession O) :
    RiemannHypothesis :=
  riemannHypothesis_of_allUpperNontrivialZetaZerosOnCriticalLine
    (thm_canonicalSuccession_allUpperOnCriticalLine hSucc)

/-- **`RiemannHypothesis` through the master's own terminal route**: succession
and T1 produce T2, T2 produces the OFF contradiction, and the OFF contradiction
produces centrality.  This is the composition the masters prescribe, with no
step received as a premise. -/
theorem riemannHypothesis_of_canonicalT1_and_succession
    (hT1 : O.PCanonicalT1)
    (hSucc : PCanonicalSuccession O) :
    RiemannHypothesis :=
  riemannHypothesis_of_rigidities (canonicalC3Image O hT1)
    (fun E hEarlier hLater =>
      canonicalPassageRigidities hT1 hSucc E hEarlier hLater)

/-! ## 6. The weak, realistic decomposition

`PCanonicalSuccession` above is an *exact* contact coincidence: it asks the
later member's entry contact to equal the earlier member's terminal contact.
That is a strong condition — it pins one real number on the later member's orbit
to a real number on the earlier member's orbit at *every* passage, which nothing
in the masters asserts and which the integrality of `kappa`, `m` does not supply
for free.  It is kept because it genuinely produces T2 and because
`thm_succession_forces_same_member` is the geometric fact that does the work.

The realistic decomposition weakens it to an inequality and separates what that
inequality does buy from what it does not.  Only the corridor needs geometry;
order and nullity are the two genuine residuals, and they are named
individually so that no module can receive them implicitly. -/

/-- **Canonical covering.**  Along every genuine passage the two canonical cells
leave no gap: the later entry contact does not exceed the earlier terminal
contact.  Prime-free, count-free, `psi`-free, `C3`-free. -/
def PCanonicalCovering (O : TZetaCanonicalTowerOperator) : Prop :=
  ∀ (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember),
    O.contactMinus (tUpperPassageLater E hLater) ≤
      O.contactPlus (tUpperPassageEarlier E hEarlier)

/-- Exact succession is the equality case of covering. -/
theorem thm_succession_covering
    (hSucc : PCanonicalSuccession O) : PCanonicalCovering O :=
  fun E hEarlier hLater => le_of_eq (hSucc E hEarlier hLater)

/-- **Empty corridor from covering alone.**  This is the part of §24 that is
pure geometry plus T1: a prime strictly between the two places must fall into
one of the two canonical cells, because covering leaves no gap between them.

No order hypothesis is used. -/
theorem thm_covering_corridor_empty
    (hCover : PCanonicalCovering O)
    (P : TCanonicalPassageLocalization O hT1)
    {q : ℕ} (hq : Nat.Prime q)
    (hLeft : P.earlier.place < q) (hRight : q < P.later.place) :
    False := by
  set zA := tUpperPassageEarlier P.passage P.earlierPositive with hzA
  set zB := tUpperPassageLater P.passage P.laterPositive with hzB
  have hCovering : O.contactMinus zB ≤ O.contactPlus zA :=
    hCover P.passage P.earlierPositive P.laterPositive
  have hPlaceA : P.earlier.place = c3 hT1 zA := rfl
  have hPlaceB : P.later.place = c3 hT1 zB := rfl
  rw [hPlaceA] at hLeft
  rw [hPlaceB] at hRight
  have hLeftReal : ((c3 hT1 zA : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hLeft
  have hRightReal : (q : ℝ) < ((c3 hT1 zB : ℕ) : ℝ) := by exact_mod_cast hRight
  have hALow : O.contactMinus zA < ((c3 hT1 zA : ℕ) : ℝ) := (c3_spec hT1 zA).2.1
  have hBHigh : ((c3 hT1 zB : ℕ) : ℝ) ≤ O.contactPlus zB := (c3_spec hT1 zB).2.2
  by_cases hInA : (q : ℝ) ≤ O.contactPlus zA
  · have hEq := prime_in_cell_eq_c3 hT1 zA hq (by linarith) hInA
    omega
  · push Not at hInA
    have hBLow : O.contactMinus zB < (q : ℝ) := by linarith
    have hBIn : (q : ℝ) ≤ O.contactPlus zB := by linarith
    have hEq := prime_in_cell_eq_c3 hT1 zB hq hBLow hBIn
    omega

/-- **T2 from the weak decomposition.**  Covering supplies the corridor; the two
remaining transports are supplied individually and non-nullity is derived from
order rather than assumed.

This is the exact residual interface: `hCover` is geometry, `hOrder` and
`hNullity` are the two statements the canonical output still owes. -/
noncomputable def canonicalPassageRigiditiesOfCovering
    (hT1 : O.PCanonicalT1)
    (hCover : PCanonicalCovering O)
    (hOrder :
      ∀ P : TCanonicalPassageLocalization O hT1,
        P.earlier.place < P.later.place)
    (hNullity :
      ∀ P : TCanonicalPassageLocalization O hT1,
        PZeroPassageRelationNull P.passage →
          P.earlier.place = P.later.place)
    (E : TZeroPassage)
    (hEarlier : 0 < rZeroHeight E.zZeroPassageEarlierMember)
    (hLater : 0 < rZeroHeight E.zZeroPassageLaterMember) :
    TPassageRigidities (canonicalC3Image O hT1) E hEarlier hLater :=
  letI P : TCanonicalPassageLocalization O hT1 := ⟨E, hEarlier, hLater⟩
  { earlierEndpoint := P.earlier.place
    laterEndpoint := P.later.place
    earlierEndpoint_eq := rfl
    laterEndpoint_eq := rfl
    earlierIsPrime := prov_presence P.earlier
    laterIsPrime := prov_presence P.later
    orderPreserved := fun _ => hOrder P
    corridorEmpty := fun _q hq hLeft hRight =>
      thm_covering_corridor_empty hCover P hq hLeft hRight
    nullityPreserved := hNullity P
    nonNullityPreserved := fun _ => Nat.ne_of_lt (hOrder P) }

/-- `RiemannHypothesis` from the weak decomposition. -/
theorem riemannHypothesis_of_covering_order_nullity
    (hT1 : O.PCanonicalT1)
    (hCover : PCanonicalCovering O)
    (hOrder :
      ∀ P : TCanonicalPassageLocalization O hT1,
        P.earlier.place < P.later.place)
    (hNullity :
      ∀ P : TCanonicalPassageLocalization O hT1,
        PZeroPassageRelationNull P.passage →
          P.earlier.place = P.later.place) :
    RiemannHypothesis :=
  riemannHypothesis_of_rigidities (canonicalC3Image O hT1)
    (fun E hEarlier hLater =>
      canonicalPassageRigiditiesOfCovering hT1 hCover hOrder hNullity
        E hEarlier hLater)

end TZetaCanonicalTowerOperator

/-! Surface audit. -/

#check @TZetaCanonicalTowerOperator.thm_succession_forces_same_member
#check @TZetaCanonicalTowerOperator.PCanonicalSuccession
#check @TZetaCanonicalTowerOperator.thm_succession_order
#check @TZetaCanonicalTowerOperator.thm_succession_corridor_empty
#check @TZetaCanonicalTowerOperator.canonicalPassageRigidities
#check @TZetaCanonicalTowerOperator.riemannHypothesis_of_canonicalT1_and_succession
#check @TZetaCanonicalTowerOperator.PCanonicalCovering
#check @TZetaCanonicalTowerOperator.thm_covering_corridor_empty
#check @TZetaCanonicalTowerOperator.canonicalPassageRigiditiesOfCovering
#check @TZetaCanonicalTowerOperator.riemannHypothesis_of_covering_order_nullity

end RHV2Fresh
