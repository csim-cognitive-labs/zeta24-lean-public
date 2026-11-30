/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV6Fresh.Terminal.OnRegimeInduction
import RHV6Fresh.Terminal.ContactSensitivity
import RHV6Fresh.Terminal.ArrivalFiberHypotheses
import RHV6Fresh.Terminal.PrimeGapLedger
import RHV6Fresh.Terminal.CountingFieldContacts

/-!
# E211 — sondes d'induction du régime ON (module EXPÉRIMENTAL, hors du graphe de build)

Ce fichier est un INSTRUMENT DE DIAGNOSTIC (mission E208–E211, étapes E–G). Il n'est importé par aucun module de la
bibliothèque `RHV6Fresh` ; il est compilé seul par `lake env lean` et son journal (`e211_journal_compilateur.md`)
conserve les buts résiduels tels que Lean les écrit. Il contient VOLONTAIREMENT des buts non résolus (`unsolved goals`) ;
aucun `sorry`, aucun `admit`, aucun axiome. Il ne modifie aucun théorème validé.

Étape A (ancrage) : le premier zéro ON est démontré dans la chaîne (`anchor_canonical_one`, `Terminal/DemonstrationChain.lean`,
composé de `upperCountWithMultiplicity_fifteen` et `anchor_of_count_one`). Ce module ne peut pas importer la chaîne (elle
contient le but ouvert de la transmission, donc aucun `.olean`) : l'ancre est reçue en hypothèse nommée `h₁`, exactement
comme dans `radial_conservation_anchored`, et déchargée dans la chaîne par `anchor_canonical_one`.

Étape B (induction) : passage authentique `p : e → l` qui monte, départ ON, TOUT l'historique sous l'arrivée ON (`hHist`).
Étape C (cible) : trois formulations concurrentes, jamais ajoutées en hypothèse.
Étape D (réduction) : composition des résultats existants (profil du passage, contraintes de l'ancre, déficit de comptage,
fibres, `M^Z = M`, `EV + 1`, contacts, registre des écarts, parité des fibres, équivalence des sondes).
Étape E : chaque sonde se termine par `show <proposition non démontrée>` ; le compilateur émet `unsolved goals`.
-/

namespace RHV6Fresh

open RHV3Lean

/-- **Sonde 1 — conservation radiale.** But : `β_{n+1} = 1/2`. Réduction : côté haut exclu (`hLe`), négation `hBelow`,
puis toutes les conséquences acquises ; résidu `False`. -/
theorem probe_radial_conservation (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    rZeroRadialPosition p.zLaterMember = 1 / 2 := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  -- déficit nul et saturation strictement sous l'arrivée (historique ON)
  have hNoDeficitBelow : ∀ T : ℝ, T < rZeroHeight p.zLaterMember → zeroCountDeficit T = 0 := by
    intro T hT
    rw [zeroDefect_eq_zero_iff_noOffBelow]
    intro z hz
    exact hHist z (by rw [thm_zeroMemberPrecedes_iff_height_radial_lex]; left; exact lt_of_le_of_lt hz hT)
  -- premier membre canonique conservé dans le raccord ; profil du passage
  obtain ⟨hBottom, hT₁e, hT₁l, hField, hDomRatio, hRemoved, hRemovedSupport, hContacts₁, hPhases₁, hRelPhase⟩ :=
    anchor_constraints_at_passage h₁ p hE hL hV hOn
  obtain ⟨hMirror, hFixed, hLe, hSucc, hBond, hContacts, hEnvelope, hEvents, hCouplingIff⟩ :=
    engaged_passage_profile p hE hL hV hOn
  -- équivalence des trois sondes et parité de la fibre d'arrivée
  obtain ⟨hProbeCount, hProbeMirror, hCountFiber⟩ := regime_probes_equivalent p hV hL hHist
  have hFiberParity := offLine_fiber_contribution_even (rZeroHeight p.zLaterMember)
  have hStepFiber := passage_count_step_eq_fiber p hV
  have hDefectFiber := passage_lineDefect_eq_fiber p hV
  apply le_antisymm hLe
  by_contra h
  have hBelow : rZeroRadialPosition p.zLaterMember < 1 / 2 := lt_of_not_ge h
  -- conséquences de la rupture : miroir distinct après, déficit ≥ 2 à l'arrivée, λ > 1, passage sortant de même hauteur
  have hMirrorFollows := mirror_precedes (z := ⟨p.zLaterMember, hL⟩) hBelow
  have hMirrorNe := mirrorMember_ne (z := ⟨p.zLaterMember, hL⟩) hBelow
  have hDeficitAtArrival : 2 ≤ zeroCountDeficit (rZeroHeight p.zLaterMember) := by
    rw [zeroCountDeficit_eq]
    have h1 : 1 ≤ lowCount (rZeroHeight p.zLaterMember) := one_le_lowCount_of_low ⟨p.zLaterMember, hL⟩ le_rfl hBelow
    omega
  have hLowFiber := one_le_lowFiberCount_of_low ⟨p.zLaterMember, hL⟩ hBelow
  have hFiberTwo := two_le_fiberCount_of_low ⟨p.zLaterMember, hL⟩ hBelow
  have hLambda : 1 < radialFactor ⟨p.zLaterMember, hL⟩ := (radialFactor_gt_one_iff _).mpr hBelow
  obtain ⟨s, hsH, hCons⟩ := exists_fiberSuccessor (z := ⟨p.zLaterMember, hL⟩) hBelow
  have hq : HorizontalPassage ⟨p.zLaterMember, s.1, hCons⟩ := hsH.symm
  have hRankStep := rank_step_counts_members_not_heights ⟨p.zLaterMember, hL⟩ hBelow
  have hWe : lowCount (rZeroHeight p.zEarlierMember) = 0 := by
    have h0 := hNoDeficitBelow _ hV
    rw [zeroCountDeficit_eq] at h0; omega
  have hCountIff := count_step_iff_on_unique_simple p hV hL hWe
  have hContactGeometry := arrival_contact_geometry ⟨p.zLaterMember, hL⟩ hBelow.le
  have hGapEnvelopeLow := gap_envelope_le_onLine_of_low ⟨p.zLaterMember, hL⟩ (nZeroSourceIndex p.zLaterMember) hBelow.le
  show False

/-- **Sonde 2 — conservation du comptage.** But : `ΔN = ΔN₀`, c'est-à-dire `ΔD(T_e, T_l) = 0`. Réduction par la parité de
la fibre : `ΔD = 2·fibre_BASSE(T_l)` ; résidu : tout membre de hauteur exactement `T_l` est ON. -/
theorem probe_counting_conservation (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2) :
    lineDefect (rZeroHeight p.zEarlierMember) (rZeroHeight p.zLaterMember) = 0 := by
  have hL : 0 < rZeroHeight p.zLaterMember := lt_of_lt_of_le hE (passage_height_le p)
  have hWe : lowCount (rZeroHeight p.zEarlierMember) = 0 := by
    rw [lowCount_eq_zero_iff]
    intro z hz hβ
    exact absurd (hHist z (by rw [thm_zeroMemberPrecedes_iff_height_radial_lex]; left; exact lt_of_le_of_lt hz hV))
      (ne_of_lt hβ)
  have hStepFiber := passage_count_step_eq_fiber p hV
  have hOnStepFiber := passage_onCount_step_eq_fiber p hV
  have hOnFiberLine := onFiberCount_eq hL
  have hCountIff := count_step_iff_on_unique_simple p hV hL hWe
  have hDoubleOn := onLine_double_breaks_count_step p hV hL
  obtain ⟨hMirror, hFixed, hLe, hSucc, hBond, hContacts, hEnvelope, hEvents, hCouplingIff⟩ :=
    engaged_passage_profile p hE hL hV hOn
  -- réduction : ΔD = fibre − fibre_ON = 2·fibre_BASSE
  rw [passage_lineDefect_eq_fiber p hV, offLine_fiber_contribution_even]
  suffices hLowFiber : lowFiberCount (rZeroHeight p.zLaterMember) = 0 by rw [hLowFiber]; simp
  rw [lowFiberCount_eq_zero_iff]
  intro z hz
  -- z est à la hauteur de l'arrivée ; un membre bas à cette hauteur distinct de l ne précède pas l si β_z ≥ β_l
  have hzL : rZeroHeight z.1 = rZeroHeight p.zLaterMember := hz
  show rZeroRadialPosition z.1 = 1 / 2

/-- **Sonde 3 — conservation du miroir.** But : `mirror(z_{n+1}) = z_{n+1}`. Réduction : `mirror(l) = l ⟺ β_l = 1/2 ⟺`
point fixe `ρ = 1 − ρ̄` ; résidu : l'égalité du point fixe. -/
theorem probe_mirror_conservation (h₁ : rZeroRadialPosition (canonicalZero 1).1 = 1 / 2)
    (p : TZeroPassage) (hE : 0 < rZeroHeight p.zEarlierMember)
    (hV : VerticalPassage p) (hOn : rZeroRadialPosition p.zEarlierMember = 1 / 2)
    (hHist : ∀ w : TrueZero, PZeroMemberPrecedes w.1 p.zLaterMember → rZeroRadialPosition w.1 = 1 / 2)
    (hL : 0 < rZeroHeight p.zLaterMember) :
    mirrorMember ⟨p.zLaterMember, hL⟩ = ⟨p.zLaterMember, hL⟩ := by
  -- le miroir du départ est annulé (ON) ; hauteur et multiplicité du miroir de l'arrivée conservées
  have hDeparture := engaged_mirror_annulled (z := ⟨p.zEarlierMember, hE⟩) hOn
  have hMirrorHeight := mirrorMember_ordinate (⟨p.zLaterMember, hL⟩ : TrueZero)
  have hMirrorRadial := mirrorMember_radial (⟨p.zLaterMember, hL⟩ : TrueZero)
  have hMirrorMult := zetaZeroMultiplicity_mirrorPoint (⟨p.zLaterMember, hL⟩ : TrueZero).1.2
  obtain ⟨hProbeCount, hProbeMirror, hCountFiber⟩ := regime_probes_equivalent p hV hL hHist
  -- le miroir, s'il est distinct, est dans la fibre d'arrivée et la suit (ne la précède pas) ; côté haut déjà exclu
  have hLe := passage_entry_radial_le_half p hV
  rw [← hProbeMirror]
  refine (mirror_fixed_iff_onLine ⟨p.zLaterMember, hL⟩).mp ?_
  show zeroPoint (⟨p.zLaterMember, hL⟩ : TrueZero) = 1 - (starRingEnd ℂ) (zeroPoint ⟨p.zLaterMember, hL⟩)

end RHV6Fresh
