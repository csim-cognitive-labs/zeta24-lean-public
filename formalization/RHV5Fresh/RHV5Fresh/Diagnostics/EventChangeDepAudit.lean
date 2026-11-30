/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.HeightEventCell
import RHV5Fresh.Off.MirrorOrientation
import RHV5Fresh.Off.OrientedCell
import RHV5Fresh.Off.HistoricalCellRecovery
import RHV5Fresh.Off.TowerStageProducer
import RHV5Fresh.Diagnostics.P0P3DepAudit

/-!
# Certificat de dépendances — première mâchoire et classification du constat OFF

* `thm_trap_expectedMinimum`, `thm_expectedMinimum_ge_nextPrime`, `thm_expectedMinimum_cases`
  (`Event/ExpectedMinimum`) : clôture sans constante OFF (`PIsOffCriticalLine`, `OffCritical`,
  `trueOffMirror`), sans RH, sans terminal, sans `P...Law`, sans `sorryAx`. Les modules
  `Off.PassageArithmetic`/`Off.PassageRoles` sont touchés (ils hébergent `canonicalState`) ;
  le contrôle porte sur les constantes, pas sur le préfixe de module.
* `thm_sameHeight_canonical_trichotomy`, `thm_sameHeight_canonical_noProgression_iff`,
  `thm_sameHeight_canonical_offReading_scope` (`Off/EventChangeConstat`) : clôture sans RH,
  sans terminal, sans `P...Law`, sans `sorryAx` (la même-hauteur est une hypothèse locale du
  couple, aucune constante OFF n'entre). Le seul objet de `Bridge/CellExit` dans la clôture
  est la définition `PSameRung` (via `thm_sameHeight_sameRung_noProgression`), pas la loi :
  on interdit `PCellExit`/`PCellExitLaw`, pas le module.
* `thm_off_passage_two_jaws`, `thm_off_conservedRung_*`, `thm_off_passage_residual`
  (`Off/EventChangeContradiction`) : phase OFF — `PIsOffCriticalLine` et le passage extrait
  (`Off.TrapApplication` → `Terminal.Universalization`, `riemannHypothesis_of_rhv4_…`) entrent
  légitimement ; on interdit `RiemannHypothesis` comme constante, toute `P...Law`,
  `ConditionalRH`, `sorryAx`, `M1_pair`.
* `thm_sameHeight_axialIncidence_*`, `thm_off_axialIncidence_*` (`Off/AxialIncidenceReading`) :
  lecture « cellule axiale » (cellule de `b` contenant `C⁺(a,k*(a))`), mêmes interdits.
* `thm_selector_carries_occurrence_iff`, `thm_incidence_gt_one_iff`, `thm_firstRung_prime_free`,
  `thm_off_selector_scope` (`Off/GeometricSelectorScope`) : portée de tout sélecteur
  d'adresse (géométrique ou non), mêmes interdits.
-/

open Lean Elab Command RHV5Fresh.DepAudit

def forbiddenEventChange : List String :=
  ["PIsOffCriticalLine", "OffCritical", "trueOffMirror", "RiemannHypothesis", "S7S8Scope",
   "FibreOccurrenceLaw", "CellExitLaw", "ProgressionLaw", "Terminal", "ConditionalRH",
   "sorryAx", "SameEventRaccord", "Event.Transport", "PCellExit", "PCellExitLaw",
   "Bridge.FibreOccurrence", "Bridge.InterMemberProgression", "M1_pair"]

elab "#dep_audit_eventchange " ids:ident* : command => do
  let env ← getEnv
  let roots ← ids.toList.mapM fun (id : TSyntax `ident) => do
    let cs ← liftCoreM (realizeGlobalConst id)
    pure cs.head!
  let cl := depClosure env roots
  let mut bad : Array (Name × String) := #[]
  let mut mods : NameSet := {}
  for n in cl.toList do
    match env.getModuleFor? n with
    | some m =>
      if m.toString.startsWith "RHV" then
        mods := mods.insert m
        for f in forbiddenEventChange do
          if (n.toString.splitOn f).length > 1 then bad := bad.push (n, f)
          if (m.toString.splitOn f).length > 1 then bad := bad.push (n, s!"module:{f}")
    | none =>
      if n == ``sorryAx then bad := bad.push (n, "sorryAx")
  let mods5 := mods.toList.filter fun m => m.toString.startsWith "RHV5"
  logInfo m!"roots = {roots}\nconstants in closure = {cl.size}\n\
    RHV5 modules touched = {mods5}\nforbidden hits = {bad}"

-- première mâchoire (sans OFF)
#dep_audit_eventchange RHV5Fresh.thm_trap_expectedMinimum
  RHV5Fresh.thm_expectedMinimum_ge_nextPrime RHV5Fresh.thm_expectedMinimum_cases
-- classification du constat OFF sur les états canoniques
#dep_audit_eventchange RHV5Fresh.thm_sameHeight_canonical_trichotomy
  RHV5Fresh.thm_sameHeight_canonical_noProgression_iff
  RHV5Fresh.thm_sameHeight_canonical_offReading_scope
  RHV5Fresh.thm_canonicalState_reads_own_index

-- phase OFF : deux mâchoires composées, résidu exact
def forbiddenOffPhase : List String :=
  ["RiemannHypothesis", "FibreOccurrenceLaw", "CellExitLaw", "ProgressionLaw", "ConditionalRH",
   "sorryAx", "PCellExit", "PCellExitLaw", "Bridge.FibreOccurrence", "M1_pair", "Pending"]

elab "#dep_audit_offphase " ids:ident* : command => do
  let env ← getEnv
  let roots ← ids.toList.mapM fun (id : TSyntax `ident) => do
    let cs ← liftCoreM (realizeGlobalConst id)
    pure cs.head!
  let cl := depClosure env roots
  let mut bad : Array (Name × String) := #[]
  for n in cl.toList do
    match env.getModuleFor? n with
    | some m =>
      if m.toString.startsWith "RHV" then
        for f in forbiddenOffPhase do
          if (n.toString.splitOn f).length > 1 then bad := bad.push (n, f)
          if (m.toString.splitOn f).length > 1 then bad := bad.push (n, s!"module:{f}")
    | none =>
      if n == ``sorryAx then bad := bad.push (n, "sorryAx")
  logInfo m!"roots = {roots}\nconstants in closure = {cl.size}\nforbidden hits = {bad}"

#dep_audit_offphase RHV5Fresh.thm_off_passage_two_jaws
  RHV5Fresh.thm_off_conservedRung_dichotomy
  RHV5Fresh.thm_off_conservedRung_read_iff_sameCanonicalAddress
  RHV5Fresh.thm_off_conservedRung_conflict_iff_false
  RHV5Fresh.thm_off_conservedRung_forces_plural
  RHV5Fresh.thm_off_passage_residual
#dep_audit_offphase RHV5Fresh.thm_sameHeight_axialIncidence_address
  RHV5Fresh.thm_sameHeight_axialIncidence_place
  RHV5Fresh.thm_off_axialIncidence_reads_at_least_previous
  RHV5Fresh.thm_off_axialIncidence_dichotomy RHV5Fresh.thm_off_axialIncidence_scope
#dep_audit_offphase RHV5Fresh.thm_countingAddress_unique
  RHV5Fresh.thm_selector_carries_occurrence_iff RHV5Fresh.thm_incidence_gt_one_iff
  RHV5Fresh.thm_firstRung_prime_free RHV5Fresh.thm_originSelector_not_carrying
  RHV5Fresh.thm_off_selector_scope
#dep_audit_offphase RHV5Fresh.thm_sameHeight_phaseShift_lt_arctan_inv
  RHV5Fresh.thm_sameRung_logShift_plus_lt_inv_sq RHV5Fresh.thm_sameRung_gain_window
  RHV5Fresh.thm_sameRung_point_persists RHV5Fresh.thm_sameHeight_heightEventState_samePrime
  RHV5Fresh.thm_heightEventState_eq_canonicalState_of_noFibreLater
  RHV5Fresh.thm_offPair_member_reading_ne_heightEvent_reading
-- sens inversé au miroir : orientation, atteinte vers l'avant impossible, portée
#dep_audit_offphase RHV5Fresh.thm_mirrorPhaseDisplacement_neg_iff
  RHV5Fresh.thm_mirrorPhaseDisplacement_antisymm RHV5Fresh.thm_mirrorPhaseDisplacement_abs_lt_inv_sq
  RHV5Fresh.thm_sameHeight_later_behind RHV5Fresh.thm_sameHeight_later_cannot_reach_forward
  RHV5Fresh.thm_sameHeight_later_gain_backward RHV5Fresh.thm_sameHeight_later_loss_top
  RHV5Fresh.thm_sameHeight_nextPrime_unreachable_sameStage
  RHV5Fresh.thm_sameHeight_sameStage_countedPlace_le RHV5Fresh.thm_offPair_reversed_sense
  RHV5Fresh.thm_sameHeight_sameStage_reading_singleton_false
  RHV5Fresh.thm_sameHeight_sameStage_reading_plural_consistent
-- cellule orientée, lecture par franchissement, conservation OFF, soudure et portée
#dep_audit_offphase RHV5Fresh.thm_towerSense_mirror RHV5Fresh.thm_towerSense_zero_iff
  RHV5Fresh.thm_offMirror_contacts_inverted RHV5Fresh.thm_oriented_algebraic_interval
  RHV5Fresh.thm_sameHeight_passage_within_stage RHV5Fresh.thm_orientedReading_mono
  RHV5Fresh.thm_sameHeight_later_orientedReading_le_of_le
  RHV5Fresh.thm_off_mirror_orientedReading_le RHV5Fresh.thm_edgeRank_occurrence
  RHV5Fresh.thm_oriented_weld_sameStage_false RHV5Fresh.thm_off_mirror_weld_false
  RHV5Fresh.thm_oriented_route_scope
-- récupération de la cellule historique E44/E45/E60 : incidences, conjugaison, miroir, branche
#dep_audit_offphase RHV5Fresh.thm_historicalContact_eq_contactMinusAt
  RHV5Fresh.thm_historical_origin_cell RHV5Fresh.thm_historical_origin_cell_prime_free
  RHV5Fresh.thm_historicalContact_conj_swap RHV5Fresh.thm_conj_cell_eq_swapped_contacts
  RHV5Fresh.thm_historical_mirror_translation RHV5Fresh.thm_mirror_not_swap
  RHV5Fresh.thm_historicalBranch_eq_countingAddress
  RHV5Fresh.thm_historicalBranch_occurrence_eq_canonicalAddress
  RHV5Fresh.thm_historicalAssertion_eq_canonicalAddress
  RHV5Fresh.thm_e60_common_pivot_presupposes_collision
-- producteur d'étage intrinsèque : graduation, règle, miroir en unités d'étage, cible §9
#dep_audit_offphase RHV5Fresh.thm_stageQuantum_eq_logStep RHV5Fresh.thm_tower_inversion_height
  RHV5Fresh.thm_tower_inversion_beta RHV5Fresh.thm_towerStageOf_contactPlus
  RHV5Fresh.thm_towerStageOf_origin RHV5Fresh.thm_stageDisplacement_eq
  RHV5Fresh.thm_stageDisplacement_abs_lt RHV5Fresh.thm_stageDisplacement_abs_lt_one
  RHV5Fresh.thm_towerStageOf_mirror_contact_le RHV5Fresh.thm_towerStageOf_mirror_contact_gt
  RHV5Fresh.thm_towerStageOf_occurrence RHV5Fresh.thm_pointProducer_carries_iff
  RHV5Fresh.thm_contactProducer_carries_iff RHV5Fresh.thm_stage_target_false
  RHV5Fresh.thm_stage_target_iff_onLine RHV5Fresh.thm_reversedReading_antitone
  RHV5Fresh.thm_reversed_numbering_weld_false RHV5Fresh.thm_reversed_numbering_route_scope

#print axioms RHV5Fresh.thm_trap_expectedMinimum
#print axioms RHV5Fresh.thm_sameHeight_canonical_trichotomy
#print axioms RHV5Fresh.thm_sameHeight_canonical_noProgression_iff
#print axioms RHV5Fresh.thm_sameHeight_canonical_offReading_scope
#print axioms RHV5Fresh.thm_off_passage_two_jaws
#print axioms RHV5Fresh.thm_off_conservedRung_conflict_iff_false
#print axioms RHV5Fresh.thm_off_conservedRung_forces_plural
#print axioms RHV5Fresh.thm_off_passage_residual
#print axioms RHV5Fresh.thm_off_axialIncidence_scope
#print axioms RHV5Fresh.thm_off_selector_scope
#print axioms RHV5Fresh.thm_firstRung_prime_free
#print axioms RHV5Fresh.thm_sameRung_point_persists
#print axioms RHV5Fresh.thm_sameHeight_heightEventState_samePrime
#print axioms RHV5Fresh.thm_offPair_member_reading_ne_heightEvent_reading
#print axioms RHV5Fresh.thm_offPair_reversed_sense
#print axioms RHV5Fresh.thm_sameHeight_sameStage_reading_singleton_false
#print axioms RHV5Fresh.thm_off_mirror_orientedReading_le
#print axioms RHV5Fresh.thm_off_mirror_weld_false
#print axioms RHV5Fresh.thm_oriented_route_scope
#print axioms RHV5Fresh.thm_historicalContact_conj_swap
#print axioms RHV5Fresh.thm_mirror_not_swap
#print axioms RHV5Fresh.thm_e60_common_pivot_presupposes_collision
#print axioms RHV5Fresh.thm_tower_inversion_beta
#print axioms RHV5Fresh.thm_towerStageOf_mirror_contact_gt
#print axioms RHV5Fresh.thm_stage_target_iff_onLine
#print axioms RHV5Fresh.thm_reversed_numbering_weld_false
