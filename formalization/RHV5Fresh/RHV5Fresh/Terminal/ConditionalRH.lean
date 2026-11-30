/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RHV5Fresh.Off.StateSeparation
import RHV5Fresh.Off.OffSameHeightPassage
import RHV5Fresh.Terminal.Universalization
import RHV5Fresh.Bridge.FibreOccurrence
import RHV5Fresh.Off.OffGrammaticalProgression
import RHV5Fresh.Off.PassageRoles
import RHV5Fresh.Off.PassageArithmetic
import RHV5Fresh.Off.PassageDichotomy
import RHV5Fresh.Off.PassageTravel

/-!
# RHV5Fresh — terminal conditionnel (maître sémantique V2, étape A15)

Le terminal est **conditionnel** à une seule hypothèse nommée, `PCellExitLaw`
(`Bridge/CellExit.lean`), portée dans la signature de chaque théorème. Aucun
`sorry`, aucun axiome, aucun module `Pending`, aucune borne `π/T` inter-Tours,
aucun `D_prime` : la contradiction locale (A14) oppose, sur le **même passage
authentique** et les **mêmes états**, la sortie de cellule (loi) à
l'entrelacement de même hauteur au même barreau (géométrie).

Transformation du 2026-09-18 (A22) : la prémisse terminale devient la **loi de
fibre** `PFibreOccurrenceLaw` (`Bridge/FibreOccurrence.lean`) — la fibre de hauteur
porte l'occurrence `M^Z = M`. Le terminal `riemannHypothesis_of_fibreOccurrenceLaw`
la compose avec l'unicité M9 de l'occurrence (compilée) et le miroir OFF (compilé).
L'ancien terminal sous `PCellExitLaw` est conservé, non supprimé.

Correction du 2026-09-18 (A24) : `thm_fibreOccurrenceLaw_iff_riemannHypothesis`
montre que la loi de fibre est RH reformulée ; A22 **sort de la route normative**
(conservée ici comme diagnostic).

Suppression du 2026-09-18 (A25) : la loi `PGrammaticalProgressionLaw` (A24) est
**supprimée** et **aucune loi ne la remplace**. La composition inconditionnelle de
`thm_chain_progression` avec les deux cas exhaustifs A24 a été tentée
(`Off/OffGrammaticalProgression.lean` §6) : le seul terme manquant est
`chainAddress z = chainAddress w`, réfuté par `thm_sameHeight_chain_addressAdvance`
(`thm_composition_residue`, `thm_composition_compatible`). Ce module ne contient
donc **aucun terminal normatif** : `riemannHypothesis_of_cellExitLaw` et
`riemannHypothesis_of_fibreOccurrenceLaw` restent compilés, non normatifs, et
`thm_noSameHeightPassage_of_riemannHypothesis` reste comme fait inconditionnel
sous RH.

Correction architecturale du 2026-09-18 (A26, `Off/PassageRoles.lean`) : les rôles
observation / événement / transition / réception sont séparés ; `chainState w` est
un état de réception. Avec les rôles séparés, la composition « dichotomie OFF ×
progression » laisse exactement le but `syncState S w = receptionState S w`, pour
tout état d'observation `S` de `z`, réfuté par `thm_sameHeight_sync_ne_reception`
(plus généralement, tout état progressé de `w` est strictement au-dessus du
barreau de `S` : `thm_sameHeight_progression_addressGt`). Aucun terminal
inconditionnel ne compile ; rien n'est posé.

Audit et raccordement du 2026-09-18 (A27, `Off/PassageArithmetic.lean`) : l'objet
arithmétique du passage est `passageEvent hc` (bornes = occurrences `M^Z = M` des
deux membres, direction canonique `+1`). Le terminal sur cet objet laisse deux buts,
`countedPlace (towerStateAt a (canonicalAddress a)) = n + 1` et
`occ b ≤ contactPlusAt b (canonicalAddress a)`, dont la conjonction est réfutée pour
tout barreau à même hauteur (`thm_sameHeight_passageEvent_residue`). Aucun terminal
inconditionnel ne compile ; rien n'est posé.

Route simplifiée du 2026-09-18 (A28, `Off/PassageDichotomy.lean`) : progression
canonique intrinsèque (`thm_canonical_progression`) contre dichotomie locale A24.
Les deux branches se ferment sous le pont « au barreau `k`, `z` engage au plus
l'événement du passage et `w` a atteint son occurrence »
(`thm_caseA_vs_canonical`, `thm_caseB_vs_canonical`, `thm_off_localRead_vs_canonical`) ;
ce pont est réfuté à tout barreau par la seule géométrie OFF
(`thm_sameHeight_bridge_refuted`) et, lu sur deux barreaux, il est satisfait et
progressif (`thm_sameHeight_twoRung_read_lt`, `thm_sameHeight_localRead_exists`).
Résidu exact : `thm_a28_residue`. Aucun terminal inconditionnel ne compile ; rien n'est posé.

Route A29 (2026-09-18, `Off/PassageTravel.lean`) : le « même barreau » est retiré du
terminal. La progression `j < k` est traduite en voyage de Tour (barreaux parcourus,
déplacement logarithmique avec terme de phase, contacts entrelacés, premiers rencontrés,
adresses canoniques `k_c(z) ≤ k_c(w)`, portée `T/π·log(p(n+1)/p(n))` à `±1`) et OFF est
appliqué à la hauteur commune (`0 < φ_z − φ_w < π/2`). Aucun théorème compilé ne nie cette
conjonction : `thm_a29_travel_compatible` la dérive sur le passage OFF réel. Compatibilité,
pas réfutation ; aucun terminal inconditionnel ne compile ; rien n'est posé.
-/

namespace RHV5Fresh
open RHV3Lean

/-- A14 — Sous la loi de sortie de cellule, un passage authentique entre deux
membres de même hauteur est impossible. -/
theorem thm_sameHeightPassage_impossible_of_cellExitLaw
    (h : PCellExitLaw)
    (z w : TUpperNonTrivialZetaZero)
    (hConsecutive : PZeroMembersConsecutive z.1 w.1)
    (hHeight : rZeroHeight w.1 = rZeroHeight z.1) : False := by
  obtain ⟨Sz, Sw, hExit, hRung⟩ := h z w hConsecutive
  exact thm_sameHeightPair_cellExit_impossible Sz Sw hHeight (hRung hHeight) hExit

/-- A11–A14 — Le miroir OFF fournit, via la fibre, un passage authentique de
même hauteur ; la loi de sortie de cellule le rend impossible. -/
theorem thm_offMirror_impossible_of_cellExitLaw
    (h : PCellExitLaw)
    (z : TUpperNonTrivialZetaZero) (hOff : PIsOffCriticalLine z.1) : False := by
  obtain ⟨P, hPositive, hHeight, _⟩ :=
    thm_rhv4_off_exists_positive_sameHeight_distinctRadial_passage ⟨z, hOff⟩
  let a : TUpperNonTrivialZetaZero := ⟨P.zEarlierMember, hPositive⟩
  have hLater : 0 < rZeroHeight P.zLaterMember := by rw [hHeight]; exact hPositive
  let b : TUpperNonTrivialZetaZero := ⟨P.zLaterMember, hLater⟩
  exact thm_sameHeightPassage_impossible_of_cellExitLaw h a b P.hConsecutive hHeight

/-- A15 — Aucun vrai zéro de hauteur positive n'est OFF, sous la loi. -/
theorem thm_noOff_of_cellExitLaw (h : PCellExitLaw)
    (z : TUpperNonTrivialZetaZero) : ¬ PIsOffCriticalLine z.1 :=
  thm_offMirror_impossible_of_cellExitLaw h z

/-- A15 — Partie réelle critique sur la branche supérieure, sous la loi. -/
theorem thm_genuineZero_onCriticalLine_of_cellExitLaw (h : PCellExitLaw)
    (z : TUpperNonTrivialZetaZero) :
    rZeroRadialPosition z.1 = (1 : ℝ) / 2 := by
  by_contra hne
  exact thm_noOff_of_cellExitLaw h z hne

/-- A15 — Hypothèse de Riemann, conditionnelle à la loi de sortie de cellule.
La conditionnalité est exclusivement dans la signature. -/
theorem riemannHypothesis_of_cellExitLaw (h : PCellExitLaw) : RiemannHypothesis :=
  riemannHypothesis_of_rhv4_allUpperCentral
    (thm_genuineZero_onCriticalLine_of_cellExitLaw h)

/-- A22 — Partie réelle critique sur la branche supérieure, sous la loi de fibre. -/
theorem thm_genuineZero_onCriticalLine_of_fibreOccurrenceLaw (h : PFibreOccurrenceLaw)
    (z : TUpperNonTrivialZetaZero) : rZeroRadialPosition z.1 = (1 : ℝ) / 2 := by
  by_contra hne
  exact thm_noOff_of_fibreOccurrenceLaw h z hne

/-- A22 — Hypothèse de Riemann, conditionnelle à la loi de fibre. La conditionnalité
est exclusivement dans la signature. -/
theorem riemannHypothesis_of_fibreOccurrenceLaw (h : PFibreOccurrenceLaw) :
    RiemannHypothesis :=
  riemannHypothesis_of_rhv4_allUpperCentral
    (thm_genuineZero_onCriticalLine_of_fibreOccurrenceLaw h)

/-- Sous RH (Mathlib), tout membre supérieur est central. -/
theorem thm_upperCentral_of_riemannHypothesis (hRH : RiemannHypothesis)
    (z : TUpperNonTrivialZetaZero) : rZeroRadialPosition z.1 = (1 : ℝ) / 2 := by
  obtain ⟨hzero, hre0, hre1⟩ := z.1.2
  have htriv : ¬ ∃ n : ℕ, z.1.1 = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have : z.1.1.re = -2 * (n + 1) := by rw [hn]; push_cast; simp
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hne1 : z.1.1 ≠ 1 := by
    intro h; rw [h] at hre1; simp at hre1
  exact hRH z.1.1 hzero htriv hne1

/-- **Portée exacte de la prémisse** : la loi de fibre est équivalente à RH. Sous RH,
deux membres supérieurs de même hauteur sont le même point de la ligne critique. -/
theorem thm_fibreOccurrenceLaw_iff_riemannHypothesis :
    PFibreOccurrenceLaw ↔ RiemannHypothesis := by
  constructor
  · exact riemannHypothesis_of_fibreOccurrenceLaw
  · intro hRH
    rw [thm_fibreOccurrenceLaw_iff_fibreSingleton]
    intro z w hH
    have hz := thm_upperCentral_of_riemannHypothesis hRH z
    have hw := thm_upperCentral_of_riemannHypothesis hRH w
    apply Subtype.ext; apply Subtype.ext; apply Complex.ext
    · exact hw.trans hz.symm
    · exact hH

/-! ## Fait inconditionnel sous RH (conservé) -/

/-- Sous RH, deux membres consécutifs n'ont jamais la même hauteur (même hauteur et
même position radiale `1/2` seraient le même zéro). -/
theorem thm_noSameHeightPassage_of_riemannHypothesis (hRH : RiemannHypothesis)
    {z w : TUpperNonTrivialZetaZero} (hc : PZeroMembersConsecutive z.1 w.1) :
    rZeroHeight w.1 ≠ rZeroHeight z.1 := by
  intro hH
  have hz := thm_upperCentral_of_riemannHypothesis hRH z
  have hw := thm_upperCentral_of_riemannHypothesis hRH w
  have heq : z.1 = w.1 := by
    apply Subtype.ext; apply Complex.ext
    · exact hz.trans hw.symm
    · exact hH.symm
  exact thm_consecutive_members_distinct hc heq

end RHV5Fresh
