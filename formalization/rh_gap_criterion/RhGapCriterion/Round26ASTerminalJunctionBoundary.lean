/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, OpenAI
-/
import RhGapCriterion.Round26ASTerminalJunctionExhaustion

/-!
# Tour 10AS — frontière logique après épuisement des jonctions

Ce module interdit une erreur de lecture du certificat d'épuisement : l'objet
`AlignedOfflinePrimeJunction` n'est PAS une nouvelle hypothèse plus forte que la présence
d'un membre hors ligne. Son existence est exactement équivalente à :

* le membre appartient à la vraie constellation positive considérée ;
* sa partie réelle est différente de `1/2`.

Par conséquent, « exclure tous les témoins alignés » est exactement la ligne critique
tronquée. Cette exclusion ne peut pas être postulée comme une nouvelle loi intermédiaire :
elle est le but lui-même sous une forme alignée.

Ce résultat complète `Round26ASTerminalJunctionExhaustion` : après avoir exercé les rigidités
AO/AP sur le même membre, la même ligne, la même colonne et le même indice, le verrou restant
n'est pas un défaut d'alignement. Il faut un mécanisme mathématique supplémentaire qui dérive
l'exclusion depuis l'arithmétique première sans la supposer sous une forme équivalente.
-/

noncomputable section

namespace RhGap

/-- Existence d'un témoin aligné = appartenance réelle + hypothèse hors ligne. -/
theorem nonempty_alignedOfflinePrimeJunction_iff
    (T : ℝ) (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    Nonempty (AlignedOfflinePrimeJunction T ρ)
      ↔ ρ ∈ positiveRepresentatives T ∧ (ρ : ℂ).re ≠ 1 / 2 := by
  constructor
  · rintro ⟨J⟩
    exact ⟨J.member, J.offline⟩
  · rintro ⟨hρ, hoff⟩
    exact alignedOfflinePrimeJunction_exists hρ hoff

/-- Exclusion terminale de tout témoin aligné à hauteur bornée. Ce `Prop` nomme uniquement
la frontière logique ; il n'est jamais supposé dans le module d'épuisement. -/
def AuditedAlignedOfflineExclusion (T : ℝ) : Prop :=
  ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ},
    Nonempty (AlignedOfflinePrimeJunction T ρ) → False

/-- Exclure tous les témoins alignés est EXACTEMENT la ligne critique tronquée. -/
theorem auditedAlignedOfflineExclusion_iff_truncated_critical_line (T : ℝ) :
    AuditedAlignedOfflineExclusion T
      ↔ ∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2 := by
  constructor
  · intro hexcl ρ hρ
    by_contra hoff
    exact hexcl ρ (alignedOfflinePrimeJunction_exists hρ hoff)
  · intro hline ρ hJ
    rcases hJ with ⟨J⟩
    exact J.offline (hline ρ J.member)

/-- Forme négative : sous un vrai témoin hors ligne, l'exclusion alignée tronquée est fausse. -/
theorem not_auditedAlignedOfflineExclusion_of_offline
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hρ : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ¬ AuditedAlignedOfflineExclusion T := by
  intro hexcl
  exact hexcl ρ (alignedOfflinePrimeJunction_exists hρ hoff)

/-- Le certificat d'épuisement existe dès que le membre est hors ligne : il n'ajoute donc
aucune prémisse indépendante susceptible d'être utilisée circulairement. -/
theorem junctionExhaustionCertificate_exists_of_offline
    {T : ℝ} {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}}
    (hρ : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ J : AlignedOfflinePrimeJunction T ρ,
      AlignedOfflinePrimeJunction.JunctionExhaustionCertificate J := by
  rcases alignedOfflinePrimeJunction_exists hρ hoff with ⟨J⟩
  exact ⟨J, J.certify_compiled_junction_exhaustion⟩

#print axioms RhGap.nonempty_alignedOfflinePrimeJunction_iff
#print axioms RhGap.auditedAlignedOfflineExclusion_iff_truncated_critical_line
#print axioms RhGap.not_auditedAlignedOfflineExclusion_of_offline
#print axioms RhGap.junctionExhaustionCertificate_exists_of_offline

end RhGap
