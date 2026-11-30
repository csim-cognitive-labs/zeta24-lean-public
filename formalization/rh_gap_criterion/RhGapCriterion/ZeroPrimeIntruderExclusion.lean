/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.ZeroPrimeGrammarCapture

/-!
# Tour 10U — le défaut de l'intrus, sa forme exacte des deux côtés de la capture

Ce module porte la seconde moitié du Tour 10U. Il ne crée aucune classification
concurrente : `ZeroGapDefect` et `PrimeGapDefect` sont deux prédicats d'une ligne,
propriétés EXACTES des écarts déjà compilés (`constellationGaps` d'un côté, le champ
`gaps` de `CompleteGrammarBlock` de l'autre). Aucun score, aucun seuil, aucune moyenne.

## Ce qui est établi ici, sans hypothèse

```text
côté zéros   : intrus → un écart interne capturé vaut EXACTEMENT 0
côté premier : aucun écart premier capturé ne vaut 0, à aucun indice
```

Les deux faits sont inconditionnels. Le premier est le théorème
`off_critical_line_gives_zero_constellation_gap` du Tour 26-B4, relu dans `G^Z` grâce
à `zeroConstellationWindowGaps_canonical_full` du §1′. Le second est
`canonical_prime_grammar_has_no_captured_zero_gap_defect`, prouvé depuis la stricte
monotonie de `p`.

## Ce qui n'est PAS établi, et pourquoi — la rupture exacte

La chaîne visée par le plan est :

```text
intrus → écart interne nul → défaut conservé par la capture
       → défaut correspondant dans M → contradiction → Re ρ = 1/2.
```

Le seul maillon manquant est la troisième flèche, ici nommée
`CapturePreservesIntruderDefect`. Ce module **ne la suppose pas** et **ne la déguise
pas** : il la définit, puis prouve (`capture_defect_preservation_iff_critical_line`)
qu'elle est **exactement équivalente** à la conclusion visée, à hauteur `T` bornée.

La raison est structurelle et se lit dans le §2 du module de capture : le côté premier
de la capture est produit par `sourceZeroChannel`, une somme sur TOUS les zéros de la
source. C'est un foncteur symétrique de la configuration ; il ne possède pas d'indice
de membre auquel un écart interne nul pourrait s'attacher. Le côté premier capturé vaut
`gnat (n + i)` quoi qu'il arrive, y compris en présence d'un intrus.

Conséquence à ne pas contourner : `CAPTURE_PRESERVES_INTRUDER_DEFECT` n'est pas un
lemme vers la ligne critique, c'est une écriture de la ligne critique. C'est l'unique
propriété du tour restée non dérivée, et elle est nommée par sa signature Lean au §4.

Ce module énonce la portée exacte de ses propres théorèmes. Il n'évalue aucune
conclusion terminale : le raisonnement se poursuit au-delà de cette étape.
-/

open Finset BigOperators

noncomputable section

namespace RhGap

/-! ## §1 — Les deux prédicats de défaut

Ce ne sont pas des classifications : ce sont les propriétés exactes qui distinguent un
écart nul d'un écart strictement positif, écrites une fois de chaque côté. -/

/-- **Défaut côté zéros** : un écart interne de constellation vaut exactement `0`. -/
def ZeroGapDefect (g : ℝ) : Prop := g = 0

/-- **Défaut côté premier** : un écart premier vaut exactement `0`. -/
def PrimeGapDefect (g : ℕ) : Prop := g = 0

/-- **Défaut capturé** : le défaut premier, lu à l'indice grammatical `i` du bloc
capturé. -/
def CapturedGapDefect {n k : ℕ} (B : CompleteGrammarBlock n k) (i : Fin k) : Prop :=
  PrimeGapDefect (B.gaps i)

/-! ## §2 — Interdiction du défaut du côté premier (inconditionnelle) -/

/-- Tout écart entre deux nombres premiers consécutifs est strictement positif. -/
theorem gnat_pos (n : ℕ) : 0 < gnat n := by
  have h : p n < p (n + 1) := p_strictMono (Nat.lt_succ_self n)
  unfold gnat
  omega

/-- Aucun écart premier canonique ne vaut `0`. -/
theorem gnat_no_defect (n : ℕ) : ¬ PrimeGapDefect (gnat n) := by
  have := gnat_pos n
  unfold PrimeGapDefect
  omega

/-- **La grammaire première canonique n'admet le défaut à aucun indice.** Théorème
inconditionnel : aucune hypothèse sur les zéros, aucune hypothèse sur la ligne
critique. -/
theorem canonical_prime_grammar_has_no_captured_zero_gap_defect (n k : ℕ) (i : Fin k) :
    ¬ CapturedGapDefect (completeGrammarBlockOf piCount p gnat n k) i := by
  unfold CapturedGapDefect
  show ¬ PrimeGapDefect (gnat (n + i.1))
  exact gnat_no_defect (n + i.1)

/-- **Le côté premier de la capture canonique n'admet le défaut à aucun indice.**
C'est le théorème précédent transporté le long du théorème central de capture. -/
theorem capture_prime_side_has_no_defect (T : ℝ) (n k : ℕ) (i : Fin k) :
    ¬ CapturedGapDefect (canonicalCapture T n k).primeSide i := by
  unfold CapturedGapDefect PrimeGapDefect
  rw [capture_preserves_gaps T n k i]
  have := gnat_pos (n + i.1)
  unfold gnat at this
  omega

/-! ## §3 — Production du défaut du côté zéros (inconditionnelle)

La chaîne de l'intrus est celle du Tour 26-B4, réutilisée verbatim :

```text
ρ hors ligne critique
→ 1 - conj ρ est un zéro non trivial            (isNontrivialZetaZero_reflectConj)
→ 1 - conj ρ ≠ ρ et même hauteur                (off_critical_line_gives_height_collision)
→ un écart de constellation vaut exactement 0   (off_critical_line_gives_zero_constellation_gap)
```

Le seul apport de ce module est de LIRE cet écart dans `G^Z`, ce que permet
`zeroConstellationWindowGaps_canonical_full`. -/

/-- **Un intrus produit un défaut dans la grammaire interne des zéros `G^Z`.** L'écart
nul n'est plus seulement un écart de `constellationGaps` : c'est un écart du champ
`gaps` de la capture canonique, donc une donnée capturée. -/
theorem intruder_gives_captured_zero_gap_defect (T : ℝ) (k : ℕ)
    (hk : (orderedPositiveRepresentatives T).length ≤ k)
    (hstrip : ∀ ρ ∈ positiveRepresentatives T, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hmem : ρ ∈ positiveRepresentatives T)
    (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    ∃ g ∈ (canonicalCapture T 0 k).zeroSide.gaps, ZeroGapDefect g := by
  obtain ⟨g, hgmem, hg0⟩ :=
    off_critical_line_gives_zero_constellation_gap T hstrip hmem hoff
  refine ⟨g, ?_, hg0⟩
  show g ∈ zeroConstellationWindowGaps canonicalZetaZeroSource T 0 k
  rw [zeroConstellationWindowGaps_canonical_full T k hk]
  exact hgmem

/-- **Contraste exact du côté zéros.** Une constellation entièrement sur la ligne
critique ne porte jamais le défaut dans `G^Z`. C'est ce contraste qui fait de `0` une
différence exacte et non une simple altération de valeur. -/
theorem critical_line_gives_no_captured_zero_gap_defect (T : ℝ) (k : ℕ)
    (hk : (orderedPositiveRepresentatives T).length ≤ k)
    (hline : ∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2) :
    ∀ g ∈ (canonicalCapture T 0 k).zeroSide.gaps, ¬ ZeroGapDefect g := by
  intro g hg
  have hg' : g ∈ constellationGaps T := by
    rw [← zeroConstellationWindowGaps_canonical_full T k hk]
    exact hg
  exact critical_line_constellation_has_no_zero_gap T hline g hg'

/-! ## §4 — La propriété décisive, et sa portée exacte -/

/-- **`CAPTURE_PRESERVES_INTRUDER_DEFECT`.** La propriété décisive du plan, écrite sans
la supposer : si la fenêtre capturée de `G^Z` porte un écart interne exactement nul,
alors le bloc premier capturé porte le défaut correspondant à un indice grammatical.

Ce module ne la prouve pas et ne l'admet pas. Il en établit la portée exacte au
théorème suivant. -/
def CapturePreservesIntruderDefect (T : ℝ) (k : ℕ) : Prop :=
  (∃ g ∈ (canonicalCapture T 0 k).zeroSide.gaps, ZeroGapDefect g) →
    ∃ i : Fin k, CapturedGapDefect (canonicalCapture T 0 k).primeSide i

/-- **Chaîne A — conservation du défaut, puis contradiction première.** Si la capture
conservait le défaut, alors aucun écart interne capturé ne pourrait être nul, car le
côté premier n'admet le défaut à aucun indice (§2). -/
theorem capture_defect_preservation_forbids_zero_gap (T : ℝ) (k : ℕ)
    (h : CapturePreservesIntruderDefect T k) :
    ∀ g ∈ (canonicalCapture T 0 k).zeroSide.gaps, ¬ ZeroGapDefect g := by
  intro g hg hdef
  obtain ⟨i, hi⟩ := h ⟨g, hg, hdef⟩
  exact capture_prime_side_has_no_defect T 0 k i hi

/-- **Chaîne A (suite) — exclusion locale de l'intrus.** Sous la conservation du
défaut, aucun membre de la constellation bornée n'est hors de la ligne critique. -/
theorem capture_defect_preservation_forces_critical_line (T : ℝ) (k : ℕ)
    (hk : (orderedPositiveRepresentatives T).length ≤ k)
    (hstrip : ∀ ρ ∈ positiveRepresentatives T, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1)
    (h : CapturePreservesIntruderDefect T k) :
    ∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2 := by
  intro ρ hmem
  by_contra hoff
  obtain ⟨g, hg, hdef⟩ := intruder_gives_captured_zero_gap_defect T k hk hstrip hmem hoff
  exact capture_defect_preservation_forbids_zero_gap T k h g hg hdef

/-- **Chaîne B — contrôle logique indépendant.** Même conclusion, obtenue par l'autre
route : la conservation du défaut exclut l'écart nul, la nonnégativité des écarts
promeut alors « non nul » en « strictement positif », et l'équivalence déjà compilée
`constellation_gaps_pos_iff_critical_line` conclut.

Les deux chaînes aboutissent au MÊME théorème. Cette redondance est un audit logique,
pas une seconde stratégie. -/
theorem capture_defect_preservation_forces_critical_line_via_gap_positivity (T : ℝ) (k : ℕ)
    (hk : (orderedPositiveRepresentatives T).length ≤ k)
    (hstrip : ∀ ρ ∈ positiveRepresentatives T, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1)
    (h : CapturePreservesIntruderDefect T k) :
    ∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2 := by
  refine (constellation_gaps_pos_iff_critical_line T hstrip).mp ?_
  intro g hg
  have hgz : g ∈ (canonicalCapture T 0 k).zeroSide.gaps := by
    show g ∈ zeroConstellationWindowGaps canonicalZetaZeroSource T 0 k
    rw [zeroConstellationWindowGaps_canonical_full T k hk]
    exact hg
  have hne : g ≠ 0 := capture_defect_preservation_forbids_zero_gap T k h g hgz
  exact lt_of_le_of_ne (constellationGaps_nonneg T g hg) (Ne.symm hne)

/-- **Tous les écarts capturés sont strictement positifs si et seulement si tous les
membres capturés sont sur la ligne critique.** Renforcement demandé au §12 du plan,
écrit sur les écarts de la capture et non plus sur `constellationGaps`. -/
theorem captured_gaps_pos_iff_critical_line (T : ℝ) (k : ℕ)
    (hk : (orderedPositiveRepresentatives T).length ≤ k)
    (hstrip : ∀ ρ ∈ positiveRepresentatives T, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1) :
    (∀ g ∈ (canonicalCapture T 0 k).zeroSide.gaps, 0 < g) ↔
      (∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2) := by
  rw [← constellation_gaps_pos_iff_critical_line T hstrip]
  constructor
  · intro hpos g hg
    refine hpos g ?_
    show g ∈ zeroConstellationWindowGaps canonicalZetaZeroSource T 0 k
    rw [zeroConstellationWindowGaps_canonical_full T k hk]
    exact hg
  · intro hpos g hg
    refine hpos g ?_
    rw [← zeroConstellationWindowGaps_canonical_full T k hk]
    exact hg

/-- **PORTÉE EXACTE DU TOUR 10U (théorème terminal, vérifié machine).**

La conservation du défaut par la capture est **exactement équivalente** à la ligne
critique tronquée à la hauteur `T`. Elle n'est donc ni un lemme intermédiaire, ni une
étape vers la conclusion : c'est une écriture de la conclusion.

Sens direct : conservation → ligne critique, c'est la chaîne A (et la chaîne B).
Sens réciproque : sur la ligne critique aucun écart interne n'est nul, la prémisse de
l'implication est fausse, et l'implication est vraie sans rien apporter.

C'est la première et unique rupture de la chaîne du Tour 10U, nommée à sa signature
exacte. Aucune définition tautologique, aucune hypothèse ajoutée et aucune conclusion
narrative ne la contourne. -/
theorem capture_defect_preservation_iff_critical_line (T : ℝ) (k : ℕ)
    (hk : (orderedPositiveRepresentatives T).length ≤ k)
    (hstrip : ∀ ρ ∈ positiveRepresentatives T, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1) :
    CapturePreservesIntruderDefect T k ↔
      (∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2) := by
  constructor
  · exact capture_defect_preservation_forces_critical_line T k hk hstrip
  · intro hline
    rintro ⟨g, hg, hdef⟩
    exact absurd hdef (critical_line_gives_no_captured_zero_gap_defect T k hk hline g hg)

/-- **Insensibilité du côté premier capturé (résultat NÉGATIF, inconditionnel).** La
valeur de l'écart premier capturé à l'indice `i` est `gnat (n + i)` quelles que soient
la hauteur `T` et la présence ou non d'un intrus dans la constellation. Le côté premier
de la capture ne possède donc aucun canal par lequel un écart interne nul pourrait se
transmettre.

C'est la RAISON structurelle de la rupture précédente, et non une simple constatation :
les deux hypothèses de hauteur sont consommées sans être utilisées. -/
theorem capture_prime_side_is_intruder_insensitive (T T' : ℝ) (n k : ℕ) (i : Fin k) :
    (canonicalCapture T n k).primeSide.gaps i = (canonicalCapture T' n k).primeSide.gaps i := by
  rw [capture_preserves_gaps T n k i, capture_preserves_gaps T' n k i]

/-! ## §5 — L'obstruction est universelle en l'encodeur

Les théorèmes du §4 portent sur `encodeZeroGrammar`. On pourrait espérer qu'un AUTRE
encodeur, mieux choisi, transporte le défaut. Cette section montre que non : la
propriété est réfutée pour TOUT encodeur, pourvu qu'il satisfasse l'égalité de capture.
Ce n'est donc pas un échec à trouver un bon encodeur. -/

/-- **Aucun encodeur ne transporte le défaut (résultat NÉGATIF universel).** Soit `E`
un encodeur quelconque de la grammaire des zéros vers la grammaire première. S'il
satisfait l'égalité de capture recherchée par le plan — son image de la grammaire
canonique des zéros EST le bloc premier canonique — alors son image n'admet le défaut
à aucun indice grammatical, quelle que soit la hauteur `T` et donc quelle que soit la
présence d'un intrus.

Le quantificateur porte sur `E` : la conclusion ne dépend d'aucun choix d'encodeur. -/
theorem no_encoder_transports_the_defect (n k : ℕ)
    (E : ZeroConstellationGrammarBlock → CompleteGrammarBlock n k) (T : ℝ)
    (hcapture : E (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k)
      = completeGrammarBlockOf piCount p gnat n k) (i : Fin k) :
    ¬ CapturedGapDefect (E (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k)) i := by
  rw [hcapture]
  exact canonical_prime_grammar_has_no_captured_zero_gap_defect n k i

/-- **Corollaire — les deux exigences du plan sont incompatibles.** Un encodeur qui
transporte effectivement le défaut d'un intrus ne peut PAS satisfaire l'égalité de
capture. Les demandes « `encode(G^Z) = M` » et « la capture conserve le défaut exact »
ne peuvent donc jamais être satisfaites simultanément par un même encodeur en présence
d'un intrus. -/
theorem defect_transporting_encoder_breaks_capture (n k : ℕ)
    (E : ZeroConstellationGrammarBlock → CompleteGrammarBlock n k) (T : ℝ) (i : Fin k)
    (hdefect :
      CapturedGapDefect (E (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k)) i) :
    E (zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k)
      ≠ completeGrammarBlockOf piCount p gnat n k :=
  fun hcapture => no_encoder_transports_the_defect n k E T hcapture i hdefect

/-! ## §6 — Le passage borné vers global

Cette section ferme l'étape §11 du plan : elle ne suppose RIEN sur la ligne critique,
elle transporte seulement un énoncé borné, universel en `T`, vers l'énoncé global. Le
passage utilise la non-annulation sur l'axe réel (`nontrivial_zeta_zero_im_ne_zero`) et
la clôture par conjugaison (`isNontrivialZetaZero_conj_iff`), toutes deux déjà
compilées.

L'hypothèse `hb` reste explicitement une hypothèse : c'est exactement l'énoncé dont le
§4 a prouvé qu'il équivaut à la conclusion. Le passage borné → global est donc fermé ;
c'est son antécédent qui ne l'est pas. -/

/-- **Passage borné vers global (vérifié machine).** Si tout membre de toute
constellation bornée est sur la ligne critique, alors tout zéro non trivial l'est.
Aucune hypothèse de bande, aucune hypothèse de finitude supplémentaire. -/
theorem bounded_critical_line_gives_global
    (hb : ∀ T : ℝ, ∀ ρ ∈ positiveRepresentatives T, (ρ : ℂ).re = 1 / 2) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re = 1 / 2 := by
  intro ρ hρ
  have him : ρ.im ≠ 0 := nontrivial_zeta_zero_im_ne_zero hρ
  rcases lt_or_gt_of_ne him with hneg | hpos
  · -- hauteur négative : on passe au conjugué, de hauteur strictement positive
    have hconj : IsNontrivialZetaZero ((starRingEnd ℂ) ρ) :=
      (isNontrivialZetaZero_conj_iff ρ).mpr hρ
    have himc : (0 : ℝ) < ((starRingEnd ℂ) ρ).im := by
      rw [Complex.conj_im]; linarith
    have hmem : (⟨(starRingEnd ℂ) ρ, hconj⟩ : {ρ : ℂ // IsNontrivialZetaZero ρ})
        ∈ positiveRepresentatives (((starRingEnd ℂ) ρ).im + 1) := by
      unfold positiveRepresentatives
      rw [Finset.mem_filter, mem_heightConstellation]
      refine ⟨?_, himc⟩
      show |((starRingEnd ℂ) ρ).im| < ((starRingEnd ℂ) ρ).im + 1
      rw [abs_of_pos himc]
      linarith
    have := hb (((starRingEnd ℂ) ρ).im + 1) _ hmem
    simpa [Complex.conj_re] using this
  · have hmem : (⟨ρ, hρ⟩ : {ρ : ℂ // IsNontrivialZetaZero ρ})
        ∈ positiveRepresentatives (ρ.im + 1) := by
      unfold positiveRepresentatives
      rw [Finset.mem_filter, mem_heightConstellation]
      refine ⟨?_, hpos⟩
      show |ρ.im| < ρ.im + 1
      rw [abs_of_pos hpos]
      linarith
    exact hb (ρ.im + 1) _ hmem

/-- **Composition terminale du Tour 10U (vérifié machine).** La conservation du défaut
par la capture, universelle en la hauteur, donne exactement l'hypothèse de Riemann sous
la forme déjà utilisée dans le dépôt.

Son antécédent est, par `capture_defect_preservation_iff_critical_line`, équivalent à sa
conclusion tronquée. Il est énoncé pour que la chaîne soit complète et que la propriété
non dérivée soit isolée à un unique endroit, sans conclusion narrative. -/
theorem capture_defect_preservation_everywhere_gives_rh
    (hstrip : ∀ T : ℝ, ∀ ρ ∈ positiveRepresentatives T, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1)
    (hpres : ∀ T : ℝ, ∀ k : ℕ, (orderedPositiveRepresentatives T).length ≤ k →
      CapturePreservesIntruderDefect T k) :
    ∀ ρ : ℂ, IsNontrivialZetaZero ρ → ρ.re = 1 / 2 := by
  refine bounded_critical_line_gives_global ?_
  intro T
  exact capture_defect_preservation_forces_critical_line T
    (orderedPositiveRepresentatives T).length le_rfl (hstrip T)
    (hpres T (orderedPositiveRepresentatives T).length le_rfl)

end RhGap
