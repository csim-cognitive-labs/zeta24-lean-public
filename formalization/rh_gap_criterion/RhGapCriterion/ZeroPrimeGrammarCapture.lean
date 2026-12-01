/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Anthropic
-/
import RhGapCriterion.PrimeDeterminedZeroCompleteGrammar
import RhGapCriterion.Round26B4ConstellationGapElementLocalisation

/-!
# Tour 10U — la capture canonique entre `G^Z` et `M`

Ce module construit l'unique objet de capture entre les deux grammaires déjà
compilées :

```text
G^Z : ZeroConstellationGrammarBlock       (grammaire INTERNE des zéros, Tour 10T)
M   : CompleteGrammarBlock n k            (grammaire PREMIÈRE canonique, Tour 10S)
```

Il ne crée **aucune troisième grammaire** et ne reconstruit **aucun** des deux ponts
déjà compilés. Il ajoute exactement trois choses :

1. l'**audit d'indexation** (§1) : longueurs des fenêtres, loi `k` contre `k−1`,
   appariement des indices d'écarts, et identification de la vue ordonnée générique
   du Tour 10T avec la vue ordonnée du Tour 26-B4 ;
2. l'**encodeur** `encodeZeroGrammar` (§2–§3) : une fonction qui consomme réellement
   la source de zéros, à travers le canal des zéros de la formule explicite, et qui
   produit un `CompleteGrammarBlock` ;
3. la **capture canonique** (§4–§5) : l'objet typé unique `ZeroPrimeGrammarCapture`
   et le théorème central `encodeZeroGrammar_canonical_eq_prime_grammar`, avec ses
   théorèmes de projection champ par champ.

## Ce que l'encodeur n'est pas

L'encodeur n'est pas défini par `fun _ => completeGrammarBlockOf piCount p gnat n k`.
Il ne peut pas l'être : son corps ne mentionne ni `p`, ni `gnat`, ni `piCount`, ni
`riemannZeta`, ni `IsNontrivialZetaZero`. Il est écrit uniquement avec les deux
champs `S.member` et `S.mult` de la source, à travers `sourceZeroChannel`, et le
théorème de factorisation `sourcePrimeCount_congr_of_channel_eq` certifie que toute
la dépendance passe par ce canal — donc que l'argument n'est pas ignoré.

L'égalité au bloc premier canonique n'est **pas** un champ supposé de la structure et
n'est **pas** obtenue par `rfl` : elle est obtenue en instanciant l'encodeur en la
source canonique, puis en transportant le long du théorème du Tour 10S
`zero_completeGrammarBlock_eq_prime_completeGrammarBlock`.
-/

open Finset BigOperators ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace RhGap

/-! ## §1 — Audit d'indexation

Avant toute définition d'encodeur, on établit exactement combien de membres, de
hauteurs et d'écarts porte chaque côté, et quel indice d'écart correspond à quelle
paire de membres consécutifs. Aucun choix d'indice n'est posé sans théorème. -/

/-- Longueur exacte d'une fenêtre de constellation : `k` membres au plus, tronqués par
la fin de la vue ordonnée. -/
theorem zeroConstellationWindow_length (S : ZeroSource) (T : ℝ) (n k : ℕ) :
    (zeroConstellationWindow S T n k).length
      = min k ((zeroOrderedMembers S T).length - n) := by
  simp [zeroConstellationWindow]

/-- Une fenêtre pleine porte exactement `k` membres. -/
theorem zeroConstellationWindow_length_of_le (S : ZeroSource) (T : ℝ) {n k : ℕ}
    (h : n + k ≤ (zeroOrderedMembers S T).length) :
    (zeroConstellationWindow S T n k).length = k := by
  rw [zeroConstellationWindow_length]
  omega

/-- Les hauteurs d'une fenêtre sont en bijection d'indice avec ses membres. -/
theorem zeroConstellationWindowHeights_length (S : ZeroSource) (T : ℝ) (n k : ℕ) :
    (zeroConstellationWindowHeights S T n k).length
      = (zeroConstellationWindow S T n k).length := by
  simp [zeroConstellationWindowHeights]

/-- **Loi `k` contre `k−1`.** Une fenêtre de `k` membres porte exactement `k − 1`
écarts internes. C'est la raison pour laquelle un `CompleteGrammarBlock n k`, qui
porte `k` écarts premiers indexés par `Fin k`, ne peut pas être mis en correspondance
avec une fenêtre de `k` membres sans décalage : la correspondance exacte est
`k` membres ↔ `k − 1` écarts. -/
theorem zeroConstellationWindowGaps_length (S : ZeroSource) (T : ℝ) (n k : ℕ) :
    (zeroConstellationWindowGaps S T n k).length
      = (zeroConstellationWindow S T n k).length - 1 := by
  unfold zeroConstellationWindowGaps
  rw [List.length_zipWith, List.length_tail, zeroConstellationWindowHeights_length]
  omega

/-- Forme explicite de la loi précédente sur une fenêtre pleine. -/
theorem zeroConstellationWindowGaps_length_of_le (S : ZeroSource) (T : ℝ) {n k : ℕ}
    (h : n + k ≤ (zeroOrderedMembers S T).length) :
    (zeroConstellationWindowGaps S T n k).length = k - 1 := by
  rw [zeroConstellationWindowGaps_length, zeroConstellationWindow_length_of_le S T h]

/-- Les transitions internes suivent la même loi que les écarts : `k − 1` transitions
pour `k` membres. Transitions et écarts sont donc indexés par le MÊME ensemble
d'indices, celui des paires de membres consécutifs. -/
theorem zeroTransitionSuccession_length (S : ZeroSource) (T : ℝ) (n k : ℕ) :
    (zeroTransitionSuccession S T n k).length
      = (zeroConstellationWindow S T n k).length - 1 := by
  unfold zeroTransitionSuccession
  rw [List.length_zipWith, List.length_tail]
  omega

/-- Lemme d'appariement générique : dans `zipWith f l l.tail`, l'entrée d'indice `i`
compare exactement les entrées `i` et `i + 1` de `l`. C'est la loi d'indexation des
écarts internes ET des transitions internes des zéros. -/
theorem zipWith_tail_getElem {α β : Type*} (f : α → α → β) (l : List α) (i : ℕ)
    (hi : i < (List.zipWith f l l.tail).length) :
    (List.zipWith f l l.tail)[i]
      = f (l[i]'(by simp at hi; omega)) (l[i + 1]'(by simp at hi; omega)) := by
  rw [List.getElem_zipWith]
  congr 1
  rw [List.getElem_tail]

/-- **Loi d'indexation du côté zéros.** L'écart interne d'indice `i` est exactement la
différence des hauteurs des membres d'indices `i` et `i + 1` de la fenêtre. -/
theorem zeroConstellationWindowGaps_getElem (S : ZeroSource) (T : ℝ) (n k i : ℕ)
    (hi : i < (zeroConstellationWindowGaps S T n k).length) :
    (zeroConstellationWindowGaps S T n k)[i]
      = (zeroConstellationWindowHeights S T n k)[i + 1]'(by
          rw [zeroConstellationWindowGaps_length,
            ← zeroConstellationWindowHeights_length] at hi; omega)
        - (zeroConstellationWindowHeights S T n k)[i]'(by
          rw [zeroConstellationWindowGaps_length,
            ← zeroConstellationWindowHeights_length] at hi; omega) := by
  exact zipWith_tail_getElem _ _ i hi

/-- **Loi d'indexation du côté premier.** L'écart premier d'indice `i` du bloc
`CompleteGrammarBlock n k` est exactement la différence des positions premières de
rangs `n + i` et `n + i + 1`. Les deux côtés indexent donc bien la MÊME notion : la
paire consécutive de rang `i` dans la fenêtre. -/
theorem prime_completeGrammarBlock_gaps_getElem (count : ℕ → ℕ) (n k : ℕ) (i : Fin k) :
    (completeGrammarBlockOf count p gnat n k).gaps i = p (n + i.1 + 1) - p (n + i.1) := rfl

/-- **La position première capturée** par l'indice `i` est la position de rang `n + i`
dans l'histoire des nombres premiers. C'est la loi qui fixe `captureIndex := n` : ce
n'est pas un choix arbitraire, c'est le rang de départ de la fenêtre. -/
theorem prime_completeGrammarBlock_positions_getElem (count : ℕ → ℕ) (n k : ℕ) (i : Fin k) :
    (completeGrammarBlockOf count p gnat n k).positions i = p (n + i.1) := rfl

/-! ### §1′ — Identification des deux vues ordonnées

La chaîne de l'intrus (Tour 26-B4) est écrite sur `orderedPositiveRepresentatives`,
une liste du SOUS-TYPE des zéros non triviaux. La grammaire `G^Z` (Tour 10T) est
écrite sur `zeroOrderedMembers`, une liste de `ℂ` construite depuis une source
générique. Les deux vues sont la même liste, à la coercion près : même ensemble
sous-jacent, même clé d'ordre. Sans ce théorème, aucune propriété de l'intrus ne peut
être lue dans `G^Z`.

Les deux théorèmes d'identification des vues (`zeroPositiveMembers_canonical` et
`zeroOrderedMembers_canonical`) sont DÉJÀ compilés dans
`PrimeDeterminedZeroCompleteGrammar` ; ils sont réutilisés verbatim ici, jamais
redémontrés. -/

/-- La clé d'ordre générique sur `ℂ` et la clé d'ordre du sous-type sont la même
fonction, à la coercion près. -/
theorem complexZeroOrderKey_val (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) :
    complexZeroOrderKey (ρ : ℂ) = zeroOrderKey ρ := rfl

/-- Les hauteurs de la constellation générique canonique SONT les hauteurs de la
constellation du Tour 26-B4. -/
theorem zeroConstellationWindowHeights_canonical_full (T : ℝ) (k : ℕ)
    (hk : (orderedPositiveRepresentatives T).length ≤ k) :
    zeroConstellationWindowHeights canonicalZetaZeroSource T 0 k
      = constellationHeights T := by
  unfold zeroConstellationWindowHeights zeroConstellationWindow constellationHeights
  rw [zeroOrderedMembers_canonical, List.drop_zero,
    List.take_of_length_le (by simpa using hk), List.map_map]
  rfl

/-- **Les écarts internes de `G^Z` SONT les écarts de constellation du Tour 26-B4**, sur
la fenêtre pleine. C'est le théorème qui rend la chaîne de l'intrus lisible dans la
grammaire des zéros, et donc capturable. -/
theorem zeroConstellationWindowGaps_canonical_full (T : ℝ) (k : ℕ)
    (hk : (orderedPositiveRepresentatives T).length ≤ k) :
    zeroConstellationWindowGaps canonicalZetaZeroSource T 0 k = constellationGaps T := by
  unfold zeroConstellationWindowGaps constellationGaps
  rw [zeroConstellationWindowHeights_canonical_full T k hk]

/-! ## §2 — Le canal des zéros, paramétré par la source

Le seul chemin mathématique des zéros vers l'histoire première est la formule
explicite. Le dépôt la possède déjà, mais écrite sur la source canonique uniquement.
Cette section la réécrit comme une fonction de la source, sans rien supposer sur
elle : `sourceZeroChannel` consomme `S.member` (le type d'indexation de la somme) et
`S.mult` (le poids de chaque terme). -/

/-- Terme de résidu d'un zéro, écrit avec la multiplicité de la SOURCE. -/
def sourceZeroResidueTerm (S : ZeroSource) (x : ℝ) (ρ : ℂ) : ℂ :=
  -(S.mult ρ : ℂ) * Perron.f x ρ

/-- **Le canal des zéros d'une source.** La somme des résidus sur les zéros de la
source. C'est l'unique endroit où la donnée des zéros entre dans l'encodeur. -/
def sourceZeroChannel (S : ZeroSource) (x : ℝ) : ℂ :=
  ∑' ρ : {ρ : ℂ // S.member ρ}, sourceZeroResidueTerm S x (ρ : ℂ)

/-- Le canal de la source canonique EST le canal des zéros non triviaux de la formule
explicite déjà compilée. -/
theorem sourceZeroChannel_canonical (x : ℝ) :
    sourceZeroChannel canonicalZetaZeroSource x
      = ∑' ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, nontrivialZeroResidueTerm x ρ := by
  refine tsum_congr fun ρ => ?_
  have hmult : canonicalZetaZeroSource.mult (ρ : ℂ) = zetaZeroMultiplicity (ρ : ℂ) := by
    show canonicalZeroMultiplicity (ρ : ℂ) = _
    unfold canonicalZeroMultiplicity
    exact if_pos ρ.2
  unfold sourceZeroResidueTerm nontrivialZeroResidueTerm
  rw [hmult]

/-- Formule explicite paramétrée par la source : fond spectral canonique plus le canal
des zéros de la source. -/
def sourceSmoothedZeroFormula (S : ZeroSource) (x : ℝ) : ℂ :=
  smoothedZeroBackground x + sourceZeroChannel S x

/-- L'instance canonique de la formule paramétrée EST `smoothedZeroFormula`. -/
theorem sourceSmoothedZeroFormula_canonical (x : ℝ) :
    sourceSmoothedZeroFormula canonicalZetaZeroSource x = smoothedZeroFormula x := by
  unfold sourceSmoothedZeroFormula
  rw [sourceZeroChannel_canonical]
  simp [smoothedZeroFormula, smoothedZeroBackground]

/-- Primitive lissée paramétrée. -/
def sourceSmoothedZeroPrimitive (S : ZeroSource) (x : ℝ) : ℂ :=
  (x : ℂ) * sourceSmoothedZeroFormula S x

theorem sourceSmoothedZeroPrimitive_canonical (x : ℝ) :
    sourceSmoothedZeroPrimitive canonicalZetaZeroSource x = smoothedZeroPrimitive x := by
  unfold sourceSmoothedZeroPrimitive smoothedZeroPrimitive
  rw [sourceSmoothedZeroFormula_canonical]

/-- `ψ` reconstruit depuis les zéros d'une source. -/
def sourcePsiRecovered (S : ZeroSource) (x : ℝ) : ℂ :=
  sourceSmoothedZeroPrimitive S (⌊x⌋₊ + 1) - sourceSmoothedZeroPrimitive S ⌊x⌋₊

theorem sourcePsiRecovered_canonical (x : ℝ) :
    sourcePsiRecovered canonicalZetaZeroSource x = psiRecoveredFromZeros x := by
  unfold sourcePsiRecovered psiRecoveredFromZeros
  rw [sourceSmoothedZeroPrimitive_canonical, sourceSmoothedZeroPrimitive_canonical]

/-- Comptage premier pondéré reconstruit depuis les zéros d'une source. -/
def sourcePiMangoldt (S : ZeroSource) (x : ℝ) : ℝ :=
  (Real.log x)⁻¹ * (sourcePsiRecovered S x).re
    - ∫ t in (2 : ℝ)..x, (-t⁻¹ / Real.log t ^ 2) * (sourcePsiRecovered S t).re

theorem sourcePiMangoldt_canonical (x : ℝ) :
    sourcePiMangoldt canonicalZetaZeroSource x = PiMangoldtFromZeros x := by
  unfold sourcePiMangoldt PiMangoldtFromZeros
  simp only [sourcePsiRecovered_canonical]

/-- Comptage premier réel reconstruit depuis les zéros d'une source, par inversion de
Möbius sur les puissances — exactement la construction du Tour 23. -/
def sourcePrimeCountReal (S : ZeroSource) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (canonicalPiCutoff x),
    ((ArithmeticFunction.moebius m : ℝ) / m) *
      sourcePiMangoldt S (x ^ (1 / (m : ℝ) : ℝ))

theorem sourcePrimeCountReal_canonical (x : ℝ) :
    sourcePrimeCountReal canonicalZetaZeroSource x = zerosPrimeCountReal x := by
  unfold sourcePrimeCountReal zerosPrimeCountReal
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sourcePiMangoldt_canonical]
  rfl

/-- Comptage premier entier reconstruit depuis les zéros d'une source. -/
def sourcePrimeCount (S : ZeroSource) (n : ℕ) : ℕ :=
  if 2 ≤ n then ⌊sourcePrimeCountReal S (n : ℝ)⌋₊ else 0

theorem sourcePrimeCount_canonical :
    sourcePrimeCount canonicalZetaZeroSource = zerosPrimeCount := by
  funext n
  unfold sourcePrimeCount zerosPrimeCount
  rw [sourcePrimeCountReal_canonical]

/-- Positions premières reconstruites depuis les zéros d'une source. -/
def sourcePrimePosition (S : ZeroSource) (n : ℕ) : ℕ :=
  posOfCount (sourcePrimeCount S) n

theorem sourcePrimePosition_canonical :
    sourcePrimePosition canonicalZetaZeroSource = zerosPrimePosition := by
  funext n
  unfold sourcePrimePosition zerosPrimePosition
  rw [sourcePrimeCount_canonical]

/-- Écarts premiers reconstruits depuis les zéros d'une source. -/
def sourcePrimeGap (S : ZeroSource) (n : ℕ) : ℕ :=
  sourcePrimePosition S (n + 1) - sourcePrimePosition S n

theorem sourcePrimeGap_canonical :
    sourcePrimeGap canonicalZetaZeroSource = zerosPrimeGap := by
  funext n
  unfold sourcePrimeGap zerosPrimeGap
  rw [sourcePrimePosition_canonical]

/-! ## §3 — L'encodeur

`encodeZeroGrammar` est l'unique encodeur du programme. Il ne mentionne dans son corps
aucune suite première canonique. -/

/-- **L'encodeur canonique `G^Z → M`.** Il produit le bloc grammatical premier de la
fenêtre `(n, k)` à partir du seul canal des zéros de la source. -/
def encodeZeroGrammar (S : ZeroSource) (n k : ℕ) : CompleteGrammarBlock n k :=
  completeGrammarBlockOf (sourcePrimeCount S) (sourcePrimePosition S) (sourcePrimeGap S) n k

/-- **Certificat de non-tautologie (factorisation).** Toute la dépendance de
l'encodeur en la source passe par le canal des zéros : deux sources dont les canaux
coïncident produisent le même bloc. L'encodeur ne peut donc pas contenir une
information première cachée qui ne viendrait pas des zéros. -/
theorem encodeZeroGrammar_congr_of_channel_eq {S S' : ZeroSource}
    (h : ∀ x : ℝ, sourceZeroChannel S x = sourceZeroChannel S' x) (n k : ℕ) :
    encodeZeroGrammar S n k = encodeZeroGrammar S' n k := by
  have hform : ∀ x : ℝ, sourceSmoothedZeroFormula S x = sourceSmoothedZeroFormula S' x := by
    intro x; unfold sourceSmoothedZeroFormula; rw [h x]
  have hprim : ∀ x : ℝ, sourceSmoothedZeroPrimitive S x = sourceSmoothedZeroPrimitive S' x := by
    intro x; unfold sourceSmoothedZeroPrimitive; rw [hform x]
  have hpsi : ∀ x : ℝ, sourcePsiRecovered S x = sourcePsiRecovered S' x := by
    intro x; unfold sourcePsiRecovered; rw [hprim, hprim]
  have hpi : ∀ x : ℝ, sourcePiMangoldt S x = sourcePiMangoldt S' x := by
    intro x; unfold sourcePiMangoldt; simp only [hpsi]
  have hreal : ∀ x : ℝ, sourcePrimeCountReal S x = sourcePrimeCountReal S' x := by
    intro x; unfold sourcePrimeCountReal; exact Finset.sum_congr rfl fun m _ => by rw [hpi]
  have hcount : sourcePrimeCount S = sourcePrimeCount S' := by
    funext n; unfold sourcePrimeCount; rw [hreal]
  have hpos : sourcePrimePosition S = sourcePrimePosition S' := by
    funext n; unfold sourcePrimePosition; rw [hcount]
  have hgap : sourcePrimeGap S = sourcePrimeGap S' := by
    funext n; unfold sourcePrimeGap; rw [hpos]
  unfold encodeZeroGrammar
  rw [hcount, hpos, hgap]

/-- **Certificat de non-tautologie (lecture effective).** Le canal de l'encodeur est
littéralement la somme des résidus pondérés par la multiplicité de la source sur les
zéros de la source : l'argument est lu, jamais ignoré. -/
theorem encodeZeroGrammar_reads_source (S : ZeroSource) (x : ℝ) :
    sourceZeroChannel S x
      = ∑' ρ : {ρ : ℂ // S.member ρ}, -(S.mult (ρ : ℂ) : ℂ) * Perron.f x (ρ : ℂ) := rfl

/-! ## §4 — Le théorème central de capture -/

/-- **Théorème central du Tour 10U (vérifié machine).** L'encodage de la grammaire
canonique des zéros EST le bloc grammatical premier canonique, pour toute position `n`
et toute longueur `k`, sans aucune hypothèse.

La preuve ne fait aucun `rfl` sur la conclusion : elle instancie l'encodeur en la
source canonique (§2, chaîne d'instances), ce qui donne le bloc reconstruit du Tour
23, puis transporte le long du théorème du Tour 10S. -/
theorem encodeZeroGrammar_canonical_eq_prime_grammar (n k : ℕ) :
    encodeZeroGrammar canonicalZetaZeroSource n k
      = completeGrammarBlockOf piCount p gnat n k := by
  unfold encodeZeroGrammar
  rw [sourcePrimeCount_canonical, sourcePrimePosition_canonical, sourcePrimeGap_canonical]
  exact zero_completeGrammarBlock_eq_prime_completeGrammarBlock n k

/-- Compatibilité exacte avec `M^Z = M` (Tour 10S) : l'encodage canonique EST le bloc
reconstruit du Tour 10S. -/
theorem capture_compatible_with_MZ_eq_M (n k : ℕ) :
    encodeZeroGrammar canonicalZetaZeroSource n k
      = completeGrammarBlockOf zerosPrimeCount zerosPrimePosition zerosPrimeGap n k := by
  unfold encodeZeroGrammar
  rw [sourcePrimeCount_canonical, sourcePrimePosition_canonical, sourcePrimeGap_canonical]

/-- Compatibilité exacte avec `prime_determined_zero_grammar_bridge` (Tour 10T) :
l'encodage de la grammaire des zéros déterminée par les premiers est le même bloc
premier canonique. Les deux tours se referment donc sur le même objet. -/
theorem capture_compatible_with_prime_determined_zero_grammar
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F) (n k : ℕ) :
    encodeZeroGrammar (primeDeterminedZeroSource F) n k
      = completeGrammarBlockOf piCount p gnat n k := by
  rw [prime_determined_any_zero_source_object_eq F hF (fun S => encodeZeroGrammar S n k)]
  exact encodeZeroGrammar_canonical_eq_prime_grammar n k

/-! ## §5 — L'objet typé de capture et ses projections -/

/-- **L'objet unique de capture entre les deux grammaires.** Il porte le côté zéros
(`G^Z`), le côté premier obtenu par l'encodeur, et la fenêtre capturée. L'égalité au
bloc premier canonique n'est PAS un champ : elle est prouvée séparément
(`capture_encodes_canonical_prime_grammar`). -/
structure ZeroPrimeGrammarCapture (n k : ℕ) where
  /-- La source de zéros capturée. -/
  source : ZeroSource
  /-- La borne de hauteur de la fenêtre capturée. -/
  height : ℝ
  /-- Le côté zéros : la grammaire interne `G^Z` de la fenêtre. -/
  zeroSide : ZeroConstellationGrammarBlock
  /-- Le côté premier : le bloc grammatical produit par l'encodeur. -/
  primeSide : CompleteGrammarBlock n k
  /-- Le côté zéros EST la grammaire canonique de la fenêtre de la source. -/
  zeroSide_eq : zeroSide = zeroConstellationGrammarBlockOf source height n k
  /-- Le côté premier EST l'encodage de la source. -/
  primeSide_eq : primeSide = encodeZeroGrammar source n k

/-- **La capture canonique.** Unique instance construite, sans hypothèse. -/
def canonicalCapture (T : ℝ) (n k : ℕ) : ZeroPrimeGrammarCapture n k where
  source := canonicalZetaZeroSource
  height := T
  zeroSide := zeroConstellationGrammarBlockOf canonicalZetaZeroSource T n k
  primeSide := encodeZeroGrammar canonicalZetaZeroSource n k
  zeroSide_eq := rfl
  primeSide_eq := rfl

/-- La capture canonique encode exactement le bloc grammatical premier canonique. -/
theorem capture_encodes_canonical_prime_grammar (T : ℝ) (n k : ℕ) :
    (canonicalCapture T n k).primeSide = completeGrammarBlockOf piCount p gnat n k :=
  encodeZeroGrammar_canonical_eq_prime_grammar n k

/-! ### Projections conservées

Chaque projection possède son propre théorème, obtenu par `congrArg` depuis le
théorème central. Aucune n'est supposée. -/

/-- Ordre des membres conservé : le côté zéros porte la vue ordonnée exacte. -/
theorem capture_preserves_member_order (T : ℝ) (n k : ℕ) :
    (canonicalCapture T n k).zeroSide.memberOrder
      = zeroOrderedMembers canonicalZetaZeroSource T := rfl

/-- La fenêtre ordonnée des membres capturés. -/
theorem capture_preserves_window (T : ℝ) (n k : ℕ) :
    (canonicalCapture T n k).zeroSide.members
      = zeroConstellationWindow canonicalZetaZeroSource T n k := rfl

/-- Transitions conservées côté premier. -/
theorem capture_preserves_transitions (T : ℝ) (n k : ℕ) (i : Fin k) :
    (canonicalCapture T n k).primeSide.transitions i
      = (completeGrammarBlockOf piCount p gnat n k).transitions i :=
  congrFun (congrArg (fun B => B.transitions) (capture_encodes_canonical_prime_grammar T n k)) i

/-- Succession des transitions conservée. -/
theorem capture_preserves_transition_succession (T : ℝ) (n k : ℕ) :
    (canonicalCapture T n k).primeSide.transitionOrder
      = (completeGrammarBlockOf piCount p gnat n k).transitionOrder :=
  congrArg (fun B => B.transitionOrder) (capture_encodes_canonical_prime_grammar T n k)

/-- Patterns conservés. -/
theorem capture_preserves_patterns (T : ℝ) (n k : ℕ) :
    (canonicalCapture T n k).primeSide.pattern
      = (completeGrammarBlockOf piCount p gnat n k).pattern :=
  congrArg (fun B => B.pattern) (capture_encodes_canonical_prime_grammar T n k)

/-- Formes de pattern conservées. -/
theorem capture_preserves_shape (T : ℝ) (n k : ℕ) :
    (canonicalCapture T n k).primeSide.shape
      = (completeGrammarBlockOf piCount p gnat n k).shape :=
  congrArg (fun B => B.shape) (capture_encodes_canonical_prime_grammar T n k)

/-- Ordre des patterns conservé. -/
theorem capture_preserves_pattern_order (T : ℝ) (n k : ℕ) :
    (canonicalCapture T n k).primeSide.patternOrder
      = (completeGrammarBlockOf piCount p gnat n k).patternOrder :=
  congrArg (fun B => B.patternOrder) (capture_encodes_canonical_prime_grammar T n k)

/-- Familles conservées. -/
theorem capture_preserves_families (T : ℝ) (n k : ℕ) (i : Fin k) :
    (canonicalCapture T n k).primeSide.family i
      = (completeGrammarBlockOf piCount p gnat n k).family i :=
  congrFun (congrArg (fun B => B.family) (capture_encodes_canonical_prime_grammar T n k)) i

/-- Ordre des familles conservé. -/
theorem capture_preserves_family_order (T : ℝ) (n k : ℕ) :
    (canonicalCapture T n k).primeSide.familyOrder
      = (completeGrammarBlockOf piCount p gnat n k).familyOrder :=
  congrArg (fun B => B.familyOrder) (capture_encodes_canonical_prime_grammar T n k)

/-- Entrée conservée. -/
theorem capture_preserves_entry (T : ℝ) (n k : ℕ) :
    (canonicalCapture T n k).primeSide.entry
      = (completeGrammarBlockOf piCount p gnat n k).entry :=
  congrArg (fun B => B.entry) (capture_encodes_canonical_prime_grammar T n k)

/-- Sortie conservée. -/
theorem capture_preserves_exit (T : ℝ) (n k : ℕ) :
    (canonicalCapture T n k).primeSide.exitState
      = (completeGrammarBlockOf piCount p gnat n k).exitState :=
  congrArg (fun B => B.exitState) (capture_encodes_canonical_prime_grammar T n k)

/-- Positions capturées conservées : occurrences dans l'histoire première. -/
theorem capture_preserves_positions (T : ℝ) (n k : ℕ) (i : Fin k) :
    (canonicalCapture T n k).primeSide.positions i = p (n + i.1) := by
  rw [show (canonicalCapture T n k).primeSide.positions i
      = (completeGrammarBlockOf piCount p gnat n k).positions i from
    congrFun (congrArg (fun B => B.positions) (capture_encodes_canonical_prime_grammar T n k)) i]
  rfl

/-- Écarts capturés conservés, avec leur loi d'indexation exacte. -/
theorem capture_preserves_gaps (T : ℝ) (n k : ℕ) (i : Fin k) :
    (canonicalCapture T n k).primeSide.gaps i = p (n + i.1 + 1) - p (n + i.1) := by
  rw [show (canonicalCapture T n k).primeSide.gaps i
      = (completeGrammarBlockOf piCount p gnat n k).gaps i from
    congrFun (congrArg (fun B => B.gaps) (capture_encodes_canonical_prime_grammar T n k)) i]
  rfl

/-- Densité globale conservée : rang exact dans l'histoire première. -/
theorem capture_preserves_occurrences (T : ℝ) (n k : ℕ) (i : Fin k) :
    (canonicalCapture T n k).primeSide.globalDensity i = n + i.1 + 1 := by
  rw [show (canonicalCapture T n k).primeSide.globalDensity i
      = (completeGrammarBlockOf piCount p gnat n k).globalDensity i from
    congrFun (congrArg (fun B => B.globalDensity)
      (capture_encodes_canonical_prime_grammar T n k)) i]
  exact prime_completeGrammarBlock_globalDensity_eq_rank n k i

end RhGap
