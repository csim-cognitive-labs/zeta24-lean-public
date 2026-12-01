# PLAN — laisser le compilateur Lean dire EXACTEMENT ce qui manque (exclusion horizontale) — 2026-09-28

Suite de `PLAN_TDD_INTER_TOWER_EXCESS_20260928.md` (commit `8534fbc6`, `Terminal/InterTowerExcess.lean`,
`PNoNullPassage ↔ RH`). Demande de l'auteur (2026-09-28) :

1. enlever la prémisse et laisser le compilateur se prononcer EXACTEMENT sur ce qui manque, en
   combinant TOUT ce qui est établi (grammaire M, hauteur, phases, spans, `J`, plancher mobile, chaîne
   arithmétique, contacts, mouvement réfléchi, translation miroir `δ = O(1/T)`, amplitude
   `zeroTerm_norm`, liaison analytique `ψ`) ;
2. la poussée verticale ne doit plus être cherchée dans une quantité qui ne voit que `T` et `M` ; elle
   doit résulter de l'IMPOSSIBILITÉ pour la composante horizontale `β` de réaliser un passage ;
3. factorisation retenue : `PZeroPassageRelationNull p ⟹ HorizontalMirrorRealization p ⟹ ⊥`, cible
   « Horizontal Mirror Exclusion » (HME), avec trois candidats (A) amplitude, (B) contacts, (R) les deux ;
4. l'erreur précise du compilateur et son explication SÉMANTIQUE ; raffinements successifs ;
   implémentation par Sonnet, contrôle par moi.

## 0. Méthode : la sonde hors cible

Un fichier `experiments/e116_compiler_residual/P<k>.lean` importe `RHV6Fresh` et énonce
`theorem probe_k : RiemannHypothesis := by ...` SANS `sorry`. Il est compilé avec
`lake env lean <fichier>` (hors des cibles `lake build`, jamais importé). Le compilateur rend alors
`error: unsolved goals` avec le CONTEXTE COMPLET : c'est le verdict demandé. Chaque sortie est copiée
VERBATIM dans `P<k>_output.md`. Aucun `sorry`/`admit`/axiome n'est jamais écrit, même dans la sonde :
le but non résolu EST l'énoncé de ce qui manque.

Vérifié (P0, ce jour, 6 s) : après `apply riemannHypothesis_of_noOff; intro z hOff;
obtain ⟨p, hE, hL, hHz, hSame, hSucc, hOcc, hLt⟩ := off_event_increment_without_height hOff`, le
compilateur rend :

    ⊢ False
    hSame : rZeroHeight p.zEarlierMember = rZeroHeight p.zLaterMember
    hSucc : nZeroSourceIndex p.zLaterMember = nZeroSourceIndex p.zEarlierMember + 1
    hOcc  : occurrence ⟨p.zLaterMember, hL⟩ = expectedMinimumPrime ⟨p.zEarlierMember, hE⟩
    hLt   : occurrence ⟨p.zEarlierMember, hE⟩ < occurrence ⟨p.zLaterMember, hL⟩

Aucune hypothèse ne nie une autre. La sonde va enrichir ce contexte jusqu'à exhaustion.

## 1. Audit des trois candidats HME contre le code (avant toute ligne de Lean)

| Candidat | Queue (rigidité) | Tête (ce qui devrait la déclencher) | Verdict code |
|---|---|---|---|
| (B) contacts : `C⁻_β = C⁻_{1−β} ⟹ β = 1/2` | VRAIE, compilable (`arctan` injective, `towerMotion_phase`) — cible H3 | « le passage nul exige `C⁻_β = C⁻_{1−β}` » | **RÉFUTÉE** : `mirror_translation_lt hβ q : 0 < towerPosition z* q − towerPosition z q` pour TOUT `q` ; les contacts du miroir ne coïncident JAMAIS avec ceux de `z` (cible H4). Le raccord `Occ(z*) = p_min(z)` est une égalité dans `ℕ` (par rang), pas dans `ℝ`. |
| (A) amplitude : `‖term(z*,q)‖/‖term(z,q)‖ = q^{1−2β}·‖ρ‖/‖ρ*‖` | VRAIE, compilable (`zeroTerm_norm`, `mirror_zeroTerm_norm`) — cible H5 | « même lecture première ⟹ identification d'amplitude » | **ABSENTE** : aucun théorème ne contient à la fois `zeroTerm` et `occurrence`/`nZeroSourceIndex`/`pivotCoordinate`. La seule équation compilée sur les termes est la SOMME globale `ψ` (`liaison_analytic`). |
| (R) = (A)+(B)+M | conjonction | idem | les trois lectures vivent dans trois types sans équation transverse : `ℕ` (rang), `ℝ` (contacts), `ℂ` (termes). La sonde P4 le montrera dans le contexte même. |

Conclusion d'audit : HME est la bonne ORIENTATION (attaquer la réalisation horizontale, pas fabriquer
`ΔT > 0`), et le compilateur doit dire exactement quelle équation transverse manque. Le fait logique
du plan précédent (§1) reste : `(∀ p, HMR p → False) ↔ RH`, à compiler honnêtement (H2).

## 2. Cibles Lean COMPILÉES — `RHV6Fresh/Terminal/HorizontalExclusion.lean`

Imports : `RHV6Fresh.Terminal.InterTowerExcess`, `RHV6Fresh.Terminal.ExplicitFormulaLink`,
`RHV6Fresh.Terminal.TranslationVsProgression`, `RHV6Fresh.Terminal.TwoClocks`,
`RHV6Fresh.Terminal.ConsecutiveChainContradiction`.

- **H1 — la réalisation horizontale** :
  `def HorizontalMirrorRealization (p : TZeroPassage) : Prop :=
     rZeroHeight p.zEarlierMember = rZeroHeight p.zLaterMember ∧
     rZeroRadialPosition p.zEarlierMember < rZeroRadialPosition p.zLaterMember ∧
     (PIsOffCriticalLine p.zEarlierMember ∨ PIsOffCriticalLine p.zLaterMember)`
  `theorem nullPassage_horizontal (p) (h : PZeroPassageRelationNull p) : HorizontalMirrorRealization p`
  (via `thm_zeroPassage_null_iff_sameHeight`, `thm_zeroMemberPrecedes_iff_height_radial_lex`
  second disjoint, `nullPassage_offLine`). Réciproque `horizontal_nullPassage`.
- **H2 — honnêteté** : `horizontalExclusion_iff_riemannHypothesis :
  (∀ p : TZeroPassage, HorizontalMirrorRealization p → False) ↔ RiemannHypothesis`
  (via `noNullPassage_iff_riemannHypothesis`). Et la « poussée verticale comme conséquence » de
  l'auteur : `heightProgression_of_horizontalExclusion (h : ∀ p, HMR p → False) (p) (hE) :
  rZeroHeight e < rZeroHeight l` par `interTowerExcess_nonneg`/`passage_height_le` + `≠`.
- **H3 — queue (B), rigidité des contacts, nouveau** :
  `theorem contactMinus_eq_iff_radial_eq (z w : TrueZero) (hT : rZeroHeight z.1 = rZeroHeight w.1)
  (k : ℤ) : contactMinusAt z k = contactMinusAt w k ↔ rZeroRadialPosition z.1 = rZeroRadialPosition w.1`
  (`towerMotion_incidence`, `towerMotion_phase = arctan(T/β)`, `Real.arctan` injective, `exp` injective).
  Corollaire `mirror_contact_eq_iff_onLine`.
- **H4 — tête (B) réfutée, nouveau** : `mirror_contacts_never_coincide {z} (hβ : β < 1/2) (k : ℤ) :
  contactMinusAt (mirrorMember z) k ≠ contactMinusAt z k` (depuis `mirror_translation_lt` ou H3 +
  `mirrorMember_radial` + `hβ`). Énoncé sémantique : le passage horizontal ne partage AUCUN contact réel ;
  il partage seulement un premier (`hOcc`, dans `ℕ`).
- **H5 — queue (A), rapport d'amplitude, nouveau** :
  `mirror_amplitude_ratio {z} {q} (hq : 0 < q) : ‖zeroTerm (mirrorMember z) q‖ * ‖zeroPoint (mirrorMember z)‖
  = q ^ (1 − 2·β) * (‖zeroTerm z q‖ * ‖zeroPoint z‖)` (ou forme équivalente sans division), et
  `amplitude_exponents_eq_iff_onLine : q^β = q^(1−β) ↔ β = 1/2` pour `q > 1`.
- **H6 — le contexte exhaustif du passage OFF, nouveau** : `offPassage_full_context {z} (hOff) : ∃ p hE hL,
  [conjonction de TOUT : hHz, hSame, hSucc, hOcc, hLt, J = 0 (`interTowerExcess_eq_zero_iff`),
  spans égaux (`thm_towerPrimeGapSpan_eq_iff_height_eq`), index de hauteur égaux (`off_clock_slip`),
  phase increments égaux (`phase_increment_eq_of_sameHeight`), cellules contiennent p_min
  (`firstTower_cell_contains_expected` ×2), HMR p]`. C'est le paquet « TOUT ce qu'on a établi » sur le
  passage — il compile, ce qui prouve que ces faits sont CONSISTANTS entre eux (aucun sous-ensemble
  β-aveugle ne peut donner `False`).
- **H7 — témoin de non-clôture β-aveugle** : `onLine_passage_shares_grammar_context (p) (hE hL)
  (hOnE hOnL : β = 1/2)` : un passage ON satisfait toutes les composantes grammaticales de H6 sauf `hSame`
  (il a `T_e < T_l`). Donc la seule hypothèse séparatrice est `hSame`, et elle n'est contredite par rien
  de β-aveugle — par théorème.
- **H8 — `#print axioms`** sur H1–H7 ; import dans `RHV6Fresh.lean` ; `lake build` PASS.

## 3. Sondes du compilateur — `experiments/e116_compiler_residual/`

Chaque `P<k>.lean` : `theorem probe_k : RiemannHypothesis := by` + tactiques, SANS `sorry`. Chaque
`P<k>_output.md` : sortie VERBATIM de `lake env lean P<k>.lean`, puis une section « Lecture
sémantique » d'une dizaine de lignes, écrite après lecture du contexte.

- **P0** — fait (§0). Contexte grammatical nu, `⊢ False`.
- **P1** — factorisation de l'auteur : `rw [← noNullPassage_iff_riemannHypothesis]; intro p hNull;
  have hHMR := nullPassage_horizontal p hNull; obtain ⟨hSame, hβlt, hOff⟩ := hHMR` puis `passage_event_increment`.
  Attendu : `⊢ False` avec en plus `hβlt : rZeroRadialPosition e < rZeroRadialPosition l`.
- **P2** — injection exhaustive β-AVEUGLE : H6 entier, `off_clock_slip`, `phase_increment_pos`,
  `phase_increment_ge_height_mul_log_one_add_inv`, `primeGap_ge_two_of_two_lt`, `interTowerExcess_eq`,
  `expectedMinimumPrime_gapClass6_alternates` (mod 6), `reflectedFromOrigin_never_reaches_expectedMinimum`,
  `firstTower_cell_contains_expected`, `secondTower_entry_reaches_own_expected`. Attendu : `⊢ False`,
  contexte long, TOUTES les hypothèses sont des fonctions de `(T, rang)` ou des inégalités déjà
  satisfaites. Puis tenter `linarith`, `nlinarith`, `omega`, `simp_all`, `aesop` : copier VERBATIM
  chaque message d'échec (`linarith failed to find a contradiction`, etc.).
- **P3** — injection β-VISIBLE : `mirror_translation_lt`, `pivotCoordinate_mirror_mem`,
  `off_consecutive_translation_signature` (si `l = mirrorMember e` : à établir ou à contourner —
  l'obtention d'un passage `z ↔ mirrorMember z` consécutif n'est PAS garantie par
  `off_event_increment_without_height` ; le noter comme premier point d'imprécision du modèle),
  H3, H4, H5, `zeroTerm_norm` ×2, `mirror_amplitude_exponent_dominates`. Attendu : `⊢ False` ; le
  contexte contient maintenant des énoncés en `ℝ` (contacts distincts) et en `ℂ`/norme (amplitudes
  distinctes), toujours sans équation reliant l'un d'eux à `hOcc`/`hSucc` (`ℕ`).
- **P4** — injection ANALYTIQUE : `liaison_analytic (hx : 2 ≤ x)`, `explicit_term_derivative`,
  `pair_term_real`. Attendu : `⊢ False` ; l'unique équation contenant les termes est
  `psiRecoveredFromZeros x = ψ(x)` — une somme sur TOUS les zéros, où le terme de `p` n'est pas isolé.
  Tenter `unfold psiRecoveredFromZeros` et rapporter la forme de la somme (quel `tsum`/`Finset.sum`,
  sur quel type) : c'est l'objet exact qu'il faudrait décomposer.
- **P5** — raffinement « fermer par ce qui ferme » : tenter successivement
  `exact absurd hSame (ne_of_lt (passage_height_lt_of_riemannHypothesis ?_ p))` et voir le compilateur
  réclamer `⊢ RiemannHypothesis` (circularité rendue visible) ; tenter `passage_height_lt_of_onLine p ?_ ?_`
  et voir réclamer `⊢ rZeroRadialPosition e = 1/2` — c'est-à-dire exactement la négation de `hOff` :
  le compilateur nomme la prémisse manquante comme `β = 1/2` sur le membre du passage.
- **P6 — l'erreur la plus précise** : dépouiller au maximum. Depuis P3, `rcases hOff`, ré-exprimer via
  H3/H5 : le but final doit être de la forme `rZeroRadialPosition e = 1/2` (ou `False` avec
  `hβ : β < 1/2` et `hcontacts : C⁻(z*) k ≠ C⁻(z) k` et `hamp : ‖term z*‖·‖ρ*‖ = q^{1−2β}·‖term z‖·‖ρ‖`
  et `hOcc : occurrence l = expectedMinimumPrime e`). Rapporter VERBATIM.

## 4. Explication sémantique attendue (à CONFIRMER ou INFIRMER par les sorties, jamais à recopier)

Hypothèse de travail, à tester : l'erreur `⊢ False` persiste parce que
1. la consécutivité de la base (`PZeroMembersConsecutive`, ordre lex `(T, β)`) ADMET par définition
   le pas horizontal (`thm_zeroMemberPrecedes_iff_height_radial_lex`, second disjoint) : le passage
   horizontal n'est pas un intrus, c'est un passage LÉGAL du modèle ;
2. toute la grammaire M (index, occurrence, `p_min`, mod 6, spans, phases, `J`) est définie par le
   RANG et la HAUTEUR, jamais par `β` : elle est satisfaite identiquement par le pas horizontal et par
   un pas vertical ON (H7) ;
3. les seules quantités β-visibles (contacts en `ℝ`, amplitudes en `ℂ`) ne sont reliées à la grammaire
   par AUCUNE équation : le raccord `Occ(l) = p_min(e)` est une égalité de premiers (rang), pas de
   contacts ni d'amplitudes ; la seule équation analytique compilée est une somme globale.
   Ce qui manque est donc UNE équation transverse : « la lecture première de rang `n+1` par le membre
   `l` est réalisée par le TERME de `l` dans `ψ` » — une décomposition de `psiRecoveredFromZeros` par
   zéro (énoncé sur `ψ(x) − x`), absente de la base et de Mathlib. Ni les contacts ni l'amplitude
   seuls ne l'apportent ; leur intersection (R) non plus, tant que cette décomposition n'existe pas.

Si la sortie P6 dit autre chose, c'est la sortie qui prime.

## 6. Candidat (C) — le canal énergie (auteur, 2026-09-28, ligne historique Tours 25→27, E25, E101)

Audit contre le code :
- Identité (E) : `‖zeroTerm z* q‖/‖zeroTerm z q‖ = q^{1−2β}·‖ρ‖/‖ρ*‖` — c'est H5, compilable depuis `zeroTerm_norm`.
  Forme générale sur un passage horizontal `e → l` (même `T`, `β_e < β_l`, `l` pas forcément le miroir
  de `e`) : `‖zeroTerm l q‖·‖ρ_e‖ = q^{β_l−β_e}·‖zeroTerm e q‖·‖ρ_l‖`.
- Point 12 de l'auteur, exact et décisif : à UN seul `q`, l'équilibre `ℛ_E(q) = 1` ne force pas
  `β = 1/2` (compensation par le facteur normatif) ; à DEUX premiers distincts `q₁ < q₂`, le facteur
  normatif s'annule et `(q₂/q₁)^{β_l−β_e} = 1` force `β_l = β_e`, contradiction avec `β_e < β_l`.
  Le passage fournit exactement deux raccords : `q₁ = Occ(l) = p_min(e)` et `q₂ = p_min(l)`, avec
  `q₁ < q₂` (`occurrence_lt_expectedMinimumPrime`).
- Tête (« l'unicité de M impose `E₋(q) = E₊(q)` ») : ABSENTE du code, comme pour (A). La sonde P3
  doit faire nommer au compilateur cette égalité comme but résiduel.
- E25 (empiler les étages n'apporte rien) est cohérent avec `mirror_phase_increment_eq` : incréments de
  phase identiques, seule l'amplitude diffère. Aucune expérience numérique nouvelle.

Cibles compilées supplémentaires (même fichier `Terminal/HorizontalExclusion.lean`) :
- **H9 — rapport d'énergie sur un passage horizontal** :
  `theorem amplitude_ratio_sameHeight (e l : TrueZero) {q : ℝ} (hq : 0 < q) :
  ‖zeroTerm l q‖ * ‖zeroPoint l‖ = q ^ (rZeroRadialPosition l.1 − rZeroRadialPosition e.1)
  * (‖zeroTerm e q‖ * ‖zeroPoint e‖)`. (CORRECTION à l'implémentation, 2026-09-28 : la forme d'abord
  écrite ici croisait les normes de support `‖ρ_e‖`/`‖ρ_l‖`, ce qui est FAUX en général ; chaque terme
  s'apparie à sa propre norme. L'hypothèse `hT` n'entre pas dans la preuve, retirée.)
- **H10 — rigidité à deux raccords, nouveau, β-visible** :
  `theorem energy_balance_two_primes_false (e l : TrueZero) (hT : rZeroHeight e.1 = rZeroHeight l.1)
  (hβ : rZeroRadialPosition e.1 < rZeroRadialPosition l.1) {q₁ q₂ : ℝ} (h0 : 0 < q₁) (h12 : q₁ < q₂)
  (h1 : ‖zeroTerm e q₁‖ = ‖zeroTerm l q₁‖) (h2 : ‖zeroTerm e q₂‖ = ‖zeroTerm l q₂‖) : False`.
  Preuve : H9 ×2, diviser, `(q₂/q₁)^{Δβ} = 1` avec `q₂/q₁ > 1` et `Δβ > 0` ⟹ `Real.rpow` > 1, absurde.
  Et la version « une seule égalité ne suffit pas » n'est PAS un théorème à écrire (elle serait un
  énoncé d'existence de compensation) ; on note seulement que H10 exige DEUX premiers.
- **H11 — la prémisse énergétique, honnête** :
  `def PEnergyBalanceAtRaccords : Prop := ∀ p : TZeroPassage, ∀ hE hL, HorizontalMirrorRealization p →
  (‖zeroTerm ⟨e,hE⟩ (occurrence ⟨l,hL⟩)‖ = ‖zeroTerm ⟨l,hL⟩ (occurrence ⟨l,hL⟩)‖ ∧
   ‖zeroTerm ⟨e,hE⟩ (expectedMinimumPrime ⟨l,hL⟩)‖ = ‖zeroTerm ⟨l,hL⟩ (expectedMinimumPrime ⟨l,hL⟩)‖)`
  `theorem riemannHypothesis_of_energyBalance (h : PEnergyBalanceAtRaccords) : RiemannHypothesis`
  (H10 sur chaque passage horizontal ⟹ aucun ⟹ H2) ; `theorem energyBalance_iff_riemannHypothesis`
  (`←` : sous RH aucun passage horizontal, vacuité). ÉTIQUETÉ `↔ RH`.
  Ce que cela change par rapport à `PNoNullPassage` : la prémisse résiduelle n'est plus « ΔT ≠ 0 »
  (β-aveugle) mais une égalité de NORMES DE TERMES aux deux raccords — un énoncé β-visible, dans le
  canal `ψ`, exactement de la nature de ce que la décomposition de `psiRecoveredFromZeros` devrait
  fournir. Le compilateur (P3/P6) doit rendre ce but tel quel.

Sonde P3 (mise à jour) : après P1 + H6, injecter H9 aux deux raccords, puis
`exact energy_balance_two_primes_false ⟨e,hE⟩ ⟨l,hL⟩ hSame hβlt h0 h12 ?_ ?_` : le compilateur doit
rendre EXACTEMENT deux buts `‖zeroTerm e q₁‖ = ‖zeroTerm l q₁‖` et `‖zeroTerm e q₂‖ = ‖zeroTerm l q₂‖`
avec `q₁ = Occ(l)`, `q₂ = p_min(l)`. C'est l'erreur précise demandée. Puis tenter de fermer ces deux
buts avec tout le contexte (`liaison_analytic`, `pair_term_real`, `explicit_term_derivative`,
`entry_separates_in_fiber`, `recovers_beta`, `firstTower_cell_contains_expected`) : rapporter VERBATIM.

## 5. Non-prétentions et discipline

- Aucune prémisse nouvelle, aucun axiome, aucun `sorry` (même dans les sondes). Les sondes ne sont
  pas des cibles `lake build` ; seul `Terminal/HorizontalExclusion.lean` (H1–H8) est compilé et importé.
- `(∀ p, HMR p → False) ↔ RH` (H2) est compilé et étiqueté : HME n'est pas plus faible que RH ;
  c'est une orientation de preuve, pas une réduction logique.
- `main` uniquement ; build PASS ; commit + push ; livraison en français, bloc de build puis bloc
  `RÉFUTÉ / BORNÉ / SÉLECTIONS / RH_FOUND`.
