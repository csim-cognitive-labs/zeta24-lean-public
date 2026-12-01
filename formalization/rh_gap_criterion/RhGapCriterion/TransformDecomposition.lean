/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

import RhGapCriterion.ScaleRigidity

/-!
# Tour 19 — décomposition transformation-conditionnée de l'incrément et de l'énergie

Ce module réalise les objectifs (a)–(c) du Tour 19 (`docs/Strategie_Fondatrice_Recherche_RH.md`,
§29), en réutilisant EXCLUSIVEMENT des actifs déjà prouvés par le programme :
`transition_residue_coboundary_v2`, `lifted_gap_coboundary_v2`,
`canonical_increment_coboundary_v2`, `path_coboundary_identity_v2`,
`path_coboundary_bound_v2` (`ScaleRigidity.lean`), `T_increment_eq_gap_residual`,
`class_projection_complete`, `prime_mod6_state`, `mode_conservation` (`Basic.lean`).

(a) Pour chaque transition primitive `(s,t) ∈ {1,5}²`, l'incrément canonique
`ΔT_n = g_n − log p_n` se décompose EXACTEMENT en innovation arithmétique
`J_n = 6k_n + 3·cross(τ_n) − log p_n` plus un cobord grammatical borné
`φ(s_{n+1}) − φ(s_n)`. La transformation `τ_n` réalisée est UNIQUE (existence et
unicité machine-vérifiées).

(b) Pour toute classification finie `κ : ℕ×ℕ → K` (`K` fini), le noyau d'énergie
tronqué `V_T(X,N) = Σ_{m,n<N} a_m a_n (X − max(p_{m+1},p_{n+1}))_+` se partitionne
EXACTEMENT en `Σ_{k∈K} W_k(X,N)`, sans omission ni double compte — schéma de
partition valable à tout périmètre fini `N`, instance de `Finset.sum_fiberwise`.
C'est la promotion du calcul fini du Round 10 (17 258 classes, reconstruction
6.17e-12) en théorème.

(c) Le cobord grammatical (borné par 1 le long de tout chemin) ne contribue qu'un
terme uniformément borné à toute cible d'énergie sous-exponentielle — réutilisation
directe de `subexponential_of_bounded_additive_correction`.

`rh_claimed = false` partout ; aucun drapeau RH ne bouge dans ce module.
-/

open Finset BigOperators

namespace RhGap

/-! ## (a) Les quatre transformations primitives, exhaustives et disjointes -/

/-- Les quatre transformations primitives de la grammaire mod 6 (états `{1,5}`,
Round 15/19). -/
inductive Transform6
  | tau11 | tau15 | tau51 | tau55
  deriving DecidableEq, Fintype, Repr

/-- La transformation associée à une transition d'états `(s,t)`. -/
def transformOf (s t : ℕ) : Transform6 :=
  if s = 1 ∧ t = 1 then Transform6.tau11
  else if s = 1 ∧ t = 5 then Transform6.tau15
  else if s = 5 ∧ t = 1 then Transform6.tau51
  else Transform6.tau55

/-- **Correspondance exacte transition ↔ transformation (vérifié machine).** Sur les
quatre arêtes du graphe fini `{1,5} × {1,5}`, chaque transformation correspond à
EXACTEMENT une paire d'états : la correspondance est une bijection. -/
theorem transformOf_edge_correspondence {s t : ℕ} (hs : s = 1 ∨ s = 5) (ht : t = 1 ∨ t = 5) :
    (transformOf s t = Transform6.tau11 ↔ s = 1 ∧ t = 1) ∧
    (transformOf s t = Transform6.tau15 ↔ s = 1 ∧ t = 5) ∧
    (transformOf s t = Transform6.tau51 ↔ s = 5 ∧ t = 1) ∧
    (transformOf s t = Transform6.tau55 ↔ s = 5 ∧ t = 5) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [transformOf]

/-- **Exhaustivité et unicité des quatre transformations (Tour 19, vérifié
machine).** Pour tout `n ≥ 2`, la transition de premiers réalise EXACTEMENT une des
quatre transformations `τ_11, τ_15, τ_51, τ_55` — existence (via `transformOf`,
totale) et unicité (fonction bien définie). -/
theorem transform_exhaustive_unique {n : ℕ} (hn : 2 ≤ n) :
    ∃! τ : Transform6, transformOf (p n % 6) (p (n + 1) % 6) = τ :=
  ⟨transformOf (p n % 6) (p (n + 1) % 6), rfl, fun τ' hτ' => hτ'.symm⟩

/-- **Partition en quatre classes disjointes et exhaustives (Tour 19, vérifié
machine).** Corollaire lisible : les quatre transformations couvrent tous les
`n ≥ 2` et s'excluent mutuellement (une seule peut être réalisée). -/
theorem transform_partition {n : ℕ} (hn : 2 ≤ n) :
    (transformOf (p n % 6) (p (n + 1) % 6) = Transform6.tau11 ∨
      transformOf (p n % 6) (p (n + 1) % 6) = Transform6.tau15 ∨
      transformOf (p n % 6) (p (n + 1) % 6) = Transform6.tau51 ∨
      transformOf (p n % 6) (p (n + 1) % 6) = Transform6.tau55) ∧
    ∀ τ1 τ2 : Transform6,
      transformOf (p n % 6) (p (n + 1) % 6) = τ1 →
      transformOf (p n % 6) (p (n + 1) % 6) = τ2 → τ1 = τ2 := by
  refine ⟨?_, fun τ1 τ2 h1 h2 => h1 ▸ h2 ▸ rfl⟩
  cases transformOf (p n % 6) (p (n + 1) % 6) <;> simp

/-! ## (a) L'incrément canonique se relève exactement au-dessus de sa transformation -/

/-- Le résidu réel du gap et le gap entier `gnat` coïncident exactement (les
premiers sont strictement croissants). -/
theorem g_eq_gnat_cast (n : ℕ) : g n = (gnat n : ℤ) := by
  have hle : p n ≤ p (n + 1) := (p_strictMono (Nat.lt_succ_self n)).le
  simp [g, gnat, Nat.cast_sub hle]

/-- **Existence du lift exact (Tour 19, vérifié machine).** Pour `n ≥ 2`, le gap
`gnat n` se relève exactement au-dessus du résidu de transition
`transitionResidueV2 (p n % 6) (p (n+1) % 6)` : il existe `k` tel que
`gnat n = 6k + transitionResidueV2(s,t)`. -/
theorem gap_transition_residue_exists {n : ℕ} (hn : 2 ≤ n) :
    ∃ k : ℤ, (gnat n : ℤ) = 6 * k + transitionResidueV2 (p n % 6) (p (n + 1) % 6) := by
  have hs := prime_mod6_state hn
  have ht := prime_mod6_state (show 2 ≤ n + 1 by omega)
  obtain ⟨h0, h2, h4⟩ := class_projection_complete hn
  have hdm : gnat n = 6 * (gnat n / 6) + gnat n % 6 := (Nat.div_add_mod (gnat n) 6).symm
  refine ⟨(gnat n / 6 : ℕ), ?_⟩
  rcases hs with hs1 | hs1 <;> rcases ht with ht1 | ht1
  · have hmod : gnat n % 6 = 0 := h0.mpr (by omega)
    have hnat : gnat n = 6 * (gnat n / 6) + 0 := by omega
    have hcast : (gnat n : ℤ) = 6 * (gnat n / 6 : ℕ) + 0 := by exact_mod_cast hnat
    simpa [transitionResidueV2, hs1, ht1] using hcast
  · have hmod : gnat n % 6 = 4 := h4.mpr ⟨hs1, ht1⟩
    have hnat : gnat n = 6 * (gnat n / 6) + 4 := by omega
    have hcast : (gnat n : ℤ) = 6 * (gnat n / 6 : ℕ) + 4 := by exact_mod_cast hnat
    simpa [transitionResidueV2, hs1, ht1] using hcast
  · have hmod : gnat n % 6 = 2 := h2.mpr ⟨hs1, ht1⟩
    have hnat : gnat n = 6 * (gnat n / 6) + 2 := by omega
    have hcast : (gnat n : ℤ) = 6 * (gnat n / 6 : ℕ) + 2 := by exact_mod_cast hnat
    simpa [transitionResidueV2, hs1, ht1] using hcast
  · have hmod : gnat n % 6 = 0 := h0.mpr (by omega)
    have hnat : gnat n = 6 * (gnat n / 6) + 0 := by omega
    have hcast : (gnat n : ℤ) = 6 * (gnat n / 6 : ℕ) + 0 := by exact_mod_cast hnat
    simpa [transitionResidueV2, hs1, ht1] using hcast

/-- **(a) Décomposition transformation-conditionnée de l'incrément (Tour 19,
vérifié machine, IDENTITÉ à tout périmètre `n ≥ 2`).** Il existe une unique
transformation `τ` (réalisée par `(p n, p (n+1)) mod 6`) et un lift entier `k` tels
que
`ΔT_n = (6k + 3·cross(τ) − log p_n) + (φ(s_{n+1}) − φ(s_n))`,
c'est-à-dire innovation arithmétique `J_n` plus cobord grammatical borné. Compose
`gap_transition_residue_exists`, `lifted_gap_coboundary_v2`,
`canonical_increment_coboundary_v2`, `g_eq_gnat_cast` et `T_increment_eq_gap_residual`. -/
theorem transformation_conditioned_increment_decomposition {n : ℕ} (hn : 2 ≤ n) :
    ∃ (τ : Transform6) (k : ℤ),
      transformOf (p n % 6) (p (n + 1) % 6) = τ ∧
      Tmode (n + 1) - Tmode n =
        (6 * (k : ℝ) + 3 * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
            - Real.log (p n))
          + ((grammarPotentialV2 (p (n + 1) % 6) : ℝ)
              - (grammarPotentialV2 (p n % 6) : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hs : p n % 6 = 1 ∨ p n % 6 = 5 := prime_mod6_state hn
  have ht : p (n + 1) % 6 = 1 ∨ p (n + 1) % 6 = 5 :=
    prime_mod6_state (show 2 ≤ n + 1 by omega)
  obtain ⟨k, hk⟩ := gap_transition_residue_exists hn
  refine ⟨transformOf (p n % 6) (p (n + 1) % 6), k, rfl, ?_⟩
  have hlift : (gnat n : ℤ) =
      6 * k + 3 * grammarCrossV2 (p n % 6) (p (n + 1) % 6)
        + grammarPotentialV2 (p (n + 1) % 6) - grammarPotentialV2 (p n % 6) :=
    lifted_gap_coboundary_v2 (gnat n) k (p n % 6) (p (n + 1) % 6) hs ht hk
  have hliftR : (gnat n : ℝ) =
      6 * (k : ℝ) + 3 * (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
        + (grammarPotentialV2 (p (n + 1) % 6) : ℝ)
        - (grammarPotentialV2 (p n % 6) : ℝ) := by exact_mod_cast hlift
  have hcob := canonical_increment_coboundary_v2 (gnat n : ℝ) (Real.log (p n)) (k : ℝ)
      (grammarCrossV2 (p n % 6) (p (n + 1) % 6) : ℝ)
      (grammarPotentialV2 (p n % 6) : ℝ) (grammarPotentialV2 (p (n + 1) % 6) : ℝ) hliftR
  have hgg : (g n : ℝ) = (gnat n : ℝ) := by exact_mod_cast g_eq_gnat_cast n
  rw [T_increment_eq_gap_residual hn1, hgg]
  exact hcob

/-! ## (b) Partition finie exacte de l'énergie par classes de l'état complet -/

/-- Terme élémentaire du noyau d'énergie exact (Round 9A/10) : `a_m a_n (X −
max(p_{m+1}, p_{n+1}))_+`. -/
noncomputable def energyTerm (a : ℕ → ℝ) (X : ℝ) (m n : ℕ) : ℝ :=
  a m * a n * max (X - max ((p (m + 1) : ℝ)) ((p (n + 1) : ℝ))) 0

/-- Noyau d'énergie exact tronqué au périmètre `N`. -/
noncomputable def VTkernel (a : ℕ → ℝ) (X : ℝ) (N : ℕ) : ℝ :=
  ∑ m ∈ range N, ∑ n ∈ range N, energyTerm a X m n

/-- **(b) Schéma de partition finie de l'énergie par classes (Tour 19, vérifié
machine, IDENTITÉ à tout périmètre fini `N`).** Pour TOUTE classification finie
`κ : ℕ×ℕ → K` (`K` fini muni de l'égalité décidable) — en particulier
`κ = (τ, τ', F, F', ordre, cellule de densité)` — le noyau d'énergie tronqué se
décompose EXACTEMENT en somme des classes `W_k`, sans omission ni double compte.
C'est la promotion du calcul fini du Round 10 (17 258 classes non tautologiques,
reconstruction 6.17e-12) en schéma de théorème valable pour tout `N` et toute
classification finie. -/
theorem energy_kernel_class_partition {K : Type*} [DecidableEq K] [Fintype K]
    (a : ℕ → ℝ) (X : ℝ) (N : ℕ) (κ : ℕ × ℕ → K) :
    ∑ k : K,
        ∑ mn ∈ (range N ×ˢ range N).filter (fun mn => κ mn = k), energyTerm a X mn.1 mn.2
      = VTkernel a X N := by
  have h := Finset.sum_fiberwise (range N ×ˢ range N) κ
    (fun mn => energyTerm a X mn.1 mn.2)
  rw [h, VTkernel, Finset.sum_product]

/-! ## (c) Le cobord grammatical ne contribue qu'un terme borné à l'énergie -/

/-- **(c) Le cobord grammatical préserve la sous-exponentialité de toute cible
d'énergie (Tour 19, réutilisation directe de
`subexponential_of_bounded_additive_correction`).** Si l'innovation arithmétique
seule (`Jsum`) est dominée par une borne sous-exponentielle `G`, et si le cobord
grammatical (`PhiBoundary`) est borné par 1 le long de tout chemin
(`path_coboundary_bound_v2`), alors l'incrément complet (`Jsum + PhiBoundary`)
reste sous-exponentiel, avec le même exposant. -/
theorem coboundary_preserves_subexponential_target
    (Jsum PhiBoundary G : ℝ → ℝ)
    (hG : Subexponential G)
    (hbound : ∀ u ≥ 0, |PhiBoundary u| ≤ 1)
    (hJ : ∀ u ≥ 0, |Jsum u| ≤ G u) :
    Subexponential (fun u => |Jsum u + PhiBoundary u|) := by
  apply subexponential_of_bounded_additive_correction
    (fun u => |Jsum u + PhiBoundary u|) G 1 (by norm_num) hG
  intro u hu
  have h1 : |Jsum u + PhiBoundary u| ≤ |Jsum u| + |PhiBoundary u| := abs_add_le _ _
  have h2 := hJ u hu
  have h3 := hbound u hu
  linarith

/-- Corollaire direct sur les chemins finis : la partie cobord d'une somme de
chemin (bornée par `path_coboundary_bound_v2`) ne peut jamais transformer une
innovation sous-exponentielle en cible qui ne l'est pas — instanciation de
`coboundary_preserves_subexponential_target` avec `G` la borne de l'innovation
seule et `PhiBoundary` la différence de potentiel `φ(N) − φ(0)`, elle-même bornée
par `unit_potential_difference_bound_v2`. -/
theorem grammar_coboundary_does_not_break_subexponentiality
    (innovation phi : ℕ → ℝ) (G : ℝ → ℝ)
    (hphi : ∀ n, 0 ≤ phi n ∧ phi n ≤ 1)
    (hG : Subexponential G)
    (hJ : ∀ N : ℕ, |∑ n ∈ range N, innovation n| ≤ G (N : ℝ)) :
    ∀ N : ℕ, |∑ n ∈ range N, (innovation n + (phi (n + 1) - phi n))| ≤ G (N : ℝ) + 1 := by
  intro N
  have hb := path_coboundary_bound_v2 innovation phi N hphi
  exact le_trans hb (by linarith [hJ N])

end RhGap

/-!
## Audit d'axiomes (Tour 19)
-/

#print axioms RhGap.transformOf_edge_correspondence
#print axioms RhGap.transform_exhaustive_unique
#print axioms RhGap.transform_partition
#print axioms RhGap.g_eq_gnat_cast
#print axioms RhGap.gap_transition_residue_exists
#print axioms RhGap.transformation_conditioned_increment_decomposition
#print axioms RhGap.energy_kernel_class_partition
#print axioms RhGap.coboundary_preserves_subexponential_target
#print axioms RhGap.grammar_coboundary_does_not_break_subexponentiality
