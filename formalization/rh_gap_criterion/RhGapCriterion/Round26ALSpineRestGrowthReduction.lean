/-
Copyright © 2026 Charles S. Tous droits réservés.
Enveloppe Soleau INPI n° DSO2026044645, déposée le 15/11/2026. Voir COPYRIGHT.md et THIRD_PARTY_NOTICES.md à la racine du dépôt.
-/

/-
Copyright (c) 2026 csim-cognitive-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: csim-cognitive-labs, Claude Opus 5
-/
import RhGapCriterion.Round26B4LosslessRigiditySpine
import RhGapCriterion.OfflineZeroIncompatibility
import RhGapCriterion.LiZeroSideAmplification

/-!
# Tour 10AL — la spine sans perte transfère l'obstruction sur le RESTE ÉTIQUETÉ

Ce module ne crée AUCUNE grammaire, AUCUNE énergie, AUCUNE rigidité nouvelle, AUCUN alphabet.
Il compose deux bibliothèques déjà compilées qui n'avaient jamais été composées :

* le **Round 25** (`OfflineZeroIncompatibility.lean`, 2026-07-21) qui identifie EXACTEMENT le
  terme individuel d'un zéro, évalué aux points réels, au mode d'échelle `zeroMode`
  (`offline_zero_channel_eq_zeroMode`) ;
* le **Tour 10AJ** (`Round26B4ReflectedPairLabelledTransport.lean`) qui décompose la somme
  totale côté zéros en `LEFT + RIGHT + REST` avec un `REST` **explicite**
  (`reflectedPairRest`, somme sur le complément du support de la paire réfléchie), jamais
  défini par soustraction.

## Ce que le Round 25 laissait ouvert

`exact_metapattern_excludes_exponential_scale_growth` prend DEUX hypothèses ouvertes :

```text
hWT        : Subexponential ‖WT‖                       (LEMMA-T-SPECTRAL-RIGIDITY)
hnoncancel : WindowRemainderNonCancellation R (Re ρ)   (reste ABSTRAIT, non construit)
```

Le reste `R` y est un paramètre arbitraire : rien ne le relie aux autres zéros.

## Ce que ce module change

En instanciant la décomposition étiquetée de la spine, le reste cesse d'être un paramètre :
c'est `reflectedPairRest ρ`, la somme sur les zéros AUTRES que les deux membres de la paire
réfléchie. On peut alors SUPPRIMER `hnoncancel` et le remplacer par une CONCLUSION :

```text
Re ρ > 1/2  →  Subexponential (canal total)
            →  ExponentialGrowthAlong ‖REST étiqueté‖ (Re ρ - 1/2)
```

L'obstruction n'est plus « un reste inconnu pourrait compenser » : elle est l'énoncé, portant
sur un objet arithmétique explicite, que le reste étiqueté ne croît PAS au taux du membre
hors ligne. C'est une arête strictement plus petite que celle du Round 25 (une hypothèse
ouverte au lieu de deux), et elle est stationnée sur le porteur pré-quotient de la spine :
aucun `reflectedPairRatio`, aucun quotient, aucune énergie.

## Le seul énoncé INCONDITIONNEL du module (§4.0)

```text
1/2 < Re ρ  →  0 < U  →
  ‖A ρ‖·e^{(Re ρ - 1/2)U} - ‖A (reflectConjZero ρ)‖
    ≤ ‖canal total‖ + ‖RESTE ÉTIQUETÉ‖
```

Aucune hypothèse ouverte, aucune prémisse RH-équivalente. C'est la forme exacte, démontrée,
de l'incompatibilité arithmétique cherchée : un zéro hors ligne force la SOMME de deux
quantités explicites à croître exponentiellement. Ce qui reste ouvert est uniquement de savoir
LAQUELLE des deux porte cette croissance.

## Audit de portée — à ne pas surinterpréter

`ZeroSideChannelSubexponential` est de force RH (c'est LEMMA-T-SPECTRAL-RIGIDITY, déjà
documentée comme telle dans `Basic.lean`). Ce module ne la prouve pas et ne prétend pas
qu'elle soit nécessaire ou minimale.

La CONJONCTION `ZeroSideChannelSubexponential ∧ ReflectedPairRestSubexponential` est un
critère SUFFISANT pour RH (§4.e) et elle est aussi impliquée par RH — chacun des deux
conjoints l'étant séparément, le second de façon VACUE (sa prémisse `1/2 < Re ρ` est vide
sous RH). Elle est donc RH-équivalente en tant que conjonction. Le progrès de ce module
n'est PAS cette équivalence : c'est (i) §4.0, inconditionnel ; (ii) la suppression de
l'hypothèse `WindowRemainderNonCancellation` du Round 25, remplacée par une CONCLUSION
(§4.a) ; (iii) la démonstration de la décomposition que le Round 25 devait admettre comme
paramètre `hdecomp`.

`RIEMANN_HYPOTHESIS_COMPILED = false`.
-/

open Complex

noncomputable section

namespace RhGap

/-! ## §1 — Les trois canaux réétalonnés sur l'échelle logarithmique

Le réétalonnage `exp(-U/2)` est EXACTEMENT celui de `perronResidueProjection` déjà utilisé
par le Round 25 ; aucune normalisation nouvelle n'est introduite.
-/

/-- Canal total côté zéros, réétalonné : `e^{-U/2} · Σ' ρ, terme(e^U, ρ)`. -/
noncomputable def rescaledZeroSideChannel (U : ℝ) : ℂ :=
  (Real.exp (-U / 2) : ℂ) *
    ∑' τ : {ρ : ℂ // IsNontrivialZetaZero ρ}, nontrivialZeroResidueTerm (Real.exp U) τ

/-- Le RESTE ÉTIQUETÉ de la paire réfléchie, réétalonné. C'est la somme sur les zéros AUTRES
que les deux membres de la paire : un objet explicite, jamais défini par soustraction. -/
noncomputable def rescaledReflectedPairRest
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (U : ℝ) : ℂ :=
  (Real.exp (-U / 2) : ℂ) * reflectedPairRest ρ (Real.exp U)

/-! ## §2 — La décomposition étiquetée, transportée sur l'échelle logarithmique -/

/-- **§2.a — DÉCOMPOSITION SANS PERTE SUR L'ÉCHELLE LOGARITHMIQUE.**

Pour `U > 0`, le canal total réétalonné est exactement

```text
zeroMode ρ (amplitude ρ) U
+ zeroMode (reflectConjZero ρ) (amplitude (reflectConjZero ρ)) U
+ REST étiqueté réétalonné
```

Les deux membres de la paire réfléchie restent NOMMÉS SÉPARÉMENT, le reste est explicite,
aucun terme n'est perdu. C'est la jonction, jamais écrite jusqu'ici, entre la décomposition
étiquetée du Tour 10AJ et l'identification mode-résidu du Round 25. -/
theorem rescaledZeroSideChannel_eq_left_add_right_add_rest
    {U : ℝ} (hU : 0 < U)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : (ρ : ℂ).re ≠ 1 / 2) :
    rescaledZeroSideChannel U
      = zeroMode (ρ : ℂ) (offlineZeroAmplitude (ρ : ℂ)) U
        + zeroMode ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)
            (offlineZeroAmplitude ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ))
            U
        + rescaledReflectedPairRest ρ U := by
  have hx : 1 < Real.exp U := by
    have h := Real.exp_lt_exp.mpr hU
    rwa [Real.exp_zero] at h
  have hsplit := tsum_eq_reflectedPair_left_add_right_add_rest hx hoff
  unfold rescaledZeroSideChannel rescaledReflectedPairRest
  rw [hsplit, mul_add, mul_add,
    offline_zero_channel_eq_zeroMode (reflectedPairLeft ρ) U,
    offline_zero_channel_eq_zeroMode (reflectedPairRight ρ) U]
  rfl

/-! ## §3 — Croissance exacte du membre hors ligne, et petitesse de son réfléchi -/

/-- **§3.a** Norme exacte du mode du membre de départ : `‖A‖ · e^{(Re ρ - 1/2)U}`. Instance
directe de `zeroMode_norm`, sans estimation. -/
theorem norm_left_mode
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) (U : ℝ) :
    ‖zeroMode (ρ : ℂ) (offlineZeroAmplitude (ρ : ℂ)) U‖
      = ‖offlineZeroAmplitude (ρ : ℂ)‖ * Real.exp (((ρ : ℂ).re - 1 / 2) * U) :=
  zeroMode_norm _ _ _

/-- **§3.b** Le mode du membre RÉFLÉCHI est borné par son amplitude sur `U ≥ 0` : son exposant
est exactement l'opposé de celui du membre de départ (`reflectConjZero_re`). Aucune hypothèse
de non-annulation n'est requise ici. -/
theorem norm_right_mode_le
    (ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) {U : ℝ} (hU : 0 ≤ U)
    (hoff : 1 / 2 < (ρ : ℂ).re) :
    ‖zeroMode ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)
        (offlineZeroAmplitude ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ))
        U‖
      ≤ ‖offlineZeroAmplitude
          ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)‖ := by
  rw [zeroMode_norm, reflectConjZero_re]
  have hexp : Real.exp ((1 - (ρ : ℂ).re - 1 / 2) * U) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hneg : 1 - (ρ : ℂ).re - 1 / 2 ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg hneg hU
  calc ‖offlineZeroAmplitude
          ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)‖
        * Real.exp ((1 - (ρ : ℂ).re - 1 / 2) * U)
      ≤ ‖offlineZeroAmplitude
          ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)‖ * 1 :=
        mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
    _ = _ := mul_one _

/-! ## §4 — LE RÉSULTAT : la charge tombe entièrement sur le RESTE ÉTIQUETÉ -/

/-- Sous-exponentialité du canal total côté zéros. C'est `LEMMA-T-SPECTRAL-RIGIDITY` sur le
porteur étiqueté de la spine : NON prouvée ici, de force RH, jamais un axiome. -/
def ZeroSideChannelSubexponential : Prop :=
  Subexponential (fun U => ‖rescaledZeroSideChannel U‖)

/-- Sous-exponentialité du RESTE ÉTIQUETÉ, pour chaque zéro hors ligne. C'est l'arête exacte
isolée par ce module : elle porte sur un objet arithmétique EXPLICITE (la somme sur les zéros
autres que la paire réfléchie), pas sur un reste abstrait. -/
def ReflectedPairRestSubexponential : Prop :=
  ∀ ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}, 1 / 2 < (ρ : ℂ).re →
    Subexponential (fun U => ‖rescaledReflectedPairRest ρ U‖)

/-- **§4.0 — MINORATION EXPONENTIELLE INCONDITIONNELLE.**

Aucune hypothèse ouverte. Pour tout zéro non trivial avec `Re ρ > 1/2` et tout `U > 0` :

```text
‖A ρ‖ · e^{(Re ρ - 1/2)U} - ‖A (reflectConjZero ρ)‖
  ≤ ‖canal total réétalonné‖ + ‖RESTE ÉTIQUETÉ réétalonné‖
```

C'est l'incompatibilité arithmétique cherchée par la mission, sous sa forme exacte et
DÉMONTRÉE : un zéro hors ligne force la paire (canal total, reste étiqueté) à croître
exponentiellement au taux exact `Re ρ - 1/2`, sur des objets explicites, sans quotient, sans
énergie, sans `Complex.re` appliqué à un porteur d'identité, et sans aucune prémisse
RH-équivalente.

Ce qu'elle NE dit PAS : laquelle des deux quantités porte la croissance. C'est exactement
l'arête restante. -/
theorem offline_forces_total_plus_rest_exponential_lower_bound
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : 1 / 2 < (ρ : ℂ).re)
    {U : ℝ} (hU : 0 < U) :
    ‖offlineZeroAmplitude (ρ : ℂ)‖ * Real.exp (((ρ : ℂ).re - 1 / 2) * U)
        - ‖offlineZeroAmplitude
            ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)‖
      ≤ ‖rescaledZeroSideChannel U‖ + ‖rescaledReflectedPairRest ρ U‖ := by
  set A : ℂ := offlineZeroAmplitude (ρ : ℂ) with hAdef
  set A' : ℂ :=
    offlineZeroAmplitude ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)
    with hA'def
  have hdec := rescaledZeroSideChannel_eq_left_add_right_add_rest hU (ne_of_gt hoff)
  have hrewrite :
      zeroMode (ρ : ℂ) A U
        = rescaledZeroSideChannel U
          - zeroMode ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) A' U
          - rescaledReflectedPairRest ρ U := by
    rw [hdec, hAdef, hA'def]; ring
  have hmode : ‖zeroMode (ρ : ℂ) A U‖ = ‖A‖ * Real.exp (((ρ : ℂ).re - 1 / 2) * U) :=
    zeroMode_norm _ _ _
  have hmode' :
      ‖zeroMode ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) A' U‖ ≤ ‖A'‖ :=
    norm_right_mode_le ρ hU.le hoff
  have htri :
      ‖zeroMode (ρ : ℂ) A U‖
        ≤ ‖rescaledZeroSideChannel U‖
          + ‖zeroMode ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) A' U‖
          + ‖rescaledReflectedPairRest ρ U‖ := by
    rw [hrewrite]
    have h1 := norm_sub_le
      (rescaledZeroSideChannel U
        - zeroMode ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) A' U)
      (rescaledReflectedPairRest ρ U)
    have h2 := norm_sub_le (rescaledZeroSideChannel U)
      (zeroMode ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) A' U)
    linarith
  linarith [hmode, hmode', htri]

/-- **§4.a — THÉORÈME DE TRANSFERT DE CHARGE.**

Si `ρ` est hors ligne du bon côté (`Re ρ > 1/2`) et si le canal total côté zéros est
sous-exponentiel, alors le RESTE ÉTIQUETÉ — la somme sur TOUS les autres zéros — croît
exponentiellement au taux EXACT `Re ρ - 1/2` du membre hors ligne.

Aucune hypothèse de non-compensation n'est utilisée : elle est ici la CONCLUSION, pas une
prémisse. C'est la différence exacte avec `exact_metapattern_excludes_exponential_scale_growth`
(Round 25), qui devait admettre `WindowRemainderNonCancellation` sur un reste abstrait.

CONSERVATION : identité complexe des deux membres préservée (ils restent nommés séparément),
phase préservée (aucune norme n'est prise avant le dernier pas), reste explicite non
soustractif. Aucun opérateur non injectif fondationnel. -/
theorem offline_reflected_pair_forces_rest_exponential_growth
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : 1 / 2 < (ρ : ℂ).re)
    (hsub : ZeroSideChannelSubexponential) :
    ExponentialGrowthAlong (fun U => ‖rescaledReflectedPairRest ρ U‖)
      ((ρ : ℂ).re - 1 / 2) := by
  set b : ℝ := (ρ : ℂ).re - 1 / 2 with hbdef
  have hb : 0 < b := by rw [hbdef]; linarith
  set A : ℂ := offlineZeroAmplitude (ρ : ℂ) with hAdef
  have hAne : A ≠ 0 := offline_zero_mode_amplitude_ne_zero ρ.property hoff
  have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  set A' : ℂ :=
    offlineZeroAmplitude ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ)
    with hA'def
  have hA'nonneg : 0 ≤ ‖A'‖ := norm_nonneg _
  obtain ⟨C, hC, hbound⟩ := hsub (b / 2) (by linarith)
  refine ⟨‖A‖ / 2, by linarith, ?_⟩
  intro N
  set T₀ : ℝ := max 1 ((2 * C + 2 * ‖A'‖) / ‖A‖) with hT₀def
  have hT₀one : (1 : ℝ) ≤ T₀ := le_max_left _ _
  have hT₀pos : (0 : ℝ) < T₀ := lt_of_lt_of_le one_pos hT₀one
  have hT₀ratio : (2 * C + 2 * ‖A'‖) / ‖A‖ ≤ T₀ := le_max_right _ _
  set U : ℝ := max (max N 1) ((2 / b) * Real.log T₀) with hUdef
  have hUN : N ≤ U := le_trans (le_max_left _ _) (le_max_left _ _)
  have hU1 : (1 : ℝ) ≤ U := le_trans (le_max_right _ _) (le_max_left _ _)
  have hU0 : (0 : ℝ) < U := lt_of_lt_of_le one_pos hU1
  have hUlog : (2 / b) * Real.log T₀ ≤ U := le_max_right _ _
  refine ⟨U, hUN, ?_⟩
  -- `t := e^{(b/2)U}` domine `T₀`.
  set t : ℝ := Real.exp ((b / 2) * U) with htdef
  have htpos : 0 < t := Real.exp_pos _
  have hT₀t : T₀ ≤ t := by
    have hlog : Real.log T₀ ≤ (b / 2) * U := by
      have hb2 : 0 < b / 2 := by linarith
      have := mul_le_mul_of_nonneg_left hUlog hb2.le
      calc Real.log T₀ = (b / 2) * ((2 / b) * Real.log T₀) := by
            field_simp
        _ ≤ (b / 2) * U := this
    calc T₀ = Real.exp (Real.log T₀) := (Real.exp_log hT₀pos).symm
      _ ≤ t := Real.exp_le_exp.mpr hlog
  have ht1 : (1 : ℝ) ≤ t := le_trans hT₀one hT₀t
  have htratio : (2 * C + 2 * ‖A'‖) / ‖A‖ ≤ t := le_trans hT₀ratio hT₀t
  -- `e^{bU} = t * t`.
  have hsq : Real.exp (b * U) = t * t := by
    rw [htdef, ← Real.exp_add]
    congr 1
    ring
  -- Bornes sur les trois composantes.
  have hmode : ‖zeroMode (ρ : ℂ) A U‖ = ‖A‖ * (t * t) := by
    rw [zeroMode_norm, ← hbdef, hsq]
  have hmode' :
      ‖zeroMode ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) A' U‖ ≤ ‖A'‖ :=
    norm_right_mode_le ρ hU0.le hoff
  have htotal : ‖rescaledZeroSideChannel U‖ ≤ C * t := hbound U hU0.le
  -- Inégalité triangulaire à partir de la décomposition étiquetée.
  have hdec := rescaledZeroSideChannel_eq_left_add_right_add_rest hU0 (ne_of_gt hoff)
  have hrewrite :
      zeroMode (ρ : ℂ) A U
        = rescaledZeroSideChannel U
          - zeroMode ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) A' U
          - rescaledReflectedPairRest ρ U := by
    rw [hdec, hAdef, hA'def]; ring
  have htri :
      ‖zeroMode (ρ : ℂ) A U‖
        ≤ ‖rescaledZeroSideChannel U‖
          + ‖zeroMode ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) A' U‖
          + ‖rescaledReflectedPairRest ρ U‖ := by
    rw [hrewrite]
    calc ‖rescaledZeroSideChannel U
            - zeroMode ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) A' U
            - rescaledReflectedPairRest ρ U‖
        ≤ ‖rescaledZeroSideChannel U
            - zeroMode ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) A' U‖
          + ‖rescaledReflectedPairRest ρ U‖ := norm_sub_le _ _
      _ ≤ (‖rescaledZeroSideChannel U‖
            + ‖zeroMode ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) A' U‖)
          + ‖rescaledReflectedPairRest ρ U‖ := by
        have := norm_sub_le (rescaledZeroSideChannel U)
          (zeroMode ((reflectConjZero ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}) : ℂ) A' U)
        linarith
  -- Arithmétique finale.
  have hkey : C * t + ‖A'‖ ≤ ‖A‖ / 2 * (t * t) := by
    have hstep : (2 * C + 2 * ‖A'‖) ≤ t * ‖A‖ :=
      (div_le_iff₀ hApos).mp htratio
    nlinarith [htpos, ht1, hA'nonneg, hC]
  have hgoal : ‖A‖ / 2 * Real.exp (b * U) ≤ ‖rescaledReflectedPairRest ρ U‖ := by
    rw [hsq]
    nlinarith [htri, hmode, hmode', htotal, hkey]
  exact hgoal

/-- **§4.b — CONSÉQUENCE IMMÉDIATE : exclusion d'un zéro hors ligne.**

Si le canal total est sous-exponentiel ET si le RESTE ÉTIQUETÉ l'est aussi, aucun zéro non
trivial n'a `Re ρ > 1/2`. Contradiction directe entre la croissance forcée de §4.a et la
sous-exponentialité, via `growth_contradicts_subexponential`. -/
theorem no_offline_zero_of_channel_and_rest_subexponential
    (hchan : ZeroSideChannelSubexponential)
    (hrest : ReflectedPairRestSubexponential)
    {ρ : {ρ : ℂ // IsNontrivialZetaZero ρ}} (hoff : 1 / 2 < (ρ : ℂ).re) :
    False :=
  growth_contradicts_subexponential (a := (ρ : ℂ).re - 1 / 2) (by linarith)
    (hrest ρ hoff) (offline_reflected_pair_forces_rest_exponential_growth hoff hchan)

/-- **§4.c — Borne supérieure sur la partie réelle.** -/
theorem re_le_half_of_channel_and_rest_subexponential
    (hchan : ZeroSideChannelSubexponential)
    (hrest : ReflectedPairRestSubexponential)
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    ρ.re ≤ 1 / 2 := by
  by_contra hgt
  push_neg at hgt
  exact no_offline_zero_of_channel_and_rest_subexponential hchan hrest
    (ρ := ⟨ρ, hρ⟩) hgt

/-- **§4.d — LIGNE CRITIQUE, puis RH.** La symétrie fonctionnelle `ρ ↦ 1 - ρ`
(`isNontrivialZetaZero_one_sub`) transforme la borne supérieure de §4.c en égalité exacte,
via `functional_symmetry_forces_exact_half`.

Statut honnête : `ZeroSideChannelSubexponential` est de force RH. Ce théorème n'est donc PAS
une preuve de RH ; c'est la chaîne complète qui montre que, une fois cette hypothèse posée,
la SEULE arête restante est la sous-exponentialité du RESTE ÉTIQUETÉ. -/
theorem critical_line_of_channel_and_rest_subexponential
    (hchan : ZeroSideChannelSubexponential)
    (hrest : ReflectedPairRestSubexponential)
    {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    ρ.re = 1 / 2 := by
  refine functional_symmetry_forces_exact_half {z : ℂ | IsNontrivialZetaZero z}
    (fun z hz => isNontrivialZetaZero_one_sub hz)
    (fun z hz => re_le_half_of_channel_and_rest_subexponential hchan hrest hz) ρ hρ

/-- **§4.e — RH conditionnelle, forme `RiemannHypothesis`.** -/
theorem riemannHypothesis_of_channel_and_rest_subexponential
    (hchan : ZeroSideChannelSubexponential)
    (hrest : ReflectedPairRestSubexponential) :
    RiemannHypothesis :=
  fun ρ hzero hntriv hne =>
    critical_line_of_channel_and_rest_subexponential hchan hrest ⟨hzero, hntriv, hne⟩

/-! ## §5 — Audit de circularité de l'arête isolée

`ReflectedPairRestSubexponential` :

```text
USES_RE_EQ_HALF                                  = false
USES_REFLECT_FIXED_AS_HYPOTHESIS                 = false
USES_ReflectedPairRatioScaleInvariant            = false
USES_zeroMemberState                             = false
```

Elle porte sur `reflectedPairRest`, défini AVANT toute mention de la ligne critique, comme
somme sur le complément du support de la paire. Statut correct et sans complaisance :

```text
REST_SUBEXPONENTIALITY_IMPLIED_BY_RH             = true (VACUEMENT : prémisse vide sous RH)
REST_SUBEXPONENTIALITY_IMPLIES_RH_ALONE          = NOT_PROVED (il faut aussi le canal total)
CONJUNCTION_IS_RH_EQUIVALENT                     = true
CONJUNCTION_IS_A_REDUCTION                       = false
```

Autrement dit §4.b–§4.e forment un CRITÈRE SUFFISANT RH-équivalent, pas une réduction ; seul
§4.0 est un énoncé inconditionnel, et §4.a est une décharge d'hypothèse par rapport au
Round 25. C'est cette distinction, et non l'équivalence, qui doit être reportée dans les
maîtres.
-/

end RhGap

/-!
## Audit des axiomes
-/

#print axioms RhGap.rescaledZeroSideChannel_eq_left_add_right_add_rest
#print axioms RhGap.norm_right_mode_le
#print axioms RhGap.offline_forces_total_plus_rest_exponential_lower_bound
#print axioms RhGap.offline_reflected_pair_forces_rest_exponential_growth
#print axioms RhGap.no_offline_zero_of_channel_and_rest_subexponential
#print axioms RhGap.re_le_half_of_channel_and_rest_subexponential
#print axioms RhGap.critical_line_of_channel_and_rest_subexponential
#print axioms RhGap.riemannHypothesis_of_channel_and_rest_subexponential
