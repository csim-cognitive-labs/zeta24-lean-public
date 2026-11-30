# Tour 10DA — Expériences discriminantes

Deux scripts, exécutés avec `./venv/bin/python`. Sorties brutes conservées en `.out.json`.
Aucune expérience ne devient un théorème : les verdicts ci-dessous sont des **mesures**.

```text
rank_one_collapse.py       → rank_one_collapse.out.json
zeta_content_separation.py → zeta_content_separation.out.json   (mpmath, dps=30)
```

---

## E1 — L'algèbre finie de 10CZ, recalculée

| τ | rang | ‖τ‖op | `τ τ* τ = τ` |
|---|---|---|---|
| τ11 = vvᵀ | 1 | 1.000000 | vrai |
| τ15 = wvᵀ | 1 | 1.000000 | vrai |
| τ51 = vwᵀ | 1 | 1.000000 | vrai |
| τ55 = wwᵀ | 1 | 1.000000 | vrai |

Le fait 10CZ est confirmé indépendamment. Ce qui suit mesure ce qu'il **implique**.

---

## E2 — Le collapse : quelles hypothèses contraignent quoi

Balayage `z = m·e^{iφ}` sur 9 modules × 6 phases × 4 transitions, tolérance `1e-6`.
Pour chaque hypothèse on relève l'ensemble des modules admissibles et la dépendance
en phase (gate G2).

```text
H2  T T* T = T        modules admissibles = {0.9999999, 1.0, 1.0000001}   phase-safe
H8  T*T = τ*τ         modules admissibles = {0.9999999, 1.0, 1.0000001}   phase-safe
H3  ‖T‖ ≤ 1           modules admissibles = {m ≤ 1}                       phase-safe
H12 ‖T‖ ≤ 1.5         modules admissibles = {m ≤ 1.25}                    phase-safe
H13 specrad ≤ 1       modules admissibles = TOUS, jusqu'à 4.0             phase-safe
```

**Lectures.**

1. H2 et H8 découpent exactement `‖z‖ = 1` — donc exactement `d = 0`.
2. H3 découpe `‖z‖ ≤ 1` ; la réflexion (`ρ⋆ = 1 − conj ρ`, rayon réciproque) referme sur
   `‖z‖ = 1`. **La gate G4 est donc réellement productive** : une borne unilatérale suffit.
3. H12 avec `C > 1` sur un **bloc isolé** admet `m = 1.25` : elle ne ferme pas. Confirmé
   par théorème (`singleBlock_bound_is_vacuous`).
4. **H13 sous la forme « rayon spectral » ne contraint RIEN** — jusqu'à `m = 4.0`. Cause :
   les transitions hors-diagonale sont nilpotentes. C'est une réfutation, pas une faiblesse.
5. Aucune hypothèse ne dépend de la phase : **la gate G2 est passée par H1–H13.** La
   fermeture visée élimine bien `d` et ne contraint pas `γ`.

---

## E3 — H4 : la forme hermitienne positive

### Forme naïve `T* H T = H`, `H` définie positive

Recherche : 20 000 formes positives aléatoires (graine `20260815`) × 4 transitions ×
3 modules `{0.5, 1.0, 2.0}`.

```text
naive_TsHT_eq_H_has_solution_for_any_z = false
naive_form_is_VACUOUS_in_rank_one      = true
```

**Aucune solution, y compris pour `z = 1`.** Raison structurelle : `T* H T` est de rang ≤ 1
et ne peut égaler une forme définie positive de rang 2. L'hypothèse H4 telle qu'écrite dans
`docs/RH_Hypotheses.md` §7 est donc **insatisfiable**, pas « forte ».

### Forme restreinte (isométrie partielle, projecteurs source/cible)

Résolution exacte, `h(s) = ⟨H e_s, e_s⟩ > 0` :

| τ | source | cible | boucle | contrainte | force seule `‖z‖=1` ? |
|---|---|---|---|---|---|
| τ11 | 1 | 1 | **oui** | `‖z‖²·h₁ = h₁` | **oui** |
| τ15 | 1 | 5 | non | `‖z‖²·h₅ = h₁` | non |
| τ51 | 5 | 1 | non | `‖z‖²·h₁ = h₅` | non |
| τ55 | 5 | 5 | **oui** | `‖z‖²·h₅ = h₅` | **oui** |

**Verdict : `‖z‖` est un cobord de la fonction d'état. H4 ≡ H5 ≡ H13.** Sur les transitions
hors-diagonale la forme positive n'impose rien ; sur une boucle elle impose tout.

---

## E4 — Les boucles existent-elles dans le chemin canonique ? (gate G1)

Vrais premiers `> 3`, de `5` à `4409` (598 premiers), état `= p mod 6 ∈ {1,5}`,
blocs `[M,N)` avec `N − M < 40`.

```text
n_loop_blocks_found        = 11 109
distinct_ratios_in_state_1 = 5 400
premières boucles : (5,11) (5,17) (5,23) (5,29) (5,41) …   état 5
```

**La boucle n'est pas inventée.** Elle est massivement présente, avec des milliers de
rapports `p_N/p_M` distincts par classe — donc une seule boucle suffit à fermer, et il y en
a une infinité. C'est ce qui rend H4/H5/H13 exactement aussi fortes que H2.

---

## E5 — d-fidélité du transport de tour

Rapport `r = p₂₀/p₃ = 6.384615`, balayage `d ∈ [−0.45, 0.45]`, 91 points.

```text
map_d_to_radius_is_injective = true
radius_eq_1_iff_d_eq_0       = true
```

Le rayon détermine `d` et réciproquement. **Toute propriété écrite sur la famille des
rayons a donc une valeur de vérité calculable depuis `d` seul.** C'est la version numérique
du théorème compilé `towerRadialObservable_eq_at_re`.

---

## E6 — Le transport de tour sur 300 VRAIS zéros de ζ

`mpmath.zetazero(1..300)`, 30 décimales, base `p₁₀ = 31`.

```text
max |d| sur les 300 zéros      = 0.0
rayon de tour : min = max      = 1.0
constant à 1e-20               = true
```

**Le rayon est identiquement `1` sur tous les vrais zéros calculés.** Il ne distingue aucun
zéro d'un autre : l'objet ne transporte, littéralement, aucune information sur ζ. C'est la
mesure directe du collapse, sur données réelles.

---

## E7 — Le lift entier d'argument : un objet ζ-PORTEUR

Points de Gram `θ(g_n) = nπ` (Riemann–Siegel, Newton), `n = 1…200`, `g ∈ [23.17, 399.03]`.
`S_n = N(g_n) − n − 1`.

```text
valeurs observées de S_n        = {−1, 0, +1}
échecs de la loi de Gram        = 3
positions                       = n = 126, 134, 195
S_n constant ?                  = false
```

Le premier échec à `n = 126` est **la valeur classique connue** : la mesure est correcte.

**Verdict : `S_n` prend plusieurs valeurs alors que `d = 0` pour tous les zéros concernés.
`S_n` n'est donc pas une fonction de `d`.** Séparation de type établie avec E6.

---

## E8 — Contrôle de non-circularité

Même mesure, mais sur une suite de hauteurs synthétique tirée de la moyenne de
Riemann–von Mangoldt `N(t) ≈ θ(t)/π + 1`, sans aucun appel à ζ.

```text
S_synth valeurs = {−1}
S_synth constant = true
```

La fluctuation observée en E7 est donc bien **portée par ζ**, et non produite par la
définition des points de Gram. Le contrôle passe.

---

## Ce que ces expériences NE prouvent pas

* E2/E3/E4 mesurent la **force logique** d'hypothèses, jamais leur vérité.
* E6 porte sur 300 zéros calculés, tous sur la ligne : il ne dit rien sur l'existence de
  zéros hors ligne. Il dit seulement que l'objet tour est constant là où on peut mesurer.
* E7/E8 établissent une **séparation de type**, pas une fermeture. La prémisse propre de H7
  (`A_m` borné) reste équivalente à RH.
* Aucune expérience finie ne promeut une hypothèse. Le seul contenu promu de ce tour est
  ce qui a été **compilé** dans `Round26DTRankOneScalarCollapse.lean`.
