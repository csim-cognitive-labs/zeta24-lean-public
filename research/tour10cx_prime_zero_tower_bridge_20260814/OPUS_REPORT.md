# Tour 10CX — Rapport Opus : pont grammaire premiers ↔ grammaire zéros par la tour harmonique

Date : 2026-08-14. Branche unique : `main`.

---

## 0. Résumé exécutif

Le tour a trouvé **des objets communs exacts, compilés et inconditionnels** entre les
premiers et les zéros — c'est le critère de succès A/B/C du prompt. Il a aussi établi
**pourquoi ces objets ne peuvent pas contraindre `d = Re ρ - 1/2`**, et il a compilé un
NO-GO de classe nouveau (critère H).

Le résultat structurel central est nouveau et il explique rétrospectivement l'échec
de toutes les routes identitaires depuis le tour 10T :

```text
FRACTURE D'ABSCISSE.
Toute la structure grammaticale première compilée vit sur Re s > 1 (convergence absolue).
Toute la structure des zéros vit sur 0 < Re s < 1.
La seule flèche qui traverse est le prolongement analytique — un fait d'UNICITÉ.
Un fait d'unicité transporte l'information, il n'ajoute pas d'équation.
```

Corollaire méthodologique, à valeur stratégique : **la flèche manquante n'est pas une
identité de plus, c'est une INÉGALITÉ.** La formule explicite prouve déjà que les premiers
DÉTERMINENT les zéros ; conformément au principe déjà enregistré au tour 10AA-R,
« déterminer n'est pas contraindre ». Ce qui manque est un contrôle de TAILLE ou de
POSITIVITÉ, pas un pont supplémentaire.

---

## 1. Le meilleur diagramme premiers ↔ tour ↔ zéros obtenu

```text
             Λ(n), n < x                          multiset {ρ}, multiplicités
                  |                                        |
                  | somme finie (aucun zéro)               | ∑' -m_ρ·x^ρ/(ρ(ρ+1))
                  v                                        v
        smoothedVonMangoldtSum x  ==============  x/2 + c₀ + c₁x⁻¹ + T_triv + T_ρ

        smoothed_riemann_explicit_formula   —   INCONDITIONNEL, hypothèse unique 1 < x
        ZetaSmoothedExplicitFormulaP4_6.lean:217
```

et, sur l'autre demi-plan :

```text
   4 secteurs grammaticaux --(Re s>1)--> -ζ'/ζ - s·correction --(prolongement)--> pôles en ρ
   Round26CU:43                                                        Round26CP:66
```

## 2. L'objet commun le plus fort

`smoothedVonMangoldtSum x`. Un seul objet Lean, deux dérivations indépendantes, égalité
compilée sans aucune hypothèse arithmétique. `USES_MZ_TRANSPORT = false` : ce n'est pas
`M^Z = M`, ce sont des résidus de Perron.

## 3. Les deux transformations

```text
T_prime : (Λ, sigma, cross, cobord, indicateurs, f, N(p)) --sommation finie--> X
T_zero  : ({ρ}, multiplicités) --Perron + résidus + Hadamard--> X
```

## 4. L'information réellement indépendante de chaque côté

```text
CÔTÉ PREMIER : une suite FIXE, totalement indépendante de ρ.
CÔTÉ ZÉRO    : le multiset complet avec multiplicités.
INFORMATION INDÉPENDANTE APPORTÉE PAR LE CÔTÉ PREMIER SUR d : ZÉRO.
```

Raison exacte : `T_prime` est une fonction de `s` appliquée à une suite qui ne dépend pas
de `ρ`. Elle ne peut donc distinguer deux membres de la fibre radiale `{1/2 + d + iγ}`
qu'en évaluant le prolongement analytique de `ζ`. Dans la formule explicite, `d` n'apparaît
que par `|x^ρ| = x^(1/2+d)` : **`d` est l'exposant de croissance de l'erreur première**,
et rien d'autre.

## 5. Résultat compilé neuf — `Round26DQSymmetricRadialWitness`

E4a (Round26DP) avait réfuté « localisation du pôle ⇒ ligne critique » avec un témoin
`s ↦ s - ρ₀`, sans équation fonctionnelle. Le paquet de symétrie complet de `ζ` n'avait
jamais été testé. Il l'est maintenant.

```lean
symmetricRadialWitness γ d s =
  ((s - 1/2)² - (d + iγ)²) · ((s - 1/2)² - (d - iγ)²)
```

Compilé, inconditionnel, pour tout `γ ≠ 0` et **tout `d` réel** :

```text
_differentiable            entière
_functional_equation       F(1-s) = F(s)                       (même involution que ξ)
_conj                      F(conj s) = conj(F(s))              (réflexion conjuguée)
_apply_radialZero          F(1/2 + d + iγ) = 0
radialZero_re/_im          Re = 1/2 + d,  Im = γ
_pole_localization         meromorphicOrderAt (-logDeriv F) ρ = -1
norm_towerCharacter_radialZero   ‖q(P,ρ)‖ = P^(-d)
```

d'où le NO-GO de classe :

```lean
theorem no_symmetry_package_law_forces_critical_line
    (Law : (ℂ → ℂ) → ℂ → Prop)
    (hderive : ∀ F ρ, Differentiable ℂ F → (∀ s, F (1-s) = F s) →
        (∀ s, F (conj s) = conj (F s)) → F ρ = 0 → Law F ρ)
    (hforces : ∀ F ρ, Law F ρ → ρ.re = 1/2) : False
```

**Portée exacte, à ne pas élargir** : est réfutée la classe des lois dérivables de
{entièreté, équation fonctionnelle `s ↦ 1-s`, réflexion conjuguée, ordre fini, pôle simple
de `-logDeriv`, caractère de tour} SEULES. Le produit eulérien n'est PAS dans ce paquet.
Que l'équation fonctionnelle seule ne suffise pas est classiquement connu (Davenport–
Heilbronn) ; la nouveauté ici est que le fait est compilé dans le vocabulaire du corpus et
soudé à `towerCharacter`, et qu'il **corrige une lecture optimiste** du commentaire de
`Round26DO` selon laquelle une équation fonctionnelle partagée serait hors de portée d'un
contre-modèle.

Contrôle de fidélité documentaire mené en parallèle : `THETA_MELLIN_EQ_PRIME_DIRICHLET`
est bien `true` (`Round26CS:26` compile, sommabilité L1 en `Round26CR:191`) ; les
occurrences `false` restantes sont des instantanés datés, supersédés sur place. Aucune
contradiction vivante entre les documents maîtres.

Symétrie des deux contrôles, désormais complète :

```text
DMV / Beurling (prose, externe)      : produit eulérien SANS équation fonctionnelle  -> zéros hors ligne
Round26DQ (compilé) + Davenport–Heilbronn (prose, externe)
                                     : équation fonctionnelle SANS produit eulérien  -> zéros hors ligne
```

Aucun contre-modèle connu ne possède les DEUX. **LOCK-H est donc exactement la conjonction
irréductible : produit eulérien ET équation fonctionnelle, consommés ensemble.**

## 6. La première flèche actuellement manquante

Aucune flèche compilée ne place un objet **grammatical** à l'intérieur de la bande
critique. L'unique candidat existant est le vecteur des résidus sectoriels :

```text
sector_residue_pinned / _one_parameter / _cross_eq_two_mul_free    Round26DI:205/229/253
```

Il dit exactement : si `cobord` et `χ₃` sont réguliers en `ρ` et si la coordonnée globale
vaut `-1`, alors les quatre résidus sectoriels sont déterminés par **un seul paramètre
libre**, porté par la coordonnée `cross`.

La flèche manquante est donc nommable précisément :

```text
FLÈCHE MANQUANTE = régularité (ou pôle) de la coordonnée `cross` en un zéro ρ,
                   c'est-à-dire le prolongement analytique de la coordonnée `cross`
                   à l'intérieur de la bande.
```

`cobord` est déjà prolongé sur `Re s > 0` (Round26DE) ; `χ₃` est entier (Round26DO:92) ;
`global` porte le pôle. `cross` est la seule des quatre coordonnées dont le comportement
dans la bande n'est ni compilé ni mesuré.

## 7. Le prochain théorème exact à attaquer

```text
T-10CY :
  prolonger la coordonnée `cross` de la décomposition sectorielle à Re s > 1/2,
  et décider si elle est régulière en un zéro ρ de ζ.

  Si régulière      -> avec DE et DO, les quatre résidus sectoriels sont ENTIÈREMENT
                       pinnés en un zéro, donc la multiplicité se répartit en quarts égaux
                       sur les quatre familles de transition mod 6. Premier énoncé
                       grammatical VRAI DANS LA BANDE du corpus.
  Si singulière     -> `cross` porte une part du pôle, et son résidu devient un observable
                       grammatical non radialement aveugle candidat.
```

Contrôle anti-circularité obligatoire avant toute promotion : appliquer le test §14
(déformation radiale à `γ` fixé) et le no-go DN `radiallyBlindObservable_cannot_separate_radial`.

Priorité stratégique révisée par ce tour : les routes **C (énergie/Mellin/B4)** et
**D (positivité/PSD)** remontent au-dessus des routes identitaires, parce que ce sont les
seules qui produisent une **inégalité**. La chasse aux ponts identitaires est, elle,
saturée : le pont maximal existe déjà et il est inconditionnel.

---

## 8. Réponses explicites aux 20 questions

```text
Q1  psi/theta lissés (smoothedVonMangoldtSum), -ζ'/ζ et primeGrammarChannelContinuation.
Q2  X1 et X2 sont exactement les mêmes objets Lean, pas des analogues.
Q3  T_prime : grammaire mod 6 -> sigma -> chi_3 -> secteurs -> Dirichlet premier -> tour.
Q4  T_zero  : zeta -> xi/Hadamard -> multiset -> -ζ'/ζ -> Perron/résidus -> même objet.
Q5  D1 (formule explicite), D2 (canal premier), D3 (étages/idealNorm) commutent exactement.
Q6  Manque toute flèche plaçant un objet grammatical DANS 0 < Re s < 1.
Q7  OUI, Chebyshev est un point de rencontre exploitable — et il est déjà exploité au
    maximum : la soudure est inconditionnelle. Ce qu'il livre est un exposant, pas une loi.
Q8  OUI, la formule explicite est l'autre représentation du même objet. C'est LA soudure.
Q9  OUI, q^m transporte les deux structures de façon compatible à tout étage.
Q10 TAUTOLOGIQUE : q^m = q(P^m), et le module ne dépend que du produit m·log P.
Q11 NON. Le système des étages a rang exactement 1 en l'inconnue d.
Q12 NON compilé : aucun théorème ne relie un zéro de ζ à une valeur forcée de L(·,χ₃).
Q13 idealNorm normalise le SUPPORT ; il ne détruit aucune indépendance, il n'y en avait pas.
Q14 NON. Aucun X de la matrice ne porte deux lois différentes.
Q15 Sans objet (Q14 négatif).
Q16 Sans objet.
Q17 AUCUNE loi en amont ne casse. R1–R6 tiennent pour tout δ ; seuls ‖q‖=1 (détecteur) et
    ζ(ρ)=0 (l'hypothèse elle-même) cassent.
Q18 NON : la seule compatibilité cassée est construite à partir de d.
Q19 NON. Classification imposée : DETECTOR_ONLY.
Q20 La régularité/prolongement de la coordonnée `cross` dans la bande critique (§6).
```

---

## 9. Verdict final

```text
STARTING_MAIN_SHA   = 6d81f2bc1485a82976e1d36f2505ebc26b67e9aa
TOUR_COMMIT_SHA     = aab754d10e4d00e32c1b66a989168bd0ac148c54
FINAL_MAIN_SHA      = ce commit-ci (enregistrement du SHA du tour)
REMOTE_MAIN_SHA     = identique après push
LOCAL_REMOTE_MATCH  = true
GIT_STATUS_SHORT    = clean

SONNET_USED_AS_EXECUTOR   = true
SONNET_EXECUTION_ROUNDS   = 5

COMMON_OBJECTS_FOUND                  = 10 audités
EXACT_PRIME_ZERO_COMMON_OBJECT_FOUND  = true

PRIME_TO_TOWER_MAP_COMPLETE           = true
ZERO_TO_TOWER_MAP_COMPLETE            = true

EXACT_COMMUTATIVE_DIAGRAM_FOUND       = true
MULTI_LEVEL_TOWER_COMPATIBILITY_FOUND = true   (mais de rang 1)

CHEBYSHEV_IS_PRIME_ZERO_WELD          = true
EXPLICIT_FORMULA_IS_PRIME_ZERO_WELD   = true

CHI3_AND_ZETA_INDEPENDENT_CONSTRAINTS_FOUND = false

TWO_INDEPENDENT_LAWS_ON_SAME_Q_FOUND  = false

RADIAL_DEFORMATION_BREAKS_UPSTREAM_COMPATIBILITY = false
BROKEN_COMPATIBILITY_INDEPENDENT_OF_D = false
BROKEN_COMPATIBILITY_TARGET_STRENGTH  = true    (‖q‖=1 uniquement)

THEOREM_CONSTRAINT_FOUND    = false
THEOREM_CONSTRAINT_COMPILED = false
NEW_EXACT_NO_GO_COMPILED    = true   (Round26DQ, paquet de symétrie)

NO_NONTRIVIAL_PRIME_ZERO_TOWER_BRIDGE_FOUND = false
BRIDGE_FOUND_BUT_RADIAL_D_REMAINS_FREE      = true
ONLY_TARGET_STRENGTH_COMPATIBILITY_FOUND    = true

LOCK_H_REDUCED = true    (réduit à une conjonction nommée : produit eulérien ET
                          équation fonctionnelle, consommés ensemble ; et à une flèche
                          nommée : la coordonnée `cross` dans la bande)
LOCK_H_CLOSED  = false
RIEMANN_HYPOTHESIS_PROVED = false
```

Critères de succès du prompt atteints : **A** (objet commun exact non encore identifié comme
tel : la formule explicite lissée inconditionnelle comme soudure prime↔zéro), **B**
(diagramme commutatif exact), **C** (deux transformations indépendantes arrivant au même
objet), **D** (compatibilité multi-étage, exacte mais de rang 1), **H** (NO-GO exact
compilé sur la classe du paquet de symétrie).
Non atteints : **E** (deux lois indépendantes sur le même q), **F** (incompatibilité sous
déformation qui ne soit pas un détecteur), **G** (THEOREM_CONSTRAINT réduisant d).
