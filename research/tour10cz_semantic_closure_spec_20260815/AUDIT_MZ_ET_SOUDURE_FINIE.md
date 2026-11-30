# Audit de `M^Z = M` et localisation de la soudure à intervalle fini

Tour 10CZ — 2026-08-15. **Aucune implémentation.** Audit par lecture du dépôt.
Conditions imposées : A (même intervalle `M,N`), B (interdiction de la combinaison
réfléchie qui donne `r^d r^{−d} = 1`), C (provenance déjà compilée).

---

## §1 — Verdict de l'audit `M^Z = M` : **CAS 2**, pour une raison plus forte qu'attendu

### Ce que `M^Z = M` transporte réellement

Le mécanisme unique est :

```lean
theorem prime_determined_any_zero_source_object_eq
    (F : ℂ → ℂ) (hF : IsPrimeDeterminedZetaContinuation F)
    {α : Sort*} (G : ZeroSource → α) :
    G (primeDeterminedZeroSource F) = G canonicalZetaZeroSource :=
  congrArg G (primeDeterminedZeroSource_eq_canonical F hF)
```

Deux constats, tous deux vérifiés par lecture.

**Constat 1 — les objets terminaux sont à valeurs entières.**

```lean
def sourcePrimeCount    (S : ZeroSource) (n : ℕ) : ℕ
def sourcePrimePosition (S : ZeroSource) (n : ℕ) : ℕ
def sourcePrimeGap      (S : ZeroSource) (n : ℕ) : ℕ
```

La grammaire `M^Z` est construite au-dessus de `p_n mod 6`, donc de `sourcePrimePosition`.
Toute la chaîne est à valeurs dans `ℕ` puis dans `{±1}`. **Aucun module, aucun `p^{−d}`,
n'y transite.** Le mot combinatoire est conservé ; la pondération ne l'est pas.

**Constat 2 — et c'est le plus important — les DEUX membres de l'égalité sont du même côté.**

`congrArg` compare `G(primeDeterminedZeroSource F)` à `G(canonicalZetaZeroSource)`. Ce sont
deux évaluations du **même constructeur** sur deux sources qui se trouvent être égales. La
comparaison est donc :

```text
grammaire reconstruite   =   grammaire reconstruite
        (source A)                  (source B)
```

et jamais :

```text
objet grammatical premier   =   transport de tour d'un zéro.
```

`M^Z = M` **ne met en relation aucun objet premier avec aucun objet de tour.** Elle ne peut
donc, structurellement, produire aucune équation de la forme `A_{M,N} = B_{M,N}(ρ)`, quel
que soit le raffinement de `G`.

### Conclusion de l'audit

```text
CAS 1 (M^Z transporte la transition pondérée)   RÉFUTÉ
CAS 2 (M^Z ne conserve que la structure)        CONFIRMÉ, et pour une raison plus forte :
                                                 ses deux membres sont du même côté.
```

Le verrou est donc exactement celui que vous aviez anticipé, et il est maintenant nommé
sans flou :

```text
VERROU = le passage  « égalité grammaticale »  →  « égalité du transport associé ».
```

Ce n'est plus « il manque une rigidité ». C'est une flèche unique, entre deux objets
compilés.

---

## §2 — Résultat inattendu : la soudure naïve `A = B` est FAUSSE, même sur la ligne

Il faut le dire avant tout le reste, car cela invalide la formulation la plus naturelle.

```text
A_{M,N}      = ∏_{M ≤ n < N} (1 − 2·cross n) = σ_M σ_N          COMPILÉ  DF:165
B_{M,N}(ρ)   = Q_N(ρ) / Q_M(ρ) = σ_M σ_N · q(p_N/p_M, ρ)         COMPILÉ  DN:157
```

Donc, **déjà compilé**, sans rien ajouter :

```text
B_{M,N}(ρ) = A_{M,N} · q(p_N/p_M, ρ)
```

Poser `A = B` revient donc à poser `q(p_N/p_M, ρ) = 1`, c'est-à-dire simultanément

```text
d = 0        ET        γ · log(p_N/p_M) ∈ 2πℤ.
```

La seconde condition est fausse pour presque tout `γ`. **La soudure ne peut donc pas être
une égalité de nombres complexes** : elle serait fausse sur la ligne critique elle-même.

La soudure admissible est nécessairement au niveau du **module**, la phase étant portée par
la hauteur `γ` et devant rester libre. C'est aussi ce qu'impose votre Condition B : la
phase ne doit pas être supprimée par une symétrie, elle doit simplement ne pas être
comparée.

---

## §3 — La soudure à intervalle fini, entièrement en coordonnées de grammaire

C'est le résultat positif de l'audit, et il satisfait A, B et C.

### Le module du transport de tour s'écrit en grammaire pure

```text
log ‖B_{M,N}(ρ)‖ = −d · (log p_N − log p_M)
                 = −d · Σ_{n=M}^{N−1} log(p_{n+1}/p_n)
                 = −d · Σ_{n=M}^{N−1} log(1 + g_n / p_n)
```

et le gap est **exactement** une expression grammaticale :

```text
g_n = 6·k_n + 3·cross_n + (φ_{n+1} − φ_n)                        COMPILÉ  DF:108
```

Donc :

```text
‖B_{M,N}(ρ)‖ = ∏_{n=M}^{N−1} ( 1 + (6k_n + 3·cross_n + φ_{n+1} − φ_n) / p_n )^{−d}
```

**Le module du transport de tour est une fonction des seules transitions grammaticales de
l'intervalle `[M,N)`, et `d` en est l'exposant global.** Aucune réflexion n'intervient
(Condition B respectée) ; tout est compilé (Condition C) ; l'intervalle est le même
(Condition A).

### En face, sur le MÊME intervalle

```text
|A_{M,N}| = 1        exactement, pour tous M ≤ N                 COMPILÉ  DF:180
```

### La tension, désormais explicite

```text
même intervalle [M,N)          même transitions cross_n, φ_n          même produit

|A_{M,N}|      = 1                                    borné, pour tout N
‖B_{M,N}(ρ)‖   = (p_N/p_M)^{−d}                       non borné en N si d ≠ 0
                                                       (p_N → ∞, DN:200 + croissance)
```

C'est la première fois dans le corpus que les deux lois portent sur **le même objet, le
même intervalle et la même famille de transitions**, sans réflexion et sans hypothèse
neuve. C'est exactement la réponse à Q14 : **les deux lois indépendantes existent et sont
compilées.** Ce qui manque n'est plus leur existence, mais l'énoncé qui les identifie.

---

## §4 — La flèche unique, énoncée précisément

```text
FLÈCHE MANQUANTE (F) :
    le transport de tour d'un vrai zéro réalise l'holonomie grammaticale EN MODULE
    sur le même intervalle :        ‖B_{M,N}(ρ)‖ = |A_{M,N}| = 1
    — ou, forme faible suffisante : ‖B_{M,N}(ρ)‖ borné uniformément en N.
```

La forme faible suffit, et c'est important : elle ne fixe aucune valeur, elle interdit
seulement la divergence. Elle donne `d = 0` par `p_N → ∞`, sans autre ingrédient.

### Ce que l'audit dit sur la provenance de (F)

```text
M^Z = M                     NE PEUT PAS la fournir     (§1, deux membres du même côté)
équation fonctionnelle seule NE PEUT PAS               (Round26DQ)
produit eulérien seul        NE PEUT PAS               (Beurling/DMV)
```

Reste un seul candidat dans le corpus, et c'est celui que vous désignez : **Chebyshev**.
La raison est structurelle et non rhétorique — c'est le seul objet du dépôt où la MÊME
somme `Σ log p_n` apparaît des deux côtés :

```text
côté tour        log‖B_{M,N}(ρ)‖ = −d · Σ_{n=M}^{N−1} log(p_{n+1}/p_n)
côté Chebyshev   l'incrément d'erreur au point milieu télescope exactement sur log p_{n+1}
                                                                  COMPILÉ  DF:89, DF:131
```

C'est le seul point de rencontre à intervalle fini entre `d` et une quantité première
bornée par construction.

---

## §5 — Triage de Q6 / Q14 / Q15 / Q16 / Q18 contre la fonction unique

Critère appliqué : *contribue-t-elle directement à la chaîne
`objet compilé ⇒ A_{M,N} ↔ B_{M,N}(ρ)` ?*

| Q | Sort | Motif |
|---|------|-------|
| Q14 | **RÉSOLUE, positivement** | les deux lois indépendantes sur le même objet EXISTENT et sont compilées : `\|A\|=1` (DF:180) et `‖B‖=(p_N/p_M)^{−d}` (DN:193), même intervalle. Ce qui manque est leur identification, pas leur existence. |
| Q6 | **CONSERVÉE** | un objet grammatical à l'intérieur de la bande est exactement ce qui donnerait à `\|A\|=1` une origine côté zéros. Contribue directement. |
| Q18 | **CONSERVÉE, reformulée** | devient : « Chebyshev fournit-il (F) ? ». Seule provenance restante. |
| Q15 | **ÉCARTÉE** | absorbée par Q14, ne contribue pas séparément. |
| Q16 | **ÉCARTÉE** | idem. |

Trois items au lieu de cinq, et aucun n'ouvre une génération de théorèmes nouveaux : Q14
est close, Q6 et Q18 pointent vers la même flèche (F).

---

## §6 — Ce qui est écarté de mes propositions précédentes

Pour que la spécification reste dirigée :

```text
ÉCARTÉ  transport intrinsèque abstrait / suite des signes de Hardy-Z
        motif : construit un objet NEUF au lieu d'épuiser Chebyshev. Viole l'esprit de C.

CONSERVÉ MAIS DÉCLASSÉ  Round26DR (énergie de paire réfléchie)
        motif : utilise la paire réfléchie. Elle ne détruit pas d (la SOMME x + x⁻¹ garde d,
        seul le PRODUIT vaudrait 1), donc elle ne viole pas B au sens strict — mais elle
        n'est pas sur le chemin de (F) et ne doit pas mobiliser d'effort.
        Le seul théorème à retenir est la non-compensation.

CONSERVÉ  Round26DS, uniquement pour son dernier pas :
        « module borné uniformément le long de la tour ⇒ d = 0 » est exactement
        la forme faible de (F), et il est déjà compilé.
```

---

## §7 — Statut

```text
AUDIT_MZ_VERDICT                       = CAS_2 (confirmé, raison renforcée)
MZ_CAN_SUPPLY_TRANSPORT_EQUALITY       = false
NAIVE_WELD_A_EQ_B                      = FAUX même sur la ligne (phase γ)
WELD_MUST_BE_MODULUS_ONLY              = true
TOWER_MODULUS_IN_PURE_GRAMMAR_COORDS   = true   (§3, tout compilé)
TWO_INDEPENDENT_LAWS_SAME_INTERVAL     = true   ← Q14 résolue positivement
ARROW_F_PROVED                         = false ← unique étape restante
ONLY_REMAINING_PROVENANCE              = Chebyshev (DF:89, DF:131)
RIEMANN_HYPOTHESIS_PROVED              = false
```

Prochain travail, et rien d'autre : décider si l'incrément de Chebyshev, déjà écrit en
coordonnées de grammaire (DF:131), borne `Σ log(p_{n+1}/p_n)` contre une quantité de module
`1`. C'est une question fermée, à intervalle fini, entre deux théorèmes existants.
