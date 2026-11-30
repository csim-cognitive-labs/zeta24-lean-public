# Tour 10DA — Candidats de théorèmes

Trois candidats maximum, comme exigé. Aucun n'est promu ; chacun est audité selon les
10 rubriques de la section X-C de la mission.

Rappel de la contrainte méthodologique : **ne pas demander de compiler un théorème terminal
dont la prémisse n'est pas justifiée.** Les candidats C1 et C2 ci-dessous sont
non-terminaux ; C3 est terminal et n'est PAS proposé à la formalisation.

---

# CANDIDAT 1 — `zeroCountingTransport` : une réalisation NON SCALAIRE, ζ-portée

**Verdict : `FORMALIZE_NEXT` (le premier lemme seulement, pas la clôture).**

## 1. Énoncé mathématique exact

Construire, pour un vrai zéro `ρ` et un bloc `M < N`, une réalisation à valeurs
opérateur qui n'est **pas** de la forme `z · τ` :

```text
T_MN(ρ) : ℂ² → ℂ²,     T_MN(ρ) = a_MN(ρ) τ_MN + b_MN(ρ) τ'_MN
```

où `(a, b)` sont deux coordonnées réelles **indépendantes** lues sur la suite des zéros —
concrètement `a` = transport de tour, `b` = incrément du lift entier d'argument
`S_{n+1} − S_n = c_n − 1` sur la fenêtre `[g_M, g_N]`.

Premier lemme, non terminal :

```text
LEMME 1 (séparation de rang).
  La famille (a_MN, b_MN) n'est pas proportionnelle : il existe deux blocs M<N et M'<N'
  tels que  a_MN / a_M'N'  ≠  b_MN / b_M'N'.
```

## 2. Hypothèses exactes

`ρ` vrai zéro non trivial ; `g_n` points de Gram ; `N(t)` fonction de comptage. Aucune
hypothèse de bornitude, aucune borne d'énergie, aucun `‖q‖ = 1`.

## 3. Objets déjà compilés consommés

```text
twistedTowerCharacter, norm_twistedTowerCharacter          Round26DN
S_{n+1} − S_n = c_n − 1,  W = (N − N₀)/2,  A_m = 2 Σ W_n   corpus lift entier
IntrinsicZeroTransport, RealizesTowerTransport             Round26DS
towerRadialObservable_eq_at_re  (raison d'être du candidat) Round26DT
```

## 4. Premier lemme réellement manquant

Le LEMME 1 ci-dessus. Il est **calculatoire et non terminal** : il affirme seulement que
deux suites ne sont pas proportionnelles.

## 5. Pourquoi ce n'est PAS target-strength

Le LEMME 1 ne mentionne ni `Re ρ`, ni `d`, ni la ligne critique. Il est **faux ou vrai
indépendamment de RH** : sous RH, `a ≡ 1` et `b` fluctue (mesuré, E6/E7), donc le lemme
est vrai sous RH ; il n'est pas équivalent à RH puisqu'il ne contraint rien sur `d`. C'est
exactement le type d'énoncé qui manque au dépôt : **une observation de structure, pas un
détecteur.**

## 6. Chaîne complète jusqu'à RH

```text
LEMME 1 (rang ≥ 2)
  → la réalisation échappe au collapse scalaire (Round26DT)
  → une forme hermitienne positive H peut alors être NON triviale sur la fibre
  → H préservée le long de la tour  ⇒  TowerTransportBounded
  → boundedTransport_forces_critical_line  (Round26DS, COMPILÉ)
  → d = 0.
```

Les maillons 2–4 sont **ouverts**. Le candidat ne prétend fermer que le maillon 1.

## 7. Contre-modèles auxquels il survit

```text
collapse rang-1 (Round26DT)          survit : la réalisation n'est pas scalaire
congrArg / M^Z=M                     survit : indexé par le membre ρ, pas par ZeroSource
cécité radiale (Round26DN)           survit : b lit la suite des zéros, pas le rayon
compensation REST                    non applicable (pas de décomposition linéaire)
déformation radiale                  non applicable (contrôle retiré en 10CY-R)
```

## 8. Expérience qui le soutient ou le réfute

E6 + E7 le **soutiennent** : `a` est constant (=1) sur 300 zéros, `b` fluctue
(`S_n ∈ {−1,0,1}`, échecs à n = 126, 134, 195). Deux suites dont l'une est constante et
l'autre non ne sont pas proportionnelles. L'expérience directe à faire est l'extension à
`10⁴` zéros pour exclure un accident de petite hauteur.

## 9. Difficulté estimée

```text
LEMME 1 seul                      : LOW    (calculatoire)
maillon « H non triviale »        : HIGH
maillon « H préservée »           : POSSIBLY_RH_EQUIVALENT   ← le vrai verrou
```

**Honnêteté requise** : le verrou n'est pas déplacé, il est *retypé*. La préservation de
`H` reste probablement RH-équivalente. Ce que le candidat achète est de sortir de la classe
où l'on sait, par théorème, que rien ne peut arriver.

## 10. Verdict

```text
FORMALIZE_NEXT — LEMME 1 uniquement.
NE PAS formaliser les maillons 2-4 : leur prémisse n'est pas justifiée.
```

---

# CANDIDAT 2 — Extension du collapse à toute réalisation de rang 1

**Verdict : `FORMALIZE_NEXT`.**

## 1. Énoncé mathématique exact

```text
Soit τ de RANG 1 et T un opérateur quelconque de même image et même noyau que τ.
Alors T = z τ pour un scalaire z, et par scalar_partialIsometry_iff toutes les
hypothèses opératorielles H2, H4, H8, H10, H13 se réduisent à ‖z‖ = 1.
```

Autrement dit : le collapse ne dépend pas de l'hypothèse « réalisation scalaire » — il
suffit que la réalisation **respecte la géométrie source/cible** de la transition.

## 2. Hypothèses exactes

`rank τ = 1`, `range T ⊆ range τ`, `ker τ ⊆ ker T`. Rien d'autre.

## 3. Objets compilés consommés

`scalar_partialIsometry_iff`, `stateCoboundary_loop_forces_unit` (Round26DT).

## 4. Premier lemme manquant

`Matrix.rank_eq_one_iff` + factorisation d'un opérateur de rang ≤ 1 par un scalaire, sur
une image commune. Mathlib fournit l'essentiel (`Module.End`, `LinearMap.rank_le_one_iff`).

## 5. Pourquoi ce n'est pas target-strength

L'énoncé ne mentionne ni `ρ`, ni `ζ`, ni la ligne critique. C'est un **no-go de classe
pure**, du même type que `radiallyBlindObservable_cannot_separate_radial`.

## 6. Chaîne jusqu'à RH

Aucune — et c'est le but. Ce candidat **ferme définitivement** une famille de tentatives,
il n'ouvre rien.

## 7. Contre-modèles

Aucun connu : l'énoncé est une conséquence d'algèbre linéaire élémentaire.

## 8. Expérience

E1–E3 le soutiennent numériquement.

## 9. Difficulté

`LOW`.

## 10. Verdict

```text
FORMALIZE_NEXT — utile pour éviter que la route opératorielle soit rouverte
sous une variante superficiellement différente.
```

---

# CANDIDAT 3 — `PrimeChannelEnergyBounded` depuis la formule explicite

**Verdict : `DECLASSIFY` — TARGET_STRENGTH.**

## 1. Énoncé

```text
∀ ρ vrai zéro, ∃ C, ∀ S fini,  Σ_{n ∈ S} (‖Q_n(ρ)‖ + ‖Q_n(ρ⋆)‖ − 2) ≤ C.
```

C'est H6, la route dont la chaîne aval est déjà entièrement compilée
(`primeChannelEnergyBounded_imp_critical`, Round26DR).

## 2–3. Hypothèses / objets

Formule explicite lissée inconditionnelle (`smoothed_riemann_explicit_formula`, 10CX),
produit eulérien, équation fonctionnelle.

## 4. Premier lemme manquant

Il n'y en a pas un : **l'énoncé lui-même est le lemme manquant.**

## 5. Pourquoi c'est target-strength — la raison exacte

`Σ_{n∈S} (p_n^{−d} + p_n^{d} − 2)` est une fonction de `d` **et de rien d'autre**. Compilé
ce tour :

```lean
primeChannelEnergyBounded_is_towerRadial : TowerRadialObservable PrimeChannelEnergyBounded
towerRadialObservable_eq_at_re           : F ρ ↔ F ↑(ρ.re)
```

La prémisse a la même valeur de vérité en `ρ` et au point réel `↑(Re ρ)`, qui n'est jamais
un zéro. **Aucune formule explicite ne peut donc la produire** : la formule explicite parle
de ζ, la prémisse n'en parle pas. La « fracture d'abscisse » de 10CX n'est pas l'obstacle
ici — l'obstacle est que la cible n'a pas de contenu ζ à recevoir.

Ce n'est pas un argument de doctrine (« c'est équivalent à RH donc mort »), interdit par
10CY-R. C'est un argument de **provenance**, exactement celui que la doctrine exige : la
prémisse ne peut pas être conclusion d'une preuve consommant `ζ(ρ) = 0`, puisqu'elle est
indifférente à cette hypothèse.

## 6. Chaîne jusqu'à RH

Complète et compilée — c'est précisément le problème : toute la difficulté est dans la
prémisse, et la prémisse est la conclusion.

## 7. Contre-modèles

Le collapse (Round26DT) s'applique intégralement.

## 8. Expérience

E6 : le rayon vaut `1` sur les 300 zéros calculés, donc l'énergie vaut `0` — la quantité
ne porte aucune information mesurable.

## 9. Difficulté

`POSSIBLY_RH_EQUIVALENT` → en réalité : **RH_EQUIVALENT, par théorème compilé.**

## 10. Verdict

```text
DECLASSIFY de PRIORITY_1 vers TARGET_STRENGTH.
Conserver primeChannelEnergyBounded_imp_critical comme clôture aval.
Cesser de chercher « la source première » de cette borne : il n'y a pas de cible ζ.
```

---

# Synthèse

```text
C1  zeroCountingTransport (rang ≥ 2, ζ-porté)   FORMALIZE_NEXT   (LEMME 1 seul)   LOW
C2  collapse rang-1 étendu                      FORMALIZE_NEXT                    LOW
C3  H6 depuis la formule explicite               DECLASSIFY                        RH-équivalent
```

**Prompt Lean autorisé — un seul, non terminal :**

> Prouver `LEMME 1` (séparation de rang) : les deux suites `n ↦ ‖twistedTowerCharacter n ρ‖`
> et `n ↦ (incrément du lift entier)` ne sont pas proportionnelles. Énoncé purement
> calculatoire, sans mention de `Re ρ`, sans borne, sans hypothèse de ligne critique.

**Prompts Lean interdits pour ce tour :** toute clôture dont la prémisse appartient à
`TowerRadialObservable` — c'est-à-dire H1–H6 et H8–H13.
