# TOUR 10AJ — PRÉENREGISTREMENT DES EXPÉRIENCES

Rédigé AVANT tout calcul. Aucun seuil n'est ajouté après observation.

```text
DATE                = 2026-08-09
STARTING_MAIN_SHA   = 160d1d351b4493c0b0307c2bf16a2264a40a5252
PROOF_PREMISE       = false   (pour TOUTES les expériences ci-dessous)
```

Les expériences **exercent** les rigidités déjà compilées. Aucune n'est une prémisse de
preuve. Aucune ne peut infirmer un théorème compilé. Une collision finie serait une
faiblesse sur le domaine testé, jamais une non-injectivité globale.

## Objets exacts testés (formules identiques aux définitions Lean)

```text
term(x, ρ)      = - m(ρ) · x^ρ / (ρ·(ρ+1))          [nontrivialZeroResidueTerm]
step(ρ, n, k)   = term(p(n+k+1), ρ) - term(p(n+k), ρ) [zeroPrimeStepContribution]
reflect(ρ)      = 1 - conj(ρ)                        [reflectConjZero]
vSC(ρ, a)       = exp((ρ - 1/2)·a)                   [voiceScaleCharacter]
ratio(ρ, x)     = term(x, reflect ρ) / term(x, ρ)    [reflectedPairRatio]
```

Multiplicité `m(ρ) = 1` pour tous les zéros utilisés (tous les zéros connus de ζ sont
simples ; la multiplicité est un facteur scalaire commun qui ne change aucune conclusion
relative ci-dessous).

Colonnes = vraies transitions premières consécutives `p(n+k) → p(n+k+1)`.

## E-A — empreinte de ligne individuelle

```text
HYPOTHESIS      = des zéros distincts gardent des lignes de contributions distinctes
WHY_SELECTED    = exerce RIG-6/RIG-7 (table étiquetée) et la prédiction de RIG-5
DATA            = 5 puis 100 vrais zéros de ζ (parties imaginaires connues), Re = 1/2
FORMULA         = step(ρ, 0, k), k = 0..K-1, sans 2·Re, sans norme dans la définition
PRECISION       = mpmath, 50 chiffres décimaux
PASS            = toutes les paires de lignes distinctes restent distinctes pour tout K ≥ 1
FAIL            = au moins une collision de ligne exacte entre deux zéros distincts
PROOF_PREMISE   = false
```

## E-B — paire réfléchie OFF vs contrôles ON appariés

```text
HYPOTHESIS      = la séparation de la paire réfléchie est visible AU NIVEAU COMPLEXE
                  hors ligne, et exactement nulle sur la ligne
WHY_SELECTED    = exerce RIG-8/RIG-9 et teste la spécificité de ligne du porteur complet
OFF             = β ± iγ avec β ∈ {0.30,0.40,0.45,0.55,0.60,0.70}, γ = vraies hauteurs
ON              = β = 1/2, mêmes γ (contrôle apparié exact)
MEASURED        = ‖step(ρ,0,k) - step(reflect ρ,0,k)‖ et ‖ratio(ρ,x) - ratio(ρ,x')‖
PASS            = OFF strictement > 0 ; ON exactement 0 (à la précision de calcul)
FAIL            = ON non nul, ou OFF nul
PROOF_PREMISE   = false
```

## E-D — test de la relation terminale candidate `P`

`P = ReflectedPairRatioScaleInvariant`, DÉJÀ définie mathématiquement et compilée en Lean
AVANT ce test (aucun ajustement aux données) :

```text
P(ρ)  ⟺  ∀ λ,x > 0 : ratio(ρ, λx) = ratio(ρ, x)
```

```text
HYPOTHESIS      = les données canoniques satisfont P ; les perturbations OFF appariées la
                  violent ; les contrôles ON la préservent exactement
WHY_SELECTED    = P est l'arête terminale compilée §3.d ; le test vérifie qu'elle est
                  effectivement exerçable et discriminante, pas qu'elle est vraie
STATISTIC       = V(ρ) = max sur la grille λ de ‖ratio(ρ,λ·x₀) - ratio(ρ,x₀)‖
GRID            = λ ∈ {2,3,5,7,11,13,17,19,23,29}, x₀ = 2
PASS            = V = 0 pour tout contrôle ON ; V > 0 pour toute perturbation OFF
FAIL            = un ON avec V > 0, ou un OFF avec V = 0
PREDICTION      = V(ρ) croît avec |2·Re ρ - 1| (exposant de croissance, PAS une énergie)
PROOF_PREMISE   = false
```

## Ce qui n'est PAS testé

Aucune énergie, aucune borne, aucun Gram, aucun signed-cross, aucune Mellin. Aucun test
n'utilise `Complex.re` comme réducteur de l'objet : `Complex.re` n'apparaît que dans le
CHOIX du paramètre β des perturbations, jamais comme projection d'un porteur.
