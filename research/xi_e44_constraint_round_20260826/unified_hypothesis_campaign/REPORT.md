HEAD_INITIAL = 97383d9fc57030d123da3c9c62160e3d9e3c2367
HEAD_FINAL = 97383d9fc57030d123da3c9c62160e3d9e3c2367
FILES_CHANGED = 24 files in the working tree for this resumed mission

NARROW_COMPILES = PASS
ROOT_BUILD = PASS (9010 jobs)
SORRY_COUNT = 0
ADMIT_COUNT = 0
NEW_AXIOMS = 0
AXIOMS = propext, Classical.choice, Quot.sound

HYPOTHESES_TESTED = 34
HYPOTHESES_PROVED = 5 (4 LEAN_PROVED, 1 PAPER_PROVED)
HYPOTHESES_REFUTED = 10 (7 REFUTED, 3 CLOSED_NEGATIVE)
HYPOTHESES_TARGET_STRENGTH = 3
HYPOTHESES_RH_HARD_EQUIVALENT = 3
HYPOTHESES_NUMERIC_ONLY = 9
HYPOTHESES_OPEN = 4

BEST_SURVIVING_ROUTE = H2 — preserved strict A/G interlacing
FIRST_EXACT_MISSING_THEOREM = independent raw strict-right contour decay bound
RIEMANN_HYPOTHESIS_PROVED = false

# Rapport final — campagne unifiée de fermeture H1–H39

Date : 2026-08-27

## Verdict

La campagne demandée est terminée sans fermeture de RH. Elle a corrigé le socket abstrait en
`rightHalfMultiplicityNat`, pré-enregistré et exécuté un nouveau holdout, soumis les 34 hypothèses
au même vocabulaire de statut, formalisé les invariants exacts non terminaux, testé les compositions
obligatoires et isolé le premier socket exact restant.

Le résultat scientifique principal est négatif mais net : aucune des nouvelles lois locales,
miroir, de courbure, de Wronskien, de densité ou de coût quantifié ne fournit une exclusion OFF
indépendante. Les données renforcent H2 et H4, sans les promouvoir en théorèmes.

## Holdout indépendant

La pré-inscription a figé les rangs centraux 61..120, dix sections radiales jusqu'à `x=.499`, le
domaine `10<=t<=250`, huit contours nouveaux et les contrôles synthétiques avant calcul.

```text
A/G interlacing = 10/10 sections
A roots / G roots = 108 / 107 on every section
minimum adjacent gap = 0.2988545784
minimum gap / RvM spacing = 0.1569665676
jet sign errors N=0,1,2,3,4 = 0,0,0,0,0
N=2 maximum relative error = 4.6389068e-4
strict-right numeric windings = 0,0,0,0,0,0,0,0
center-control windings = 29,38,48,58,69,79,94,108
interval certification = false
```

Les windings nuls ne sont pas utilisés pour apprendre une borne : le label strict-right réel est
dégénéré. Les contours center-crossing positifs restent le kill-test contre toute prétention qu'une
simple échelle décroissante borne génériquement le compteur.

## Classement complet

```text
LEAN_PROVED = H10 H11 H20 H21
PAPER_PROVED = H5
NUMERIC_SUPPORTED = H2 H3 H4 H6 H7 H14 H35 H36 H37
OPEN = H9 H13 H28 H39
TARGET_STRENGTH = H1 H12 H29
RH_HARD_EQUIVALENT = H22 H25 H33
REFUTED = H8 H23 H24 H30 H32 H34 H38
CLOSED_NEGATIVE = H26 H27 H31
```

H30 échoue parce que la courbure radiale de `log|xi|` change de signe. H31 échoue comme barrière
de courbure globale. H32 confondait orientation positive d'une intersection et impossibilité de
l'intersection. H34 échoue car `4*x^2` tend vers zéro pour des contrôles OFF approchant le centre.
H38 ne distingue pas le centre des contrôles OFF par le signe proposé.

H35, H36 et H37 passent exactement leurs kill-tests finis pré-enregistrés, mais restent
`NUMERIC_SUPPORTED`. H39 ne fournit qu'un petit résidu de flux numérique, sans certification ni
loi de décroissance, et reste `OPEN`.

## Lean

`XiAGUnifiedExactInvariants.lean` formalise H20/H21, le facteur polynomial du quartet et son
discriminant, les identités implicites H31 et les identités locales utilisées pour auditer H32.
Il ne contient aucune interface cachant une prémisse ouverte. Le build racine passe et les axiomes
sont limités à ceux autorisés.

## Tentative de fermeture

Les trois meilleures survivantes sont H2, H4 et H12. Les paires, le triple, ainsi que toutes les
compositions imposées par la mission ont été examinés. Elles donnent des chaînes conditionnelles
cohérentes, mais aucune ne déduit un nouveau théorème terminal à partir des seuls faits acquis.

La meilleure route empirique est H2 : obtenir une loi Sturm/de Branges spécifique à xi qui force
l'interlacement A/G. L'interface formelle la plus courte est H12. Son premier théorème manquant est
une estimation brute du contour strictement droit, dérivée d'une cancellation indépendante :

```text
(rightHalfMultiplicityNat T : Real) <= C * remainder(T)
remainder(T) -> 0.
```

Par l'identité d'argument-principe et la monotonie déjà prouvées, cette estimation fermerait le
compteur à toute hauteur. Elle reste `TARGET_STRENGTH`; elle n'est ni supposée ni annoncée comme
progrès analytique. En conséquence, `RIEMANN_HYPOTHESIS_PROVED = false`.
