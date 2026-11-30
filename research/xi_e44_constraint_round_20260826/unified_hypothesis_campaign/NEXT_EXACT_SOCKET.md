# Premier théorème exact manquant

## Verdict

La campagne ne découvre aucun lemme intermédiaire indépendant qui dérive la nullité du compteur.
Le premier socket formel non rempli reste donc une estimation **brute**, spécifique au demi-strip
droit, de l'intégrale déjà définie dans le dépôt.

Une forme exacte, sans nouveau compteur abstrait, est :

```text
∃ C : Real, 0 < C ∧
∃ remainder : Real -> Real,
  DecaysToZeroAtInfinity remainder ∧
  ∀ T : Real, ∀ R : RightHalfPaddedRectangle T,
    -re (RectangleIntegral' negLogDerivRiemannZeta R.lowerLeft R.upperRight)
      <= C * remainder T
```

Par l'identité Lean existante, le membre gauche est exactement

```text
(rightHalfMultiplicityNat T : Real).
```

La monotonie du compteur transforme alors la nullité éventuelle en nullité à toute hauteur.

## Pourquoi ce socket n'est pas déclaré progrès analytique

Sous l'identité d'argument-principe déjà prouvée, cette estimation a la force terminale requise et
doit rester `TARGET_STRENGTH` tant qu'elle n'est pas dérivée d'une cancellation de bord indépendante.
Les candidats testés n'y parviennent pas :

- densité première : décroissante mais sans lien au contour brut;
- inverse du Jacobien E44 : erreur de type, car le degré est invariant;
- reste RvM relatif : normalisé, non observable de bord;
- flux gauche H39 : numérique, non certifié et défini avec un crossing de contrôle;
- bornes horizontales P4.4c/P4.4d : contrôlent certaines arêtes mais ne donnent pas l'annulation
  spécifique du contour droit complet.

## Route empirique parallèle

H2 demeure le meilleur guide numérique. Son premier énoncé terminal concret est

```text
∀ y t : Real, 0 < y -> y < 1/4 -> 0 < t ->
  ¬ (A(y,t)=0 ∧ G(y,t)=0).
```

Mais cet énoncé est exactement le verrou A/G; l'introduire comme interface Lean n'ajouterait aucune
preuve. Le prochain travail utile doit donc produire soit une vraie loi Sturm/de Branges spécifique
à xi qui implique l'interlacement, soit la cancellation de bord indépendante ci-dessus.

```text
RIEMANN_HYPOTHESIS_PROVED = false
```
