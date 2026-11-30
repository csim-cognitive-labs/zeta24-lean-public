# Phase G — réaudit de `anthropics/zeta-23-lean`

Audit source en lecture seule sur `/tmp/zeta-23-lean-audit`, `main` public au commit
`cec57f919ccf34e5fa5372b4ba332f7c848bbb6e`.

## Architecture vérifiée

- `gammaOf ρ=(ρ-1/2)/i` place la hauteur dans sa partie réelle et le défaut radial dans sa partie
  imaginaire.
- `evalVec z k = phiHat (gammaOf z - tau k)`; la réflexion produit le vecteur conjugué.
- `Az` et les blocs finis somment les points distincts avec multiplicité explicite.
- Une paire hors ligne contribue
  `m(uuᵀ + conj(u)conj(u)ᵀ) = 2m xxᵀ - 2m yyᵀ`.
- L'assemblage aval consomme rang, trace, norme de Frobenius, indice positif, nombre et multiplicité.
- Pour les observables de `TightMult.lemmaR_tight` à `c=2`, atome simple, double ON et paire OFF
  serrée peuvent être simultanément extrémaux : ces observables ne séparent donc pas les cas.

## Sept recherches ciblées

1. Aucun extracteur de partie principale/résidu local n'est appliqué avant la compression rang-trace.
2. Aucun observable aval ne conserve un signe radial ordonné de la paire.
3. Aucune quantité non serrée déjà reliée au côté premier ne sépare la paire OFF du double ON.
4. Aucun théorème d'injectivité/récupération de `gammaOf ρ` depuis un nombre fini de `evalVec`.
5. La formule explicite et `Az` donnent une architecture global-vers-bloc fini avec provenance des
   multiplicités, mais pas une exclusion directe nouvelle.
6. Le paramètre de bande `0<λ≤1` donne `L=λ log(T/2π)`, `X=e^L=(T/2π)^λ` et une dimension de l'ordre
   de `LT/(2π)`. Augmenter la résolution accroît donc la portée première `n≤X` et les termes de coût/
   erreur comprenant notamment `X` et `T^(λ/2-1)`.
7. `PairCeiling` contrôle une corrélation agrégée et son certificat. Il illustre le compromis de
   résolution, mais ne fournit ni récupération d'un membre ni analogue exact de l'amplification par `m`.

Objets directement réutilisables pour une exclusion : aucun. Motifs méthodologiques réutilisables :
`gammaOf/evalVec`, bloc hyperbolique de paire, passage `Az` global-vers-fini, audit de serrage et plafond
de paire.

`ZETA23_CLASSIFICATION=METHOD_ONLY_NO_DIRECT_CLOSURE`.
