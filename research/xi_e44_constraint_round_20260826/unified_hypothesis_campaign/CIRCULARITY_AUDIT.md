# Audit de circularité de la campagne unifiée

## Objets sûrs réutilisés

- `rightHalfMultiplicityNat T` est le compteur concret des vrais zéros strictement droits.
- son cast réel est `riemannZeta.N' (1/2) T`;
- sa monotonie et l'identité d'argument-principe sont Lean prouvées;
- la phase miroir, le premier moment nul, le résidu `4x²` et la croissance miroir sont exacts;
- les PDE A/G et le Jacobien local positif sont des identités, pas des exclusions.

## Gates target-strength détectés

- `rightHalfMultiplicityNat T=0`, winding droit nul et toute borne brute décroissante de H12;
- interlacement A/G universel, G non nul sur A=0 et séparation universelle;
- annulation universelle de la dispersion radiale;
- `ReflectedChangeFamilyCompatibility`, déjà Lean équivalente à RH;
- size-law miroir en exponent central assez forte pour exclure tout OFF;
- Laguerre–Pólya globale, Jensen hyperbolique tous degrés, Weil/Li complets.

Ces propositions ne sont utilisées que comme cibles ou comme diagnostics d'équivalence.

## Contrôles de non-circularité

1. Les windings strict-right numériques valent zéro sur les données connues; ils ne servent jamais
   de labels pour apprendre une constante C.
2. Les contours center-crossing positifs tuent toute prétention qu'une simple échelle décroissante
   borne génériquement un winding.
3. Le Jacobien E44 change une densité mais préserve le degré; son inverse n'est jamais multiplié au
   compteur brut.
4. RvM fixe un nombre total croissant; son reste relatif normalisé n'est pas déclaré observable de
   bord.
5. Les points beta=.5,.51,.55,.6,.7,.9 sont étiquetés synthétiques et jamais appelés zéros.
6. Les rangs 61..120 n'ont été évalués qu'après écriture de `PREREGISTRATION.json`.
7. Aucun résultat numérique n'est importé dans Lean.

## Audit des routes globales

- H22/H28: toute force tous-degrés utile retombe sur un critère RH-équivalent.
- H25: une majoration centrale uniforme de la paire miroir est au moins de la classe des
  estimations classiques RH de psi.
- H33: la positivité complète de Weil/Li est refusée comme prémisse.
- H29: la positivité terme à terme n'apporte aucune borne/nulité du total.
- H39: soustraire un winding mesuré peut cacher le compteur; le résidu reste diagnostic seulement.

## Conclusion

La campagne ne contient pas de chaîne kernel-checkée allant d'hypothèses indépendantes à
`rightHalfMultiplicityNat T=0` pour tout T. `RIEMANN_HYPOTHESIS_PROVED=false`.
