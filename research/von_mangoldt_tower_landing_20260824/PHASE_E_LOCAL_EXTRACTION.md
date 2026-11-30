# Phase E — canal global et extraction locale

## Chaîne certifiée

Le raccord `ψ/θ → -ζ'/ζ → primePowerCorrectionMellin → primeGrammarChannelContinuation` est exact
dans ses domaines. Dans `Re(s)>1/2`, la correction est analytique et ne peut annuler le pôle du
log-dérivé. Pour un vrai zéro droit `ρ` :

- `meromorphicOrderAt_primeGrammarChannelContinuation_zero` donne l'ordre `-1`;
- `tendsto_mul_primeGrammarChannelContinuation_zero` donne la partie principale;
- `residue_primeGrammarChannelContinuation_zero` donne le résidu exact
  `-(zetaZeroMultiplicity ρ : ℂ)`;
- `existsUnique_primeGrammarChannelRegularDatum` fournit le terme régulier canonique;
- `primeGrammarChannelFirstRegularJet` fournit le premier jet régulier sous les hypothèses locales.

## Réponses

1. Oui, le canal fournit une donnée locale finie à chaque zéro exact couvert : position du pôle,
   ordre, résidu/principal coefficient, puis partie régulière et premier jet.
2. Oui, à condition de conserver les positions exactes : deux pôles simples OFF à deux abscisses
   distinctes ne sont pas la même donnée locale qu'un unique zéro ON de multiplicité deux, dont le
   résidu vaut `-2`. L'ordre du log-dérivé seul reste `-1` et ne suffit pas.
3. Le résidu ne dépend que de la multiplicité. La position du pôle contient `Re(ρ)=1/2+d`, donc le
   `d` signé. La partie régulière et le jet retiennent de l'information analytique locale additionnelle,
   sans décomposition canonique par atome premier-puissance.
4. Oui : Round26FC expose le résidu et sa provenance transporteur; Round26FN expose la donnée
   régulière canonique. Ces données sont évaluées au zéro certifié et varient avec sa position.
5. Le résidu est relié exactement au coefficient source par
   `residue_primeGrammarChannelContinuation_eq_carrier_source_mul`. En revanche aucune inversion
   certifiée ne reconstruit le tenseur brut `(branche,p,m)` ni un ratio multi-base depuis la donnée
   régulière; l'égalité qui le ferait serait une prémisse de force cible.

Conclusion : une extraction finie de zerohood est déjà certifiée, mais elle sépare des configurations;
elle n'exclut pas l'existence d'une paire OFF et ne constitue pas une contradiction.
