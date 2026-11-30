# Phase F — routage des secteurs orientés

| Objet | Classification | Justification |
|---|---|---|
| `grammarSectorPrimeDirichlet` | `RAW_TOTALIZED_TSUM` | la définition existe partout; la sommabilité et la sémantique de série sont certifiées pour `Re(s)>1` |
| recomposition des quatre secteurs | `CERTIFIED_SERIES_VALUE` | égalité avec le canal global seulement pour `Re(s)>1` |
| `PrimeHeightCrossFiber` | `RAW_TOTALIZED_TSUM` | aucune égalité dans la bande critique avec une continuation sectorielle canonique |
| `PrimeHeightCrossPairFiber` | `RAW_TOTALIZED_TSUM` | paire des valeurs brutes `τ15/τ51` |
| `crossChannelContinuation Corr` | `PARAMETERIZED_CONTINUATION` | dépend d'une fonction `Corr` libre |
| `orientedTau15Cont Corr` | `PARAMETERIZED_CONTINUATION` | dépend de la même donnée libre |
| `orientedTau51Cont Corr` | `PARAMETERIZED_CONTINUATION` | idem |

Réponses critiques :

1. Non, `PrimeHeightCrossFiber` n'est pas prouvé égal, dans la bande critique, à une continuation
   canonique de ses secteurs.
2. Non, aucun `Corr` canonique satisfaisant le raccord n'est construit.
3. Non, le pôle global ne peut donc pas être routé inconditionnellement vers `τ15` et `τ51` séparément.
4. Le plus petit type manquant déjà formulé est un habitant de
   `IsConnectedAdjacentCorrelationContinuation Corr` : égalité au canal brut pour `Re(s)>1` et
   différentiabilité dans `Re(s)>1/2`. Il ne demande aucune égalité terminale directe.

Verdict : continuation orientée paramétrée, pas canonique.
