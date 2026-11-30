# Ledger des domaines analytiques

| Objet / théorème | Convergence de série | Domaine certifié | continuation globale ? | hypothèse vrai zéro ? | donnée locale | membre après continuation ? |
|---|---|---|---|---|---|---|
| `thetaMellin`, `psiMellin` | `Re(s)>1` | `Re(s)>1` | non par ces définitions | non | non | non |
| `grammarSectorPrimeDirichlet` | sommabilité certifiée pour `Re(s)>1` | valeur `tsum` totalisée partout, égalités seulement `Re(s)>1` | non secteur par secteur | non | non | secteur seulement comme index brut |
| `four_grammar_sector_prime_dirichlet_recomposition_re_gt_one` | `Re(s)>1` | `Re(s)>1` | non | non | non | quatre sommes encore séparées dans ce domaine |
| `primePowerCorrectionMellin` | intégrale, pas série de Dirichlet brute | analytique pour `Re(s)>1/2` | demi-plan droit `Re(s)>1/2` | non | valeur/derivées analytiques | non |
| `negLogDerivRiemannZeta` | série première pour `Re(s)>1` | méromorphe via ζ | oui au sens de la fonction ζ | non | pôles aux zéros | non |
| `primeGrammarChannelContinuation` | égale aux quatre secteurs seulement `Re(s)>1` | méromorphe pour `Re(s)>1/2` | canonique sur ce demi-plan | non pour la définition | oui | canal global, non `(p,m,branche)` |
| `meromorphicOrderAt_primeGrammarChannelContinuation_zero` | sans objet | vrai zéro, `Re(ρ)>1/2` | hérite du canal | oui | ordre `-1` | non |
| `residue_primeGrammarChannelContinuation_zero` | sans objet | vrai zéro, `Re(ρ)>1/2` | hérite du canal | oui | résidu `-multiplicité(ρ)` | non |
| `primeGrammarChannelRegularDatum` / unicité | sans objet | zéro avec régularisation locale | locale canonique | oui | terme régulier unique | non |
| `primeGrammarChannelFirstRegularJet` | sans objet | zéro avec analyticité locale requise | locale canonique | oui | premier jet régulier | non |
| `PrimeHeightCrossFiber` | `tsum` brut | totalisé, identité de série seulement où elle converge | non prouvée dans la bande critique | non | non | orientation encodée mais non continuée canoniquement |
| `PrimeHeightCrossPairFiber` | idem | paire de valeurs brutes | non | non | non | deux composantes brutes |
| `crossChannelContinuation Corr` | sans objet | selon l'hypothèse sur `Corr` | paramétrée | non | conditionnelle | oui seulement conditionnellement |
| `orientedTau15Cont`, `orientedTau51Cont` | sans objet | selon `Corr` | paramétrée | non | conditionnelle | oui seulement conditionnellement |
| `IsConnectedAdjacentCorrelationContinuation Corr` | égalité brute `Re(s)>1` | demande différentiabilité `Re(s)>1/2` | serait le raccord requis | non | non | aucun habitant construit |

Une définition totalisée par `tsum` n'est pas, à elle seule, une continuation analytique.
