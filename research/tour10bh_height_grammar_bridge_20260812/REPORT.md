# E035 / Tour 10BH — audit du raccord axe des hauteurs ↔ grammaire première

## Doctrine expérimentale

But unique : tester si les véritables hauteurs `gamma_k`, et surtout leurs passages successifs `DeltaGamma_k`, portent une relation canonique avec la grammaire première déjà figée.

Aucune expérience n'est une prémisse Lean. Aucun résultat ci-dessous ne prouve RH.

Données indépendantes utilisées :
- 1 270 607 premiers générés par crible jusqu'à 20 000 000 ;
- 100 ordinées générées par `mpmath.zetazero`, `mp.dps=40`, strictement croissantes ;
- grammaire première canonique : états `{1,5}`, transitions `1→1,1→5,5→1,5→5`, classes `{0,2,4}`, modes `T/B/O`.

## E0 — pont spectral global

Objet : `u=log x`, signal premier total `T(u)` construit depuis les écarts premiers, transformée spectrale aveugle.

Critère : pics extraits sans utiliser les gamma puis appariement un-à-un dans une demi-résolution ; contrôle de 500 ensembles de fréquences leurres.

Résultat :
- résolution `Delta gamma = 0.826636750`, demi-résolution `0.413318375` ;
- 16/20 premières hauteurs appariées un-à-un ;
- médiane du ratio amplitude(vraies gamma)/amplitude(leurres) = 4.568765 ;
- quantile 5 % de ce ratio = 3.282609 ;
- 0/500 contrôles donnent un ratio ≤ 1.

Verdict : `PASS_AS_NUMERICAL_BRIDGE`.

Portée : confirme fortement le raccord `axe premier u=log x ↔ hauteurs gamma`. Ne fournit pas encore de grammaire des passages.

## E1 — porteur mixte exact

Définitions : `Phi(j,n)=gamma_j log p_n`, `Omega(j,n)=DeltaGamma_j * DeltaLogPrime_n`.

Identité testée sur 5000 couples aléatoires :
`Phi(j+1,n+1)-Phi(j+1,n)-Phi(j,n+1)+Phi(j,n)=Omega(j,n)`.

Erreur flottante maximale = `7.85e-13`. Le double télescopage satisfait également l'identité de bord à l'erreur machine.

Verdict : `PASS_EXACT_ALGEBRA_NUMERIC_CONTROL`.

## E2 — première hypothèse : même grammaire, forme forte

Candidat testé : les coefficients spectraux des trois classes premières ont une direction complexe fixe, indépendante de `gamma` et de la fenêtre.

Résultat :
- erreur relative médiane du vecteur de classe tenu fixe : `4.116041` ; p90 `16.434164` ;
- cohérences paire-à-paire des directions de classe selon les fenêtres : `0.584`, `0.698`, `0.638` au lieu de 1.

Verdict : `REFUTED_FOR_FIXED_CLASS_DIRECTION_ONLY`.

Portée stricte : cette réalisation linéaire fixe de « même grammaire » est fausse. Cela ne réfute pas toute grammaire identique possible ni toute relation compatible.

## E3 — grammaire compatible, dépendante de la hauteur

Candidat : chaque gamma porte une signature de classes pouvant dépendre de gamma, stable entre trois fenêtres `u` disjointes.

Contrôle principal sans division par T : cohérence complexe des vecteurs de classes, 100 permutations des labels de classe.

Résultat :
- médiane réelle = `0.581830` ;
- médiane null = `0.522136` ;
- q95 null = `0.607995` ;
- fraction des permutations aussi bonnes ou meilleures = `0.14`.

Verdict : `UNSUPPORTED_NOT_REFUTED`.

La valeur réelle est légèrement au-dessus du null médian mais n'est pas statistiquement exceptionnelle. Aucun morphisme compatible n'est promu.

## E4 — ordre des 99 passages de hauteur

Signature : `Q_j,c = mean_{n de classe c} exp(i DeltaGamma_j log p_n)`.

Contrôles : 1000 permutations de l'ordre des 99 vrais passages ; faibles perturbations des hauteurs ; gaps IID positifs rescalés au même intervalle total ; insertion d'un passage nul.

Résultat :
- percentile du vrai ordre parmi les permutations = `0.483` ;
- z-score contre faibles perturbations = `0.039` ;
- percentile contre les gaps IID même span = `0.000` ;
- insertion de `DeltaGamma=0` change la rugosité de `0.843` à `12.396` selon la position.

Verdict : `NO_ORDER_GRAMMAR_EVIDENCE_IN_TESTED_SIGNATURE`.

Le fort écart aux IID vient de la distribution des valeurs de gaps, pas d'un ordre grammatical démontré, puisque la permutation de l'ordre est banale.

## E5 — collision et information perdue

Pour `DeltaGamma=0` : `Omega=0`, `exp(i Omega)=1` pour toute transition première. Dans les trois classes, le vecteur vaut exactement `(1,1,1)` ; modes : `T=3`, `B=0`, `O=0`.

Mais le noyau local `exp(i DeltaGamma DeltaLogPrime)` est presque dégénéré même pour les vrais passages :
- distance minimale réelle à la collision = `7.410e-06` ;
- médiane = `2.135e-05`.

Donc le pas premier adjacent est trop petit pour porter seul une rigidité forte à grande échelle.

Contrôle d'identité : deux membres de même hauteur mais de beta différents ont exactement la même phase `exp(i gamma u)`. Le canal de hauteur seul est donc aveugle à beta. Le porteur complet coefficient/amplitude distingue cependant fortement la paire réfléchie d'un double contrôle à beta=1/2 :
- beta=0.55: différence relative médiane 0.218834, à Xmax 0.374109.
- beta=0.60: différence relative médiane 0.971067, à Xmax 1.776269.
- beta=0.75: différence relative médiane 11.914159, à Xmax 32.352059.
- beta=0.90: différence relative médiane 89.603630, à Xmax 413.305266.

Verdict : `HEIGHT_PHASE_LOCAL_KERNEL_DEGENERATE_BUT_AMPLITUDE_CHANNEL_SEPARATES`.

Conséquence : la future relation doit relier les hauteurs à l'axe premier sans perdre membre, multiplicité, amplitude/identité. Une grammaire purement phasique serait trop pauvre.

## E6 — gate de formalisation

Le candidat E2 est réfuté dans sa forme testée et E3 n'est pas soutenu. Conformément au protocole, aucune nouvelle grammaire n'est promue en Lean.

Objets suffisamment canoniques pour une future formalisation indépendante : `u=log x`, `exp(i gamma u)`, `DeltaGamma`, `DeltaLogPrime`, `Omega`, identité de différence mixte, télescopage sur les deux axes, `DeltaGamma=0 -> Omega=0 -> exp(i Omega)=1`.

Verdict : `GATE_NOT_PASSED_FOR_GRAMMAR_FORMALIZATION`.

## Conclusion scientifique

1. Le pont axe des premiers ↔ hauteurs des zéros est confirmé numériquement avec force.
2. La première réalisation littérale « même grammaire = même direction de classes » est fausse dans l'observable testé.
3. Une grammaire compatible plus faible n'est pas statistiquement établie avec l'observable testé.
4. Le vrai ordre des 99 gaps n'est pas exceptionnel sous permutation dans la signature testée.
5. Le noyau local `DeltaGamma * DeltaLogPrime` est canonique mais quasi dégénéré ; un raccord utile devra probablement porter sur une phase cumulative/fenêtre plutôt qu'un seul pas premier.
6. Une collision de hauteur est une dégénérescence exacte, mais le canal de hauteur seul oublie beta ; identité/amplitude doivent rester attachées au membre.
7. Aucune conclusion RH, aucun nouveau verrou fermé, aucune prémisse Lean.
