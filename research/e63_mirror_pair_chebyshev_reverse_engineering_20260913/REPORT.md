# E63 — paire miroir × Chebyshev/Perron × reverse engineering de `(T,beta)`

Date : 2026-09-13

## Statut

Cette note est une piste de recherche documentée. Elle ne modifie aucun maître et ne déclare pas RH prouvée.

Objectif : exploiter l'information qui avait été perdue dans la route SAME_HEIGHT_DIFFERENT_BETA : un zéro OFF hypothétique ne produit pas une seule ligne déplacée, mais la paire fonctionnelle exacte

```text
rho      = beta + i T
rhoStar  = 1-beta + i T
```

avec même hauteur et même multiplicité.

La question est de savoir ce que le canal Chebyshev/Von-Mangoldt/Perron permet de reconstruire de cette paire, sans supposer un contact commun, une fenêtre commune, RH, ni une égalité orientée de force terminale.

## 1. Identité miroir tangentielle exacte

Pour

```text
phi(beta,T) = atan(T/beta),   0<beta<1, T>0,
```

le miroir vérifie

```text
phiStar = phi(1-beta,T).
```

L'écart de phase est exactement

```math
DeltaPhi
= phi(1-beta,T)-phi(beta,T)
= atan( T(2 beta-1) / (T^2 + beta(1-beta)) ).
```

Comme les deux phases sont dans `(0,pi/2)`, la différence appartient à `(-pi/2,pi/2)` et il n'y a pas d'ambiguïté de branche dans cette formule.

Conséquences :

```text
DeltaPhi = 0 <-> beta=1/2
sign(DeltaPhi) = sign(2 beta-1)
DeltaPhi(1-beta,T) = -DeltaPhi(beta,T).
```

À même occurrence tangentielle, le décalage logarithmique des contacts vaut `DeltaPhi/T` par étage ; mais cette clause « même occurrence » NE DOIT PAS être supposée dans la preuve.

## 2. Théorème Lean déjà présent : même hauteur + même contact => beta=1/2

`ScientificRebuild20260828/HeightPrimeBetaDeterminacy.lean` contient déjà :

```text
trueZero_beta_from_height_and_leftContact
beta_eq_of_same_height_and_same_leftContact
beta_eq_half_of_reflection_sameEvent_leftContact
```

La dernière composition est exactement :

```text
same T
+ same actual left contact for rho and rhoStar
-> betaStar = beta
+ betaStar = 1-beta
-> beta = 1/2.
```

Ce théorème est une conséquence valide ; ce qui manque est la production, et non la supposition, de l'égalité du contact sur le même événement.

## 3. Reverse engineering spectral déjà produit sur une arête première

`ScientificRebuild20260829/PreOffZeroPrimeEdgeRigidity.lean` et
`Round26AMPrimeScaleCharacterFaithfulness.lean` contiennent une route plus forte qui n'exige pas l'égalité de contacts.

Sur deux premiers distincts `P,Q`, la paire

```text
voiceScaleCharacter rho (log P)
voiceScaleCharacter rho (log Q)
```

détermine injectivement le nombre complexe `rho` entier.

Le théorème load-bearing est :

```text
voiceScaleCharacter_two_prime_scales_injective
```

La preuve utilise la factorisation unique : une relation entière non triviale entre `log P` et `log Q` de deux premiers distincts est impossible.

`vonMangoldtPrimeEdgeVoiceSignature_eq_canonical` garantit que la reconstruction Von Mangoldt ne change pas les deux extrémités premières de l'arête.

Ainsi, SI la signature membre-sensible est conservée, une arête canonique permet déjà de relire `(T,beta)` sans choisir une fenêtre tangentielle.

## 4. Forme centrée du couple miroir

Écrivons

```text
d = beta - 1/2.
```

Pour une échelle positive `P`, le caractère centré a la forme

```math
q_rho(P)     = P^{-d} exp(-i T log P),
q_rhoStar(P) = P^{ d} exp(-i T log P).
```

Donc

```math
q_rhoStar(P) / q_rho(P) = P^{2d} = P^{2 beta-1}.
```

Le rapport est réel positif, égal à `1` exactement lorsque `beta=1/2`.

Le produit est

```math
q_rho(P) q_rhoStar(P) = exp(-2 i T log P),
```

qui élimine la position radiale et ne conserve que la hauteur modulo la période de l'échelle.

La somme symétrique est

```math
S_P(rho)
= q_rho(P)+q_rhoStar(P)
= 2 cosh(d log P) exp(-i T log P).
```

Elle ne distingue pas `beta` de `1-beta`, ce qui est correct : l'objet naturel est l'orbite miroir non ordonnée.

Son module donne exactement

```math
|S_P| = 2 cosh(|d| log P).
```

Donc, à `P>1`, `|S_P|` détermine `|beta-1/2|`. Deux échelles premières distinctes lèvent ensuite l'ambiguïté de phase pour `T`, par la même factorisation unique déjà formalisée dans `voiceScaleCharacter_two_prime_scales_injective`.

Cette observation est ALGÉBRIQUE ; elle ne dit pas encore que Chebyshev fournit `S_P`.

## 5. L'objet pair-first exact existe déjà avant agrégation globale

`Round26B4ReflectionOrbit.lean` construit :

```text
reflectionOrbit rho = {rho, reflectConjZero rho}
orbitStepContribution rho n k
```

avec :

```text
card orbit = 1 <-> beta=1/2
card orbit = 2 <-> beta!=1/2
```

et, hors ligne,

```text
orbitStepContribution rho n k
= zeroPrimeStepContribution rho n k
+ zeroPrimeStepContribution rhoStar n k.
```

C'est une somme FINIE EXACTE sur l'orbite, jamais une moyenne, un smoothing ou une approximation.

La somme collective de la formule explicite se réorganise exactement en somme de contributions d'orbites.

## 6. Forme Perron exacte de la paire

Le dépôt utilise

```text
Perron.f x rho = x^rho / (rho (rho+1))
nontrivialZeroResidueTerm x rho
= -m(rho) * Perron.f x rho.
```

Pour `rho=1/2+d+iT` et son miroir `rhoStar=1/2-d+iT`, la contribution ponctuelle de l'orbite est donc exactement

```math
R_orbit(x)
= -m x^{1/2+iT}
  [ x^d/((1/2+d+iT)(3/2+d+iT))
    + x^{-d}/((1/2-d+iT)(3/2-d+iT)) ].
```

La contribution de transition première `P -> Q` est

```math
R_orbit(Q)-R_orbit(P).
```

Cette expression est invariante sous `d -> -d` : elle porte naturellement la paire non ordonnée `{beta,1-beta}`.

## 7. Contrôle numérique local effectué dans cette session

Contrôle de falsification uniquement, pas prémisse :

- 15 hauteurs réelles historiques de E45 ;
- beta contrôles `.10,.25,.40,.45,.49` ;
- deux arêtes premières successives par événement ;
- observable : deux `orbitStepContribution` complexes, calculés avec le noyau Perron exact ci-dessus ;
- inconnues : `(beta,T)`.

Sur les 75 configurations testées, la jacobienne réelle

```text
(beta,T) -> (Re O1, Im O1, Re O2, Im O2)
```

a rang local `2` dans 75/75 cas. La plus petite valeur singulière observée est restée strictement positive (~`6.0e-4`).

Un contrôle explicite sur `T=25.010857580...`, `beta=.25`, arêtes `5->7` et `7->11`, retrouve les deux solutions symétriques attendues :

```text
(beta,T) = (.25, 25.010857580...)
(beta,T) = (.75, 25.010857580...)
```

Aucune revendication d'injectivité globale n'est tirée de ce contrôle. La cible Lean naturelle est une injectivité modulo réflexion.

## 8. Le même partenariat possède déjà M^Z=M + deux carriers + Perron

`SemanticTransportClosure20260821/FinalConditionalFirstReturnClosure.lean` et
`FullyAlignedSameEventContext.lean` montrent que, pour le même objet `X` :

```text
X.zero et X.mirror sont dans la même capture complète
primeSide = M
primeSide = M^Z
même bloc premier [start,finish)
directPerronCarrierWeld sur X.zero
reflectedPerronCarrierWeld sur X.mirror
retour grammatical exact sur le bloc
non-retour spectral du membre hors ligne sur le même bloc.
```

Ceci est beaucoup plus fort que la seule donnée `same prime`.

## 9. Ce que la fibre actuelle conserve réellement

`Round27DLocalizedPartnership.lean` est explicite :

```text
CanonicalLocalizedZeroPrimePartnership
```

conserve :

- l'identité des deux membres ;
- leur même fibre de hauteur ;
- `beta` et `1-beta` via `directFiber/reflectedFiber` ;
- le même bloc premier ;
- les mêmes états et transitions grammaticaux issus du même `primeSide` ;
- les deux carriers individuels ;
- leur transport orienté complet.

Mais le type affirme également qu'il est habité pour tout vrai zéro et qu'il ne contient :

```text
aucune égalité orientée terminale
aucune normalité
aucune unitarité
aucune conclusion de criticité.
```

Ainsi, aujourd'hui :

```text
GRAMMATICAL_RETURN
```

n'implique pas automatiquement

```text
MEMBER_SPECTRAL_RETURN.
```

Le couple OFF réalise précisément un `split return` : retour du bloc grammatical, non-retour de la branche membre-sensible.

## 10. Conclusion scientifique de E63

La correction `beta <-> 1-beta` apporte bien une information essentielle. Elle permet de remplacer la question vague « beta-only peut-il suivre les événements ? » par un problème pair-first exact.

Ce qui EST maintenant acquis :

```text
A. le miroir est une orbite 1->2 à hauteur fixe ;
B. la phase tangentielle miroir est explicitement déterminée par 2 beta-1 ;
C. même hauteur + même vrai contact force beta=1/2 ;
D. deux échelles premières déterminent un membre complexe entier ;
E. la contribution Perron de l'orbite est exacte avant agrégation ;
F. le même partenariat contient déjà M^Z=M, les deux carriers et les deux welds Perron ;
G. OFF produit sur ce même objet : retour grammatical + non-retour spectral.
```

Ce qui N'EST PAS encore produit :

```text
GRAMMATICAL_RETURN -> MEMBER_SPECTRAL_RETURN
```

ou toute conséquence strictement plus primitive qui l'impliquerait.

La formulation générique `CANONICAL_WINDOW_TRANSPORT` est donc trop large. La cible resserrée devient :

```text
PAIR_CHEBYSHEV_FIBER_RETURN_WELD
```

c'est-à-dire : dériver depuis les données DÉJÀ présentes du même partenariat une loi qui transporte le retour du `primeSide` vers le relèvement spectral/Perron de la même orbite, sans poser d'égalité orientée de force RH.

## 11. Test de non-circularité obligatoire

Toute proposition candidate doit être classifiée avant emploi.

Rejet immédiat si elle est seulement une reformulation de :

```text
character(rho,P) = character(rhoStar,P)
carrier direct norm = carrier reflected norm
oriented entries equal
member spectral return on every grammatical return
```

sans producteur indépendant, car les théorèmes historiques montrent que ces égalités sont déjà de force critique/RH.

La prochaine recherche doit donc viser une identité plus primitive venant du canal Perron/Chebyshev réellement étiqueté par la fibre, ou conclure honnêtement que la fibre actuelle ne transporte pas cette donnée.

## 12. Statut

```text
MIRROR_COMPLEMENT_BETA_USED = true
PAIR_FIRST_OBJECT_EXISTS = true
PAIR_ORBIT_PERRON_CONTRIBUTION_EXISTS = true
TWO_PRIME_SCALE_MEMBER_INJECTIVITY = proved
SAME_PARTNERSHIP_MZ_EQ_M = proved
SAME_PARTNERSHIP_DIRECT_REFLECTED_CARRIERS = proved
SAME_PARTNERSHIP_PERRON_WELDS = proved
GRAMMATICAL_RETURN = proved
OFF_MEMBER_SPECTRAL_NONRETURN = proved
PAIR_PERRON_LOCAL_REVERSE_ENGINEERING_CONTROL = 75/75 local-rank-2
PAIR_CHEBYSHEV_FIBER_RETURN_WELD = not_produced
UNCONDITIONAL_OFF_CONTRADICTION = false
LEAN_FINAL_RH_CERTIFIED = false
```
