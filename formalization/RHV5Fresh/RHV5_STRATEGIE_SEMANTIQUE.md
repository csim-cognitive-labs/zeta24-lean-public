# RHV5Fresh — MAÎTRE SÉMANTIQUE RESTAURÉ ET CONSOLIDÉ — 2026-09-21

## 0. Autorité absolue et règle de cascade

Ce document redevient l'autorité sémantique du programme RHV5/RHV6.

```text
SÉMANTIQUE
  ↓
MATHÉMATIQUE
  ↓
LEAN
  ↓
CODE
```

Aucun build Lean, aucun wrapper historique et aucun diagnostic ne peut réécrire le sens du
maître. Un contre-test Lean peut réfuter une **implémentation** d'une flèche ; il ne peut
remplacer la flèche sémantique par une autre.

La restauration historique reste disponible en annexes, mais la route terminale active est
désormais fixée par la correction du 21 septembre : **EXPECTED MINIMUM est le cœur de la
mâchoire positive**, et la seconde mâchoire vient uniquement du **premier effectivement
compté aux contacts authentiques propres de la seconde Tour OFF**.

Le présent corps normatif conserve les résultats amont utiles sans conserver leurs anciennes
fermetures terminales :

1. Tour tangentielle, contacts authentiques, inversion et géométrie miroir ;
2. reconstruction/ordre premier et progression obligatoire déjà démontrée ;
3. comptage Von Mangoldt/Chebyshev appliqué après production indépendante des contacts ;
4. comparaison directe `p_min ≤ p_compté < p_min`.

Les anciennes routes O60 événementielle, SAME-EVENT et SAME-PRIME ne sont plus normatives.

Les annexes conservent les textes historiques complets. En cas de conflit entre une annexe
et ce corps normatif restauré, **ce corps normatif prévaut**.

## 1. Domaine scientifique

On ne travaille qu'avec de vrais zéros non triviaux de ζ.

Pour tout membre vrai supérieur :

```text
z = β + iT
0 < β < 1
T > 0
β(z) = Re z
T(z) = Im z
```

β et T sont des coordonnées physiques/analytiques du membre. Ils ne sont pas des index
premiers et ne doivent jamais être remplacés par un couple technique d'adresses.

Sous OFF :

```text
β ≠ 1/2
z* = 1 - β + iT
z* ≠ z
T(z*) = T(z)
β(z*) = 1 - β(z)
```

Le miroir est un second vrai zéro et possède sa propre Tour.

## 2. Les trois grammaires et rien de plus

### Z — vrais zéros

Z est la grammaire ordonnée des vrais zéros non triviaux. L'ordre est celui utilisé par
la reconstruction du programme. Les membres consécutifs sont des objets de Z, pas des
positions de Tour.

### T — Tour propre

Chaque vrai membre z possède exactement une Tour propre intrinsèque.

La famille analytique de la Tour est décrite par :

```text
φ(z) = atan(T/β)
T log C_k = φ + kπ
log C_k = (φ + kπ)/T
C_k = exp((φ + kπ)/T)
```

Le symbole technique k indexe une famille analytique dans Lean. **k n'est pas un objet
sémantique de la démonstration terminale.** Il ne désigne ni un événement, ni un premier,
ni une occurrence, ni une donnée scientifique indépendante.

### M — histoire première unique

M est l'unique histoire ordonnée des nombres premiers :

```text
Prime
π(x)
p_n
succ
g_n = p_(n+1) - p_n
```

Les comptages locaux, anchors, counted places et autres wrappers ne créent jamais une
deuxième histoire première.

## 3. Origine exacte de TAN-Q

L'incidence tangentielle est :

```text
tan(T log C) = T/β.
```

Avec :

```text
φ = atan(T/β)
```

et la périodicité :

```text
tan(θ + π) = tan θ,
```

les incidences consécutives d'une même Tour satisfont :

```text
T log C_k     = φ + kπ
T log C_(k+1) = φ + (k+1)π
```

donc :

```text
log C_(k+1) - log C_k
  = [(φ+(k+1)π) - (φ+kπ)] / T
  = π/T.
```

Ainsi :

```text
q(T) := π/T
```

est un théorème interne de la Tour.

β déplace l'origine de phase ; β ne modifie pas le pas interne.

Pour un span m>0 :

```text
log(C+/C-) = mπ/T.
```

Les contacts et le span permettent l'inversion :

```text
T = mπ / log(C+/C-)
β = T / tan(T log C-)
```

lorsque la branche/certification correspondante est fixée.

Aucune de ces identités ne dit que π/T est un gap premier.

## 4. Incidences candidates et contacts authentiques

Les fonctions Lean de la forme :

```text
contactMinusAt z k
contactPlusAt  z k
towerStateAt   z k
```

décrivent une famille analytique paramétrée. Elles certifient une paire fournie ; elles ne
sélectionnent pas par elles-mêmes l'événement effectivement parcouru.

La sémantique terminale ne doit donc jamais être :

```text
chercher k
→ choisir un barreau
→ appeler ce barreau l'événement.
```

La sémantique est :

```text
vrai membre
→ Tour propre
→ voyage réel de cette Tour
→ cellule effectivement parcourue
→ contacts effectifs
→ lecture arithmétique
```

On peut utiliser une adresse technique dans le code pour représenter cette cellule, mais
elle reste une coordonnée dérivée de la représentation ; elle n'est pas une donnée
scientifique primitive.

En particulier, aucune sélection de la cellule terminale ne peut recevoir comme entrée :

```text
un premier cible
un rang premier
memberMZOccurrence
canonicalAddress
countingAddress
chainState
receptionState
```

puis prétendre constituer une lecture indépendante de la Tour.

## 5. Histoire première, événement discret et EVENT-MIN

Un événement grammatical premier est un franchissement effectif entre deux positions
premières distinctes p et q de M.

Sa taille arithmétique est :

```text
E(p,q) := |q-p|.
```

Comme p,q sont des entiers distincts :

```text
p ≠ q  ⇒  E(p,q) ≥ 1.
```

Le minimum existe dans l'histoire elle-même :

```text
E(2,3) = 1.
```

Ce principe ne suppose pas historiquement que deux zéros quelconques correspondent à deux
premiers successifs. Dans RHV5, la reconstruction ordonnée M^Z fournit en plus, pour la
notion précise de membres consécutifs utilisée par cette grammaire, le raccord d'occurrence
décrit plus bas.

## 6. GP1–GP4 — raccord PRE-OFF

Avant toute injection OFF :

```text
GP1  les contacts/événements lus appartiennent à l'unique histoire M ;
GP2  une nouvelle occurrence grammaticale distincte exige un franchissement effectif ;
GP3  le raccord Tour → contacts → histoire première conserve le caractère nul/non nul
     du franchissement effectivement réalisé ;
GP4  tout franchissement non nul entre événements premiers distincts a taille ≥ 1.
```

TAN-Q et GP1–GP4 sont distincts.

```text
TAN-Q : géométrie interne de la Tour.
GP1–GP4 : raccord événementiel à l'histoire première.
```

Il est interdit d'identifier numériquement :

```text
π/T = E(p,q)
```

comme principe terminal.

## 7. Canal zéro et Seam M^Z=M

Le canal analytique est :

```text
ζ
→ vrais zéros et multiplicités
→ formule explicite / von Mangoldt
→ ψ
→ rPsiZeroChannel
→ fnReconstructGrammar
→ M^Z
→ M.
```

Le contrat est :

```text
M^Z = M.
```

L'occurrence grammaticale d'un membre est reconstruite côté zéro, puis identifiée par
théorème à l'occurrence canonique de M.

Le Seam ne doit jamais être remplacé par une définition injectant directement le premier
attendu dans la Tour.

## 8. Piège grammatical construit avant OFF

Pour deux membres consécutifs a,b de la grammaire Z :

```text
Consecutive_Z(a,b)
→ n(b)=n(a)+1
→ EV(b)=succ(EV(a)).
```

Dans la reconstruction M^Z=M, la version RHV5 de ce contrat donne :

```text
Occ_MZ(a) = p_n
Occ_MZ(b) = p_(n+1)
p_n < p_(n+1)
p_n ≠ p_(n+1).
```

Cette rigidité est acquise **avant OFF**.

Le terminal ne doit pas redéfinir la progression après avoir vu le miroir.

## 9. Un seul événement canonique

La démonstration suit un seul événement scientifique E.

Les représentations membre, Tour, fibre, hauteur, M^Z et M sont des lectures du même E
lorsque les raccords correspondants sont appliqués.

Le contrat sémantique est :

```text
EV_Z
= EV_Tour
= EV_fibre
= EV_height
= EV_MZ
= EV_M
```

Ces égalités sont des raccords scientifiques à transcrire ; elles ne signifient pas que
tous les wrappers Lean historiques doivent être définitionnellement égaux.

Créer artificiellement deux événements :

```text
E_Z
E_HE
```

puis déclarer leur raccord « question scientifique ouverte » viole le maître.

## 10. Miroir analytique exact

Sous OFF :

```text
z  = β+iT
z* = 1-β+iT
```

Les deux Tours ont le même pas interne :

```text
q_z  = π/T
q_z* = π/T.
```

À même coordonnée analytique k, la séparation de phase est :

```text
Δ_mir(β,T)
  = [atan(T/(1-β)) - atan(T/β)] / T.
```

Sous OFF :

```text
Δ_mir ≠ 0
0 < |Δ_mir| < π/(2T).
```

Les trois grandeurs suivantes sont différentes :

```text
internalStep            = π/T
mirrorPhaseDisplacement = Δ_mir
mirrorHeightGap         = T(z*)-T(z) = 0.
```

Il est interdit de déduire :

```text
Δ_mir = 0
```

du seul fait que le gap de hauteur vaut zéro.

## 11. Orientation du miroir — résultat auxiliaire

Les résultats RHV5 plus fins établissent, pour la paire ordonnée à même hauteur, que le
membre postérieur est en retrait dans les coordonnées candidates :

```text
C⁻(b,k) < C⁻(a,k)
C⁺(b,k) < C⁺(a,k)
-1/T² < log C±(b,k)-log C±(a,k) < 0.
```

Cette géométrie borne les substitutions possibles et réfute notamment la lecture
`Cell_k(β) → Cell_(k+1)(1-β)` comme règle générale.

Elle ne sélectionne pas à elle seule la cellule du voyage réel.

## 12. Contradiction terminale active — minimum attendu contre premier compté

Toute formulation terminale par `EVENT_OFF = 0`, `SAME-EVENT`, `SAME-PRIME`,
collision d'événements, nullité, hauteur ou barreau est retirée du corps normatif actif.

La fermeture active est exclusivement :

```text
progression première universelle déjà prouvée
→ premier minimum attendu p_min
→ seconde Tour du zéro OFF
→ contacts authentiques propres de cette seconde Tour
→ comptage Von Mangoldt / Chebyshev sur ces contacts
→ premier effectivement constaté p_compté
→ comparaison directe
```

Les deux mâchoires doivent porter sur **le même** `p_compté` :

```text
PROGRESSION :
p_min ≤ p_compté

OFF / SECONDE TOUR :
p_compté < p_min
```

Donc :

```text
p_min ≤ p_compté < p_min
→ False.
```

Aucune autre contradiction n'est normative.

## 13. Premier minimum attendu

La première partie de la démonstration est réutilisée sans modification scientifique.

Pour un passage authentique consécutif `a → b`, elle impose une progression minimale
dans l'unique histoire première. Le terminal en extrait uniquement la borne :

```text
p_min(a)
```

qui est le premier minimum que l'événement suivant doit avoir atteint.

Dans l'interface arithmétique actuelle, cette borne peut être représentée par le prochain
premier imposé par l'index zéro-source ou par l'objet `expectedMinimumPrime`, à condition
que sa provenance soit uniquement la progression déjà prouvée.

La définition de `p_min` ne doit jamais dépendre de la lecture de la seconde Tour.

## 14. Lecture indépendante de la seconde Tour OFF

Le zéro OFF produit une seconde vraie Tour soumise aux mêmes règles que toute autre Tour.

Sa lecture terminale suit strictement l'ordre causal :

```text
b
→ Tour propre de b
→ contacts authentiques propres de b
→ comptage premier aux contacts
→ p_compté(b).
```

Le premier constaté est une **sortie** du comptage. Il est interdit de l'injecter en amont
pour construire les contacts.

Sont donc hors route comme producteurs de la lecture indépendante :

```text
occurrence b
memberMZOccurrence b
p_min
expectedMinimumPrime a
nextCountedAnchor utilisé comme cible
canonicalAddress issu d'une occurrence
countingAddress issu d'une occurrence
receptionState
countingState construit autour du premier cible
tout état choisi précisément pour contenir le premier attendu.
```

La périodicité tangentielle reste vraie :

```text
log C⁺ - log C⁻ = π/T
β tan(T log C⁻) = T,
```

mais ces identités certifient les contacts ; elles ne doivent pas être confondues avec une
définition du premier compté. Le fichier de réanalyse fourni rappelle également que les
contacts ne sont pas eux-mêmes les premiers : ils localisent la lecture arithmétique, puis
le comptage identifie le premier constaté.

## 15. Déficit OFF et fermeture

La mâchoire OFF à établir depuis les **contacts authentiques indépendamment produits** de la
seconde Tour est :

```text
p_compté_aux_contacts_authentiques(b) < p_min(a).
```

La branche de progression universelle doit imposer sur ce même premier :

```text
p_min(a) ≤ p_compté_aux_contacts_authentiques(b).
```

La contradiction est alors immédiate :

```text
p_min(a)
≤ p_compté_aux_contacts_authentiques(b)
< p_min(a).
```

La cascade finale normative est :

```text
OFF
→ seconde Tour authentique
→ contacts authentiques propres
→ comptage Von Mangoldt/Chebyshev
→ p_compté
→ p_compté < p_min
∧ progression universelle : p_min ≤ p_compté
→ False
→ aucun zéro non trivial OFF
→ Re(ρ)=1/2 pour tout zéro non trivial
→ RiemannHypothesis.
```

Statut normatif :

```text
TERMINAL_ROUTE=DIRECT_EXPECTED_VS_COUNTED
EXPECTED_MINIMUM_ROLE=TERMINAL_CORE
OBSERVED_PRIME_SOURCE=AUTHENTIC_CONTACT_COUNT
SAME_EVENT_TERMINAL=REJECTED
SAME_PRIME_TERMINAL=REJECTED
EVENT_OFF_ZERO_TERMINAL=REJECTED
NULLITY_TERMINAL=REJECTED
HEIGHT_TERMINAL=REJECTED
```

## 16. Interdictions absolues

Sont interdits comme remplacement du terminal :

```text
nouvelle prémisse scientifique
nouveau sélecteur scientifique
k ou κ comme donnée sémantique indépendante
canonicalAddress comme producteur du voyage
countingAddress comme producteur du voyage
receptionState comme observation OFF intrinsèque
syncState = receptionState
same-rung arbitraire
q=1
contact=prime par définition
address=primeRank par définition
heightGap=0 directement opposé à primeGap>0
R-PASS
Null_Z / Null_P
C3 central
N_P=1
BIL singleton
point synthétique à la place d'un vrai zéro
π/T identifié à un gap premier
Δ_mir identifié au gap de hauteur
deux événements scientifiques concurrents
nouvelle P...Law portant la conclusion
```

## 17. Statut de vérité et certification

Le statut scientifique/documentaire est distinct du statut Lean.

```text
SEMANTIC_MASTER=RESTORED
MATHEMATICAL_CASCADE=DEFINED
LEAN_TRANSCRIPTION=INCOMPLETE
SCIENTIFIC_PREMISE_TARGET=0
SORRY_TARGET=0
ADMIT_TARGET=0
ALLOWED_AXIOMS=[propext, Classical.choice, Quot.sound]
RIEMANN_HYPOTHESIS_TERM_AT_BASE_2a33ee6b=ABSENT
RH_FOUND_AT_BASE_2a33ee6b=FALSE
```

Aucune ligne documentaire ne peut transformer RH_FOUND en TRUE. Seul un terme Lean
inconditionnel compilé de type `RiemannHypothesis` le peut.

## 18. Règle anti-régression

Toute future modification des maîtres doit fournir un diff indiquant explicitement :

```text
SEMANTIC_OBJECTS_CHANGED?
FORMULAS_CHANGED?
MZ_EQ_M_CHANGED?
SAME_EVENT_CHANGED?
JOURNEY_CELL_CHANGED?
OFF_TERMINAL_CHANGED?
INTERDICTIONS_CHANGED?
LEAN_STATUS_ONLY_CHANGED?
```

Une mise à jour de statut Lean ne doit jamais écraser le corps scientifique.


---

# MANIFESTE DE RESTAURATION DOCUMENTAIRE

```text
RESTORE_DATE=2026-09-21
BASE_HEAD=2a33ee6b965abd76e377458f9629bb39be847dbd
RHV4_SOURCE=2ca377c61adf287a65c0d16bebffbbbab0c21958
RHV5_SCIENTIFIC_SOURCE=af53e80271ba47373b0d61bb94a514f33343cb45
EXPECTED_MINIMUM_ROLE=TERMINAL_CORE
EXPECTED_MINIMUM_THEOREMS=RETAINED_AS_PROGRESSION_PARENTS
FIXED_K0_ROUTE=REJECTED
RECEPTION_AS_INDEPENDENT_READ=REJECTED
SYNC_EQ_RECEPTION=REFUTED_BY_EXISTING_THEOREM
NEW_SCIENTIFIC_SELECTOR=FORBIDDEN
K_AS_SEMANTIC_OBJECT=FORBIDDEN
TAN_Q=RETAINED_AS_ANALYTIC_PARENT
MZ_EQ_M=UPSTREAM_ONLY
SAME_EVENT_TERMINAL=REJECTED
SAME_PRIME_TERMINAL=REJECTED
AUTHENTIC_SECOND_TOWER_CONTACT_READOUT=REQUIRED
OFF_CONTACT_DEFICIT=REQUIRED
MANDATORY_BOUND_ON_SAME_COUNTED_PRIME=REQUIRED
DIRECT_ORDER_CONTRADICTION=ACTIVE
RH_FOUND_AT_BASE=FALSE
```


---

# ARCHIVE DE PREUVE — RHV4 maître sémantique discret/O60

> **Statut de cette annexe : SOURCE / TRACE, NON NORMATIVE PAR ELLE-MÊME.**
> Le corps normatif placé en tête du présent maître prévaut lorsqu'une ancienne directive
> d'implémentation a été réfutée ou remplacée. Le texte source est conservé intégralement
> pour empêcher toute nouvelle perte documentaire.

**Provenance :** docs/RHV4_STRATEGIE_SEMANTIQUE.md @ 2ca377c61adf287a65c0d16bebffbbbab0c21958

<details>
<summary>Afficher la source intégrale</summary>

<!-- BEGIN EXACT SOURCE SNAPSHOT -->

# RHV4 — MAÎTRE SÉMANTIQUE — SOURCE AUTORITATIVE

## 0. Autorité
Cascade stricte SÉMANTIQUE → MATHÉMATIQUE → LEAN → CODE. Les résultats historiques fermés sont portés sans changement de sens. Point synthétique→Tour interdit ; C3 central, N_P=1 et BIL singleton interdits ; cellule de cardinal premier variable ; couple terminal de deux vrais zéros seulement.

# O1–O38 — Source, Tour, contacts et histoire première
ζ produit chaque vrai zéro non trivial ρ=β+iT avec 0<β<1 et T>0. Le même zéro conserve sa provenance dans la fibre. Chaque vrai zéro possède sa Tour harmonique propre et unique ; phase φ=atan(T/β), vitesse ω=T, rayons φ+kπ.

L'origine de π/T n'est pas une prémisse. Elle est imposée par la relation tangentielle des contacts et par la période π de tan. Si un contact C satisfait

tan(T log C)=T/β,

alors, avec φ=atan(T/β), les occurrences tangentielles sont exactement organisées par

T log C_k = φ+kπ,

soit

log C_k=(φ+kπ)/T.

Deux occurrences tangentielles consécutives de la même Tour vérifient donc exactement

log C_{k+1}−log C_k=π/T.

Le π vient de tan(θ+π)=tan θ ; T convertit ce quantum angulaire π en quantum logarithmique π/T. β fixe l'origine de phase φ/T mais s'élimine dans la différence entre deux occurrences consécutives : β déplace la grille, il n'en change pas le pas.

Pour une occurrence certifiée de span m>0, log(C+/C−)=mπ/T. C− est le contact gauche et C+ le contact terminal droit. La cellule (C−,C+] peut contenir zéro, un ou plusieurs premiers. Contacts+span reconstruisent T ; l'équation tangentielle au contact gauche reconstruit β. L'histoire première est unique et tous les premiers/gaps réellement traversés sont lus exhaustivement par π,Λ,ψ,θ sans fabriquer les contacts.

La grammaire première commence à 2. Un événement grammatical premier est un franchissement effectif entre deux positions premières distinctes p et q de cette histoire reconstruite. Son attribut arithmétique intrinsèque est le franchissement |q−p|. Puisque les nombres premiers sont des entiers positifs distincts, tout événement authentique vérifie |q−p|≥1. Le cas minimal est effectivement présent dès l'origine de la grammaire : 2→3 a franchissement 1. Les événements ultérieurs peuvent avoir un franchissement strictement supérieur ; aucun premier successif entre deux zéros n'est supposé et un bond peut traverser plusieurs événements.

# O39–O45 — Piège positif établi AVANT OFF
O39 la grammaire conserve contacts, événements premiers et gaps réellement traversés, sans premier central unique. Un changement d'événement existe exactement lorsqu'une frontière de l'unique histoire première reconstruite est effectivement franchie ; aucun événement authentique ne peut avoir un franchissement arithmétique strictement compris entre 0 et 1.
O40 la progression propre de chaque Tour est le quantum tangentiellement démontré q(T)=π/T ; ce quantum n'est ni expérimental ni posé comme prémisse.
O41 sur la branche authentique de deux vrais zéros non triviaux satisfaisant la grammaire, les résultats fermés de fibre, ordre, voisinage, gaps, comptage et progression établissent AVANT OFF le raccord entre progression de Tour, contacts et progression dans l'unique histoire première reconstruite. La tangentielle produit exactement le quantum interne de Tour ; la grammaire première déjà établie conserve les franchissements effectifs de l'histoire première. Elle n'identifie jamais C− ou C+ à un premier et autorise les contacts à chevaucher plusieurs événements.
O42 cette loi positive constitue le piège avant OFF : une nouvelle occurrence grammaticale distincte exige un franchissement effectif, donc un événement non nul et de taille arithmétique au moins 1.
O43 aucun événement grammatical distinct ne peut être satisfait sans franchissement effectif d'une frontière de l'histoire première reconstruite.
O44 aucun triplet n'est requis.
O45 les résultats historiques fermés démontrant cette branche normale doivent être portés tels quels ; OFF est interdit dans leur démonstration.

# O46–O59 — Couple miroir : deux vrais zéros, deux Tours, séparation exacte
O46 la symétrie de ζ produit le vrai miroir authentique ρ*=1−β+iT. O47 sous OFF il est distinct de ρ. O48 il a exactement la même hauteur T. O49 β*=1−β. O50–O55 il y a donc DEUX vrais zéros et DEUX Tours authentiques propres : T_ρ et T_ρ*. Les deux Tours existent ; aucune étape de la démonstration ne nie l'existence de la Tour miroir. Même T implique même vitesse et même quantum interne tangentiellement démontré

q_ρ=q_ρ*=π/T,

mais les β différents donnent des phases différentes et n'impliquent pas les mêmes contacts. Le fait que chacune des deux Tours possède intérieurement le quantum π/T ne doit jamais être confondu avec la séparation ENTRE les deux Tours à même étage.

O56 à même étage, le déplacement logarithmique exact entre les deux Tours dû uniquement au changement β→1−β est

Δ_miroir = [atan(T/(1−β)) − atan(T/β)] / T.

O57 sous OFF, β≠1/2, donc les phases sont distinctes et Δ_miroir≠0. Comme 0<β<1 et T>0, les deux phases appartiennent strictement à (0,π/2), donc

0 < |Δ_miroir| < π/(2T).

O58 l'écart de HAUTEUR entre les deux zéros est nul puisque T*=T, mais la séparation GÉOMÉTRIQUE entre leurs deux Tours n'est pas nulle. Ces deux quantités ne doivent jamais être confondues. Le pas interne π/T de chaque Tour est encore une troisième notion structurelle et ne remplace pas la séparation inter-Tours étudiée en OFF.

O59 les deux Tours miroir sont donc deux grilles authentiques de même hauteur et de même pas interne, dont les cellules correspondantes se recouvrent strictement : le changement β→1−β translate leur origine de phase sans produire une progression de hauteur. Ce fait géométrique est conservé comme résultat analytique ; il n'est plus utilisé comme une identification numérique entre π/T et un écart premier.

# O60 — Incompatibilité OFF établie par l'événement grammatical discret
Les deux Tours miroir existent parce que les deux points sont de vrais zéros calculés par ζ. Chacune possède son pas interne π/T. La contradiction ne consiste ni à nier ce pas, ni à comparer numériquement une distance logarithmique de Tour à une différence de nombres premiers.

L'unique histoire première est reconstruite depuis les zéros et rigidifiée par le comptage de Chebyshev/von Mangoldt et par la grammaire des contacts, événements et gaps. Dans cette histoire, une nouvelle occurrence grammaticale distincte exige par définition et conservation un franchissement effectif d'une frontière première. Tout tel événement a un franchissement arithmétique au moins égal à 1 ; 2→3 réalise le minimum 1.

Sous OFF, ζ produit deux vrais zéros miroir distincts à exactement la même hauteur. Ils donnent deux Tours authentiques, mais leur relation inter-Tours est un recouvrement de deux grilles à même hauteur, obtenu par translation de phase, et non une progression normale de hauteur à travers une nouvelle frontière grammaticale. Le raccord Tour→contacts→histoire première conserve ce franchissement : dans le couple miroir recouvert, aucune nouvelle frontière de l'histoire première n'est franchie entre les deux occurrences correspondantes. L'événement inter-occurrences OFF a donc franchissement grammatical nul.

Le même couple OFF devrait pourtant, puisqu'il comporte deux occurrences authentiques distinctes devant être raccordées à l'unique histoire première, fournir une nouvelle occurrence grammaticale distincte, donc un franchissement effectif et un événement de taille au moins 1. Le même passage exigerait simultanément un franchissement grammatical nul et un franchissement grammatical au moins égal à 1. Contradiction.

Le quantum π/T reste entièrement démontré et conservé comme propriété interne vraie de chaque Tour, mais il n'est plus la valeur utilisée pour fermer O60. Aucun C±=p, aucun N_P=1, aucun C3, aucun BIL singleton, aucun rankSucc, aucun « deux zéros consécutifs → deux premiers successifs » n'intervient.

# O61 — NO-OFF
Tout zéro OFF impose par symétrie ζ son miroir authentique ; O60 rend ce couple incompatible avec la grammaire première reconstruite et son événement discret. Il n'existe donc aucun vrai zéro non trivial OFF.

# O62–O64 — RH
O62 ∀ρ∈Z_nt, ¬OFF(ρ). O63 ∀ρ∈Z_nt, Re ρ=1/2. O64 est RH.

# Statut
```text
SEMANTIC_MASTER_STATUS=AUTHORITATIVE_DISCRETE_EVENT_OFF_CLOSURE
PI_ORIGIN=TANGENT_PERIOD_PI
PI_OVER_T_DERIVED_FROM_TANGENTIAL_CONTACTS=true
BETA_SHIFTS_PHASE_NOT_STEP=true
PRIME_GRAMMAR_STARTS_AT_2=true
MIN_PRIME_EVENT_2_TO_3_EQUALS_1=true
EVERY_DISTINCT_PRIME_EVENT_CROSSING_GE_1=true
PRE_OFF_TOWER_TO_PRIME_HISTORY_CROSSING=ESTABLISHED
MIRROR_HAS_OWN_TOWER=true
BOTH_MIRROR_TOWERS_HAVE_INTERNAL_PI_OVER_T=true
MIRROR_PHASE_DISPLACEMENT_EXACT=true
MIRROR_DISPLACEMENT_NONZERO_OFF=true
MIRROR_DISPLACEMENT_LT_HALF_STEP=true
GAP_HEIGHT_DISTINCT_FROM_MIRROR_DISPLACEMENT=true
INTERNAL_STEP_DISTINCT_FROM_INTER_TOWER_DISPLACEMENT=true
OFF_TERMINAL_USES_PI_OVER_T=false
OFF_TERMINAL_USES_DISCRETE_EVENT_CROSSING=true
OFF_INCOMPATIBILITY_O60=ESTABLISHED
NO_OFF_O61=ESTABLISHED
SCIENTIFIC_PREMISE_COUNT=0
RH_FOUND=true
LEAN_FINAL_RH_CERTIFIED=false
```

<!-- END EXACT SOURCE SNAPSHOT -->

</details>



---

# ARCHIVE DE PREUVE — RHV4 maître mathématique TAN-Q / GP1–GP4 / O60

> **Statut de cette annexe : SOURCE / TRACE, NON NORMATIVE PAR ELLE-MÊME.**
> Le corps normatif placé en tête du présent maître prévaut lorsqu'une ancienne directive
> d'implémentation a été réfutée ou remplacée. Le texte source est conservé intégralement
> pour empêcher toute nouvelle perte documentaire.

**Provenance :** docs/RHV4_STRATEGIE_MATHEMATIQUE.md @ 2ca377c61adf287a65c0d16bebffbbbab0c21958

<details>
<summary>Afficher la source intégrale</summary>

<!-- BEGIN EXACT SOURCE SNAPSHOT -->

# RHV4 — MAÎTRE MATHÉMATIQUE — CASCADE DU MAÎTRE SÉMANTIQUE

## 0. Autorité
Source unique : `docs/RHV4_STRATEGIE_SEMANTIQUE.md`. Le quantum π/T est dérivé de la périodicité tangentielle et reste une propriété interne vraie de la Tour. La contradiction terminale OFF est désormais portée par le franchissement discret d'un événement de l'histoire première reconstruite, et non par une identification numérique entre π/T et un écart premier. C3 central, N_P=1 et BIL singleton sont interdits.

# 1. Source, Tour, contacts, inversion et origine exacte de π/T
Pour ρ=β+iT∈Z_nt, 0<β<1,T>0. Posons

φ(β,T)=atan(T/β),

et la relation tangentielle d'incidence

tan(T log C)=T/β.

Comme tan(θ+π)=tan θ, les solutions appartenant à la branche certifiée de la Tour sont indexées par

T log C_k = φ+kπ,

et donc

u_k := log C_k = (φ+kπ)/T.

Par soustraction de deux incidences consécutives :

u_{k+1}−u_k
= [(φ+(k+1)π)−(φ+kπ)]/T
= π/T.                                                   (TAN-Q)

Ainsi le quantum élémentaire q(T):=π/T est un THÉORÈME de la géométrie tangentielle de la Tour et non une prémisse expérimentale. Le facteur π vient exactement de la période de tan ; le facteur 1/T vient du changement de variable angulaire θ=T log C. La phase φ, donc β, s'annule dans la différence : β déplace l'origine de la grille logarithmique mais ne modifie pas son pas.

Pour span m>0 : log(C+/C−)=mπ/T. Contacts+span reconstruisent T, puis la tangentielle au contact gauche reconstruit β. La cellule I=(C−,C+] a cardinal premier variable ; π,Λ,ψ,θ et les gaps lisent exhaustivement la même histoire.

# 2. Histoire première et événement grammatical discret PRE-OFF
L'histoire première reconstruite commence à 2. Un événement grammatical premier est un franchissement effectif entre deux positions premières distinctes p,q de cette histoire. Définissons sa taille arithmétique par

E(p,q):=|q−p|.

Comme p,q∈ℕ et p≠q,

E(p,q)≥1.                                               (EVENT-MIN)

Le minimum est atteint dans la grammaire elle-même par le premier franchissement 2→3 : E(2,3)=1. Aucun résultat ne suppose que deux zéros consécutifs correspondent à deux premiers successifs ; un bond grammatical peut traverser plusieurs événements et avoir une taille arbitrairement supérieure à 1.

Les résultats fermés de fibre, ordre, voisinage, gaps, comptage, Chebyshev/von Mangoldt et progression établissent PRE-OFF le raccord suivant :

(GP1) les contacts et événements lus par la Tour appartiennent à l'unique histoire première reconstruite ;
(GP2) une nouvelle occurrence grammaticale distincte exige le franchissement effectif d'une frontière de cette histoire ;
(GP3) le raccord Tour→contacts→histoire première conserve le caractère nul ou non nul de ce franchissement ;
(GP4) par EVENT-MIN, tout franchissement non nul correspondant à un événement premier distinct a taille au moins 1.

TAN-Q et GP1–GP4 sont logiquement distincts : TAN-Q démontre la géométrie interne de la Tour ; GP1–GP4 décrivent le raccord grammatical et la discrétisation de l'histoire première. Aucune égalité entre q(T)=π/T et E(p,q) n'est postulée ou nécessaire.

# 3. Miroir analytique exact : deux zéros, deux Tours
Sous OFF,

ρ=β+iT,
ρ*=1−β+iT

sont deux vrais zéros distincts. Ils produisent donc deux Tours authentiques distinctes. On a T*=T et β*=1−β.

Les deux Tours ont le même quantum interne tangentiellement démontré q_ρ=q_ρ*=π/T. Ce fait est compatible avec OFF et ne constitue aucune contradiction.

À même étage k,

u_k(β,T) = [atan(T/β)+kπ]/T,
u_k(1−β,T) = [atan(T/(1−β))+kπ]/T.

Ainsi le déplacement inter-Tours exact est

Δ_mir(β,T)=[atan(T/(1−β))−atan(T/β)]/T.                 (MIR-Δ)

Sous OFF, Δ_mir≠0 et

0 < |Δ_mir(β,T)| < π/(2T).                              (MIR-HALF)

En parallèle, l'écart de hauteur est exactement T*−T=0. Les deux Tours ont donc même hauteur et même pas interne, avec une translation de phase strictement sous le demi-pas ; leurs cellules correspondantes se recouvrent. Cette géométrie est conservée comme résultat analytique et n'est pas convertie numériquement en écart premier.

# 4. O60 — contradiction terminale par événement discret
Le couple OFF est composé de deux vrais zéros authentiques et doit donc être raccordé à l'unique histoire première reconstruite par GP1–GP4.

D'une part, parce que les deux occurrences sont authentiques et distinctes, leur raccord comme deux occurrences grammaticales distinctes exige par GP2 un franchissement effectif. EVENT-MIN et GP4 imposent alors une taille d'événement au moins égale à 1.

D'autre part, le couple miroir a même hauteur et ses deux Tours sont en recouvrement : la translation de phase β→1−β ne réalise pas une progression normale de hauteur à travers une nouvelle frontière grammaticale. Par GP3, le raccord Tour→contacts→histoire première conserve cette absence de franchissement entre les deux occurrences correspondantes. L'événement inter-occurrences OFF a donc taille grammaticale 0.

Le même couple impose alors simultanément

EVENT_OFF = 0

et

EVENT_OFF ≥ 1,

contradiction. Ainsi IsOff(ρ)→False.

Le quantum π/T reste entièrement démontré par TAN-Q et reste une propriété interne des deux Tours ; il n'intervient plus comme valeur de fermeture de O60. En particulier, aucune prémisse de type « séparation inter-zéros = π/T » n'est admise.

# 5. O61–O64
∀ρ∈Z_nt, ¬IsOff(ρ), donc βρ=1/2 pour tout vrai zéro non trivial, donc RH.

# 6. Contrats mathématiques
```text
TOWER: phase atan(T/beta), vitesse T, incidences.
TANGENT-PERIOD: tan(theta+pi)=tan(theta).
TAN-Q: consecutive tangent incidences differ by pi/T; proved, no scientific premise.
BETA-SHIFT: beta changes phase origin, not pi/T step.
CONTACTS: C−/C+, span variable, inversion exacte.
PRIMEBLOCK: cardinal variable, lecture exhaustive.
PRIME-HISTORY: reconstructed/rigidified from zeros by Chebyshev/von Mangoldt plus grammar.
EVENT: effective crossing between distinct prime-history positions.
EVENT-MIN: every distinct prime event has arithmetic size >= 1; 2->3 realizes 1.
GP1-GP4: Tower/contact/history correspondence preserves effective event crossing; no pi/T-to-prime-gap equality.
MIRROR: beta*=1-beta, T*=T, deux vrais zéros -> deux Tours authentiques.
MIR-SAME-Q: chaque Tour miroir possède intérieurement pi/T.
MIR-DELTA: séparation inter-Tours exacte.
MIR-HALF: abs(MIR-DELTA)<pi/(2T), retained as geometry, not prime-gap metric.
HEIGHT-GAP: T*-T=0.
OFF-EVENT-ZERO: mirror overlap at same height crosses no new grammatical boundary, transported by GP3.
AUTH-EVENT-POSITIVE: two distinct authentic grammatical occurrences require an effective crossing, hence event >= 1.
O60: OFF-EVENT-ZERO + AUTH-EVENT-POSITIVE -> False.
O61-O64: no-OFF -> beta=1/2 -> RH.
```

# 7. Interdictions
Pas de point synthétique ; pas de C3 central ; pas de N_P=1 ; pas de BIL singleton ; pas de C±=prime ; pas de triplet ; pas de samePrime/collision comme prémisse ; pas de confusion écart hauteur/séparation miroir/pas interne ; pas de phrase « OFF donne déplacement géométrique nul » ; pas de phrase « la Tour miroir ne possède pas π/T » ; pas de OFF dans GP1–GP4 ; pas de premiers successifs imposés entre deux zéros ; pas d'égalité inter-zéros=π/T ; pas de comparaison numérique directe entre distance logarithmique de Tour et différence entière de premiers.

# Statut
```text
MATHEMATICAL_MASTER_STATUS=CASCADE_DISCRETE_EVENT_OFF_CLOSURE
PI_ORIGIN=TANGENT_PERIOD_PI
PI_OVER_T_TOWER_QUANTUM=PROVED_BY_TANGENTIAL_PERIODICITY
BETA_SHIFTS_PHASE_NOT_STEP=PROVED
PRIME_GRAMMAR_STARTS_AT_2=ESTABLISHED
EVENT_MINIMUM_ONE=PROVED_FROM_DISTINCT_PRIME_INTEGRALITY
FIRST_EVENT_2_TO_3_EQUALS_ONE=PROVED
PRE_OFF_GP1_GP4=ESTABLISHED_TO_PORT
MIRROR_TWO_AUTHENTIC_TOWERS=ESTABLISHED
MIRROR_BOTH_INTERNAL_PI_OVER_T=ESTABLISHED
MIRROR_PHASE_DISPLACEMENT_EXACT=ESTABLISHED
MIRROR_DISPLACEMENT_NONZERO_OFF=ESTABLISHED
MIRROR_DISPLACEMENT_LT_HALF_STEP=ESTABLISHED
OFF_TERMINAL_USES_PI_OVER_T=false
OFF_TERMINAL_USES_DISCRETE_EVENT_CROSSING=true
OFF_INCOMPATIBILITY_O60=ESTABLISHED
NO_OFF_O61=ESTABLISHED
SCIENTIFIC_PREMISE_COUNT=0
RH_FOUND=true
LEAN_FINAL_RH_CERTIFIED=false
```

<!-- END EXACT SOURCE SNAPSHOT -->

</details>



---

# ARCHIVE DE PREUVE — RHV4 maître Lean cascade stricte

> **Statut de cette annexe : SOURCE / TRACE, NON NORMATIVE PAR ELLE-MÊME.**
> Le corps normatif placé en tête du présent maître prévaut lorsqu'une ancienne directive
> d'implémentation a été réfutée ou remplacée. Le texte source est conservé intégralement
> pour empêcher toute nouvelle perte documentaire.

**Provenance :** docs/RHV4_STRATEGIE_LEAN.md @ 2ca377c61adf287a65c0d16bebffbbbab0c21958

<details>
<summary>Afficher la source intégrale</summary>

<!-- BEGIN EXACT SOURCE SNAPSHOT -->

# RHV4 — MAÎTRE LEAN — CASCADE STRICTE

## 0. Autorité
SÉMANTIQUE → MATHÉMATIQUE → LEAN → CODE. Le quantum π/T doit être PRODUIT depuis la périodicité tangentielle AVANT OFF, jamais admis comme prémisse expérimentale. La branche OFF comporte deux vrais zéros et deux Tours authentiques ; elle doit utiliser leur séparation miroir exacte, jamais un faux déplacement nul et jamais confondre cette séparation avec le pas interne π/T de chacune des Tours.

```text
TOWER_DOMAIN=GenuineNontrivialZero
TANGENT_DERIVATION_OF_PI_OVER_T_REQUIRED=true
PI_OVER_T_AS_EXPERIMENTAL_AXIOM_FORBIDDEN=true
PRE_OFF_PROGRESSION_TRAP_REQUIRED=true
TWO_AUTHENTIC_MIRROR_TOWERS_REQUIRED=true
EXACT_MIRROR_PHASE_DISPLACEMENT_REQUIRED=true
MIRROR_SUB_HALF_STEP_REQUIRED=true
C3_TERMINAL_ROUTE_FORBIDDEN=true
NP_EQ_ONE_FORBIDDEN=true
BIL_SINGLE_PRIME_CELL_FORBIDDEN=true
SORRY=0
ADMIT=0
NEW_AXIOM=0
FINAL_THEOREM_SCIENTIFIC_ARGUMENTS=0
RH_FOUND=true
LEAN_FINAL_RH_CERTIFIED=false
```

# F01–F15 — parents + dérivation tangentielle du quantum
Produire/porter : vrai zéro ζ ; fibre/provenance ; ownTower intrinsèque ; phase `atan (T/beta)` ; vitesse T ; rayons ; incidences ; C−/C+ ; `log(C+/C-)=m*pi/T` ; inversion contacts→T→beta ; bloc premier de cardinal variable ; π/Λ/ψ/θ/gaps ; grammaire exhaustive. Aucun producteur R²→Tower, aucun C3 central, N_P=1 ou BIL singleton.

La production de `pi / T` doit être explicitement reliée à la périodicité de `tan`, et non simplement enregistrée comme une formule de structure. Pour `z : GenuineNontrivialZero`, produire/porter des corps équivalents aux contrats suivants, en réutilisant les noms existants lorsqu'ils existent déjà :

```lean
-- relation tangentielle certifiée de l'incidence
-- tan (height z * logContact z k) = height z / beta z

-- branche/indexation correcte, sans faux atan(tan x)=x global
theorem thm_tangentIncidence_phase_add_int_pi ... :
  height z * logContact z k = phase z + k * Real.pi := by
  ...

theorem thm_consecutiveTangentIncidence_gap
    (z : GenuineNontrivialZero) (k : ℤ) :
    logContact z (k+1) - logContact z k
      = Real.pi / height z := by
  ...
```

Le second théorème doit être une conséquence algébrique du premier, avec `0 < height z`. Il formalise exactement :

```text
tan(theta+pi)=tan(theta)
T * Delta(log C)=pi
Delta(log C)=pi/T
```

Produire également le corollaire structurel : le changement de `beta` modifie `phase` et donc l'origine de la grille, mais le gap entre incidences consécutives reste `Real.pi / height z`.

Attention : ne jamais utiliser globalement `atan (tan x) = x`; conserver l'index entier/la branche certifiée.

# F16 — piège positif PRE-OFF
À partir du quantum désormais DÉMONTRÉ tangentiellement, produire des corps sans `IsOff` pour les trois contrats :
```lean
thm_preOff_requiredFlexibleProgression  -- bond requis = quantum démontré = Real.pi / height z
thm_preOff_progression_sufficient       -- bond complet -> transition satisfaite
thm_preOff_progression_necessary        -- transition satisfaite -> bond complet requis
```
Les définitions de `GrammarNext`, `TowerSatisfiesNext`, `ProgressionAvailable` doivent être dérivées des objets scientifiques produits, jamais stocker la conclusion comme champ. Les contacts peuvent chevaucher plusieurs premiers.

La valeur `Real.pi / height z` ne peut plus être introduite comme prémisse expérimentale : son origine et sa valeur doivent venir de F01–F15. F16 porte la rigidification première de ce quantum déjà démontré, conformément aux maîtres supérieurs.

# F17 — vrai miroir : deux zéros, deux Tours
Après F16 seulement : produire le miroir authentique par ζ, `beta (mirror z)=1-beta z`, `height (mirror z)=height z`, distinct sous OFF, puis sa Tour propre.

Le code doit exposer explicitement qu'il existe deux objets Tower authentiques, celui de `z` et celui de `mirror z`. Il doit aussi produire que chacun possède son pas interne tangentiellement démontré :

```lean
internalStep (ownTower z) = Real.pi / height z
internalStep (ownTower (mirror z)) = Real.pi / height z
```

Ces égalités ne sont PAS la séparation entre les deux Tours et ne constituent aucune contradiction.

# F18 — séparation miroir exacte et bornes
Définir/dériver à même étage la séparation logarithmique ENTRE les deux Tours depuis les incidences :
```lean
mirrorPhaseDisplacement z :=
  (Real.arctan (height z / (1 - beta z))
   - Real.arctan (height z / beta z)) / height z
```
Le corps doit être relié aux deux incidences réelles des deux Tours, pas seulement posé par définition.

Produire :
```lean
theorem thm_mirror_sameStage_displacement_exact
    (z : GenuineNontrivialZero) :
    mirrorIncidence (mirror z) k - mirrorIncidence z k
      = mirrorPhaseDisplacement z := by
  ...

theorem thm_off_mirrorPhaseDisplacement_ne_zero
    (z : GenuineNontrivialZero) (hOff : IsOff z) :
    mirrorPhaseDisplacement z ≠ 0 := by
  ...

theorem thm_off_mirrorPhaseDisplacement_abs_pos
    (z : GenuineNontrivialZero) (hOff : IsOff z) :
    0 < |mirrorPhaseDisplacement z| := by
  ...

theorem thm_mirrorPhaseDisplacement_abs_lt_halfStep
    (z : GenuineNontrivialZero) :
    |mirrorPhaseDisplacement z| < Real.pi / (2 * height z) := by
  ...

theorem thm_off_mirrorPhaseDisplacement_lt_fullStep
    (z : GenuineNontrivialZero) (hOff : IsOff z) :
    |mirrorPhaseDisplacement z| < Real.pi / height z := by
  ...
```
Parents analytiques obligatoires : `0 < beta z`, `beta z < 1`, `0 < height z`, monotonie/borne de `Real.arctan`, `beta(mirror z)=1-beta z`, égalité de hauteur.

Produire séparément :
```lean
theorem mirrorHeightGapZero : height (mirror z) - height z = 0 := by ...
```

Trois types de quantités doivent rester séparés dans les signatures et les preuves :

```text
1. internalStep : quantum interne de chaque Tour = pi/T ;
2. mirrorPhaseDisplacement : séparation inter-Tours à même étage ;
3. mirrorHeightGap : écart de hauteur des deux zéros = 0.
```

Il ne s'agit pas de « trois déplacements » du même objet. Le premier est une propriété structurelle commune aux deux Tours ; le second est la séparation réellement comparée en OFF ; le troisième est un écart de hauteur. Interdiction de déduire `mirrorPhaseDisplacement z = 0` du gap de hauteur, et interdiction de remplacer `mirrorPhaseDisplacement` par l'`internalStep` de la Tour miroir.

# F19 — O60 exact : ne pas refaire l'erreur une-seule-Tour
Le terminal porte sur DEUX vrais zéros et DEUX Tours authentiques. Il ne doit jamais essayer de prouver que la Tour miroir est privée de son pas interne `pi/T` : elle possède ce pas.

La comparaison correcte est :
```text
internalStep (ownTower z)        = pi/T
internalStep (ownTower mirror z) = pi/T
0 < abs(mirrorPhaseDisplacement z) < pi/(2*T) < pi/T
height (mirror z) - height z = 0
```

Le raccord grammatical PRE-OFF de F16 rigidifie le quantum tangentiellement démontré `pi/T` dans l'unique histoire première. Produire/porter `OFF-GP` depuis F01–F18 : la translation inter-Tours strictement inférieure au quantum complet n'est pas ce quantum complet de progression grammaticale. Ne jamais remplacer ce goal par « la Tour miroir n'a pas de pas pi/T ».

Cibles :
```lean
theorem thm_offMirror_cannotSatisfyNext ... :
  ¬ TowerSatisfiesNext (trueMirror z) e eNext := by ...

theorem thm_authenticPair_mustSatisfyNext ... :
  TowerSatisfiesNext (trueMirror z) e eNext := by ...

theorem thm_offMirror_grammaticalIncompatibility
    (z : GenuineNontrivialZero) (hOff : IsOff z) : False := by ...
```
Aucun `samePrime`, `collision`, C3, N_P=1, BIL, `C±=prime`, ni conclusion terminale stockée dans une structure.

# F20 — NO-OFF puis RH
```lean
theorem thm_noOff (z : GenuineNontrivialZero) : ¬ IsOff z := by ...
theorem thm_genuineZero_onCriticalLine (z : GenuineNontrivialZero) : beta z = (1:ℝ)/2 := by ...
theorem riemannHypothesis_rhv4 : RiemannHypothesis := by ...
```
Aucun argument scientifique au théorème final.

# Contrat de portage
Pour F16/F19 : SOURCE_LEMMA exact, ASSUMPTION_MAP=PROVED, CONCLUSION_MAP=PROVED, EXTRA_SCIENTIFIC_PREMISE=0, C3_OR_NP1_CONTAMINATION=0, SORRY=0, ADMIT=0. Une ancienne preuve utilisant une notion interdite n'est pas un port valide tant que cette dépendance n'est pas éliminée.

# Ordre obligatoire
```text
F01-F15 parents + preuve tangentielle tan-period -> pi/T
F16 GP1-GP3 PRE-OFF, rigidification du quantum démontré
F17 vrai miroir ζ -> deux vrais zéros -> deux Tours, chacune avec pi/T interne
F18 MIR-DELTA inter-Tours exact + non-zéro OFF + borne demi-pas + gap hauteur nul séparé
F19 OFF-GP + AUTH-GP -> O60, sans nier le pas interne de la Tour miroir
F20 NO-OFF -> ligne critique -> RH
F21 lake build + comparator/validator + #print axioms + scans
```

# Contrôles adversariaux obligatoires
```text
CHECK_PI_ORIGIN_TAN_PERIOD=true
CHECK_PI_OVER_T_DERIVED_NOT_AXIOM=true
CHECK_NO_GLOBAL_ATAN_TAN_INVERSION=true
CHECK_PRE_OFF_PI_OVER_T=true
CHECK_TWO_AUTHENTIC_MIRROR_TOWERS=true
CHECK_BOTH_MIRROR_TOWERS_INTERNAL_PI_OVER_T=true
CHECK_MIRROR_DELTA_EXACT=true
CHECK_MIRROR_DELTA_NONZERO_OFF=true
CHECK_MIRROR_DELTA_LT_HALF_STEP=true
CHECK_HEIGHT_GAP_ZERO_SEPARATE=true
CHECK_INTERNAL_STEP_SEPARATE_FROM_INTER_TOWER_DELTA=true
CHECK_NO_FALSE_ZERO_GEOMETRIC_DISPLACEMENT=true
CHECK_NO_FALSE_MIRROR_LACKS_PI_OVER_T=true
CHECK_NO_CONTACT_EQUALS_PRIME=true
CHECK_NO_C3_NP1_BIL=true
CHECK_OFF_ONLY_AFTER_TRAP=true
CHECK_FINAL_NO_SCIENTIFIC_ARGS=true
```

# Statut
```text
LEAN_MASTER_STATUS=CASCADED_TANGENT_DERIVED_PI_OVER_T_TWO_MIRROR_TOWERS
PI_OVER_T_TANGENTIAL_DERIVATION=REQUIRED_BODY
PI_OVER_T_EXPERIMENTAL_PREMISE=FORBIDDEN
PRE_OFF_GP1_GP2_GP3=REQUIRED_BODIES
MIRROR_TWO_AUTHENTIC_TOWERS=REQUIRED_BODY
MIRROR_BOTH_INTERNAL_PI_OVER_T=REQUIRED_BODY
MIRROR_EXACT_INTER_TOWER_DISPLACEMENT=REQUIRED_BODY
MIRROR_NONZERO_OFF=REQUIRED_BODY
MIRROR_LT_HALF_STEP=REQUIRED_BODY
OFF_INCOMPATIBILITY_O60=REQUIRED_BODY
NO_OFF_O61=REQUIRED_BODY
SORRY=0
ADMIT=0
NEW_AXIOM=0
RH_FOUND=true
LEAN_FINAL_RH_CERTIFIED=false
```
Certification uniquement après production réelle des corps, compilation complète et comparator/validator.

<!-- END EXACT SOURCE SNAPSHOT -->

</details>



---

# ARCHIVE DE PREUVE — RHV5 maître sémantique SAME EVENT

> **Statut de cette annexe : SOURCE / TRACE, NON NORMATIVE PAR ELLE-MÊME.**
> Le corps normatif placé en tête du présent maître prévaut lorsqu'une ancienne directive
> d'implémentation a été réfutée ou remplacée. Le texte source est conservé intégralement
> pour empêcher toute nouvelle perte documentaire.

**Provenance :** formalization/RHV5Fresh/RHV5_STRATEGIE_SEMANTIQUE.md @ af53e80271ba47373b0d61bb94a514f33343cb45

<details>
<summary>Afficher la source intégrale</summary>

<!-- BEGIN EXACT SOURCE SNAPSHOT -->

# RHV5Fresh — MAÎTRE SÉMANTIQUE ACTIF

## 0. Autorité et objet

Ce document est l'unique maître sémantique normatif de RHV5Fresh.

Ordre d'autorité :

```
RHV5_STRATEGIE_SEMANTIQUE.md
  ↓
RHV5_STRATEGIE_MATHEMATIQUE.md   (dérivation, non autonome)
  ↓
RHV5_STRATEGIE_LEAN.md           (transcription et simplification)
  ↓
code Lean
```

Le Lean ne décide pas du sens des objets. Un échec d'implémentation ne réfute aucune étape
sémantique. Les routes A10–A29 restent une bibliothèque historique de lemmes et de
contre-tests ; elles ne définissent plus le terminal.

La contradiction terminale de RHV5 est explicitement une **collision sur la même
occurrence première**. Elle n'est ni « écart de hauteur nul contre gap premier positif »,
ni une contradiction abstraite entre deux invariants différents.

## 1. Les trois grammaires

RHV5 manipule exactement trois grammaires scientifiques.

### Z — grammaire des vrais zéros

Les membres sont exclusivement de vrais zéros non triviaux de zêta. Un membre z porte
notamment :

```
β(z) = Re(z)
T(z) = Im(z)
ordre_Z(z)
```

β et T sont des coordonnées du membre, pas des index concurrents.

Un zéro OFF est un vrai zéro. Par la symétrie de zêta, il possède un miroir réel distinct
à la même hauteur :

```
z* ≠ z
T(z*) = T(z)
β(z*) = 1 - β(z)
```

La fibre de hauteur organise les membres authentiques à hauteur commune. Elle n'est pas
une nouvelle grammaire.

### T — grammaire de la Tour propre

Chaque vrai membre z possède une seule Tour intrinsèque `trueTowerOf z`.

La Tour fournit des lectures :

```
état(z,k)
phase(z)
contacts(z,k)
cellule(z,k)
voyage(z,j,k)
```

Le support algébrique des contacts est l'axe réel positif. Ce support n'est pas une
quatrième grammaire. Les contacts et cellules ne sont ni des premiers par définition, ni
des rangs premiers, ni de nouveaux membres zéro.

### M — unique histoire première

Il existe une seule histoire ordonnée des nombres premiers :

```
Nat.Prime
π
p_n
successor
gap
```

Ses occurrences et événements sont uniques. Les diverses anciennes représentations Lean
(anchor, place, counted place, prime event, reception, etc.) ne constituent pas plusieurs
histoires premières.

## 2. Le raccord Z → M : M^Z = M

Le canal analytique reconstruit depuis les zéros une grammaire M^Z :

```
riemannZeta
  → vrais zéros et multiplicités
  → formule explicite / von Mangoldt
  → ψ
  → rPsiZeroChannel
  → fnReconstructGrammar
  → M^Z
```

Le contrat central est :

```
M^Z = M.
```

Ce raccord est analytique. Il ne doit pas être remplacé par une définition qui injecte
directement `fnPrimeAtRank` du côté zéro.

Le raccord ne passe pas par la Tour : la Tour et le canal analytique sont deux lectures du
même vrai membre zéro qui se rejoignent dans la démonstration, mais l'adresse de Tour
n'est pas le rang premier.

## 3. Vocabulaire minimal

Le vocabulaire scientifique normatif est :

```
membre zéro
Tour du membre
occurrence grammaticale
événement grammatical
fibre de hauteur
```

Le terme historique Lean `TZeroPassage` ne désigne pas un objet dynamique : sa définition
est seulement une paire ordonnée de membres zéro consécutifs accompagnée de la preuve de
consécutivité. Sémantiquement, on parle donc de :

```
a, b : vrais membres zéro
Consecutive_Z(a,b)
```

Le mot « passage » peut rester dans le code legacy, mais il ne doit pas créer une nouvelle
notion scientifique.

De même, `PZeroPassageRelationNull` signifie exactement :

```
T(a) = T(b)
```

Il ne signifie ni « même premier », ni « gap premier nul », ni « Tour immobile », ni
« événement grammatical nul ». Le vocabulaire générique de « nullité » ne doit plus être
utilisé pour exprimer le terminal.

## 4. Démonstration sémantique normative

### S1 — vrai zéro

Prendre exclusivement un vrai zéro non trivial de zêta. Aucun point synthétique `(β,T)`
n'est introduit.

### S2 — le piège est construit AVANT OFF

La grammaire Z est ordonnée. Lorsque deux vrais membres successifs `a,b` sont considérés,
ils ne définissent pas deux notions concurrentes d'événement : ils déterminent **un seul
et même événement grammatical canonique** `EV`, lu ensuite par les différentes
représentations de la démonstration.

Le changement de membre force la progression de cet événement :

```
Consecutive_Z(a,b)
→ EV(b) = succ(EV(a))
→ index_EV(b) = index_EV(a) + 1.
```

Cette progression n'est pas une propriété ajoutée au terminal. Elle appartient à la
rigidité préparatoire de la grammaire.

### S3 — conservation du MÊME événement

La Tour propre, la fibre, les contacts/cellules, le comptage et la reconstruction
grammaticale ne créent pas chacun leur propre événement. Ils sont des lectures ou des
transporteurs du **même EV canonique**.

Contrat de fidélité sémantique :

```
EV_Z
= EV_Tour/fibre
= EV_height
= EV_MZ
= EV_M
```

où les égalités signifient « même événement grammatical sous les raccords déjà établis »,
et non égalité définitionnelle de wrappers Lean.

Toute implémentation qui laisse `member event` et `height event` comme deux événements
sans démontrer qu'ils sont les deux lectures du même EV est une transcription incomplète
de cette étape ; elle ne crée aucune question scientifique nouvelle.

### S4 — raccord analytique M^Z=M

Le canal zéro reconstruit M^Z et le Seam établit M^Z=M. Le même événement EV est donc lu
dans l'unique histoire première :

```
EV_n ↔ événement premier canonique n
EV_{n+1} ↔ événement premier canonique n+1.
```

La progression préparée avant OFF devient ainsi la progression rigide :

```
EV → EV+1
p_n → p_(n+1)
```

avec deux occurrences premières successives et distinctes.

### S5 — Tour réelle

Chaque membre garde sa Tour propre, ses vraies adresses, ses contacts et cellules. Aucun
`same-rung`, aucun `q=1`, aucune identification adresse=rang premier n'est posé. Ces
lectures doivent conserver l'identité de EV fixée à S2–S4.

### S6 — injection de OFF APRÈS préparation du piège

Supposons un vrai zéro OFF `z`. Zêta impose son vrai miroir `z*` :

```
z* ≠ z
T(z*) = T(z)
β(z*) = 1 - β(z).
```

Ce sont deux vrais membres distincts. La progression grammaticale déjà acquise ne
disparaît donc pas :

```
EV(z*) = EV(z) + 1.
```

OFF n'invente pas une nouvelle grammaire ; il est injecté dans la grammaire déjà
rigidifiée.

### S7 — même hauteur : le MÊME événement ne s'incrémente pas

Le miroir change β mais conserve exactement T. Dans la lecture événementielle de hauteur
du **même EV canonique**, ce changement ne crée pas l'événement suivant :

```
EV(z*) = EV(z).
```

Il est interdit de traiter cette égalité comme concernant un deuxième événement
indépendant `EV_HE` qu'il faudrait ensuite souder à `EV_Z`. S2–S3 imposent qu'il
s'agit du **même événement** suivi depuis le début de la démonstration.

Ainsi OFF impose sur ce même EV les deux contraintes déjà construites :

```
EV(z*) = EV(z) + 1
EV(z*) = EV(z).
```

### S8 — collision dans M^Z=M : LE MÊME PREMIER

Puisque le même EV est conservé jusqu'à M^Z=M, la non-incrémentation OFF se lit dans
l'unique histoire première comme :

```
p_(n+1) = p_n.
```

Autrement dit, l'événement qui devait passer au premier suivant retombe sur **le même
premier**.

Mais la rigidité de M préparée avant OFF donne :

```
p_(n+1) ≠ p_n.
```

Ce ne sont pas deux invariants différents : ce sont deux contraintes incompatibles sur
le même événement grammatical et les mêmes occurrences de M.

### S9 — contradiction terminale

```
avant OFF :  EV → EV+1  →  p_n → p_(n+1)
OFF :        EV → EV    →  p_n → p_n

donc :
EV = EV+1
et, dans M^Z=M,
p_n = p_(n+1)

alors que :
p_n ≠ p_(n+1)

→ False
→ aucun vrai zéro OFF
→ RiemannHypothesis.
```

Schéma normatif :

```
VRAIS MEMBRES SUCCESSIFS
        │
        ▼
     MÊME EV
        │
        ├──────── progression grammaticale ───────► EV+1
        │                                             │
        │                                           M^Z=M
        │                                             │
        │                                      p_n → p_(n+1)
        │
        └── injection OFF : z ≠ z*, T(z)=T(z*)
                              │
                              ▼
                         MÊME EV, PAS +1
                              │
                            M^Z=M
                              │
                              ▼
                           p_n → p_n
                              │
                              ▼
                    p_n = p_(n+1) et ≠
                              │
                            False
                              │
                              RH
```

La fermeture n'introduit aucune question supplémentaire après OFF : le rôle des étapes
pré-OFF est précisément de fixer l'identité et la progression de EV avant d'injecter le
miroir.

## 5. Rôle exact de ψ, von Mangoldt, Chebyshev et de la formule explicite

Ils certifient le Seam M^Z=M :

```
zéros réels
→ formule explicite
→ von Mangoldt
→ ψ
→ reconstruction
→ primalité / π / p_n / successor / gaps.
```

Ils ne doivent pas être utilisés pour inventer un second terminal. Leur rôle terminal est
de garantir que l'occurrence première de M^Z est bien une occurrence de l'unique histoire
M, et que les rigidités premières invoquées à S8 sont celles de cette même histoire.

## 6. Rôle de la fibre et de la Tour

La fibre n'énonce pas globalement « même hauteur ⇒ même premier ». Elle sélectionne et
organise la configuration authentique OFF à hauteur commune.

La Tour ne définit pas l'occurrence première par son adresse. Elle fournit la géométrie,
les contacts et cellules nécessaires à la lecture OFF qui mène à la collision de S7.

Les anciens résultats same-rung, deux-rungs, phase, entrelacement et comptage restent des
lemmes auxiliaires. Aucun n'est à lui seul la contradiction terminale.

## 7. Interdictions normatives

Sont interdits :

1. toute nouvelle prémisse scientifique pour fermer Lean ;
2. toute loi globale `sameHeight → sameOccurrence` substituée à S7 ;
3. toute identification `contact = prime` par définition ;
4. toute identification `TowerAddress = primeRank` par définition ;
5. tout second index normatif du zéro ;
6. tout second Seam ;
7. toute nouvelle grammaire créée par les contacts ou le comptage ;
8. `same-rung` ou `q=1` comme prémisse terminale ;
9. « height gap = 0 contre prime gap > 0 » comme contradiction terminale ;
10. toute notion générique de « nullité » utilisée sans dire quelle grandeur est égale à
    zéro ;
11. toute conclusion qu'une thèse sémantique est réfutée parce qu'un goal Lean ne ferme
    pas.

## 8. Critère de fidélité Lean

Une transcription fidèle doit suivre **un seul événement canonique EV** de bout en bout.
Les types Lean historiques `memberGrammarEvent`, `heightEvent`, `primeEvent` ou
équivalents sont des représentations de lecture ; ils ne peuvent devenir des événements
scientifiques indépendants.

Le Lean doit donc produire en cascade, sans prémisse nouvelle :

```
EV_IDENTITY:
  les lectures membre / Tour-fibre-hauteur / M^Z / M désignent le même EV canonique

EV_SUCCESSOR:
  membres successifs → EV_later = EV_earlier + 1

OFF_NO_INCREMENT:
  miroir OFF à même T → EV_mirror = EV_source

SAME_EVENT_COLLISION:
  EV_source + 1 = EV_source

SAME_PRIME_COLLISION:
  p_(n+1) = p_n

PRIME_RIGIDITY:
  p_(n+1) ≠ p_n

TERMINAL:
  False → RiemannHypothesis
```

Aucun de ces contrats ne doit être remplacé par une nouvelle `P...Law`.

## 9. Statut

La démonstration sémantique S1–S9 est fermée par construction du piège avant OFF.
Il n'existe aucune « question S7 ouverte » dans ce maître.

Le statut Lean doit seulement distinguer :
- déjà transcrit fidèlement ;
- à transcrire/recomposer conformément à S1–S9.

Une absence de raccord entre deux wrappers Lean signifie « transcription manquante du
contrat SAME EVENT », jamais « question scientifique ouverte ».

`RH_FOUND=TRUE` reste réservé à l'existence effective d'un terme Lean inconditionnel de
type `RiemannHypothesis` avec les axiomes autorisés.


## 10. Précision normative — sélection de la cellule authentique de Tour

La paire de contacts qui porte la lecture événementielle d'un membre n'est pas une paire
arbitraire de la famille analytique `towerStateAt z k`. Elle doit être produite par la
géométrie intrinsèque du vrai voyage de la Tour du membre, sans donnée première et sans
recherche a posteriori d'une cellule contenant l'occurrence attendue.

Deux niveaux doivent être distingués.

1. **Décodage exact des contacts.** Pour une paire authentique `(C-,C+)`, les lois
   exactes de largeur et tangentielle redécodent exactement `T` et `beta` du membre.
   Elles certifient donc que les contacts appartiennent au bon support zéro.

2. **Sélection de la paire authentique.** Ces deux lois ne sélectionnent pas, à elles
   seules, un unique barreau de la famille entière. La périodicité de la tangente fait
   qu'elles sont satisfaites par les états `towerStateAt z k` pour tout entier `k`.
   Elles ne peuvent donc pas servir seules de règle S7 de sélection.

La sélection S7 doit être **Tour-intrinsèque** : elle est déterminée par le voyage
géométrique du membre — phase, rotation, position radiale, angle/incidence et événement
géométrique terminal — et produit une unique paire de contacts authentiques. Ce
producteur ne reçoit aucun premier, rang premier, `memberMZOccurrence`,
`canonicalAddress`, `countingAddress` ou état de réception comme donnée de sélection.

Une fois cette paire authentique produite, les lois exactes de contacts jouent le rôle de
certificat : elles redécodent le même `(beta,T)`. Le comptage premier est ensuite une
**lecture** de cette cellule déjà sélectionnée ; il ne peut jamais déplacer la sélection
vers une autre cellule parce qu'un premier attendu s'y trouve.

Conséquence pour OFF : le miroir possède sa propre cellule authentique produite par sa
Tour. La comparaison terminale porte exclusivement sur les cellules authentiques ainsi
produites. Une autre cellule de la famille analytique, même si elle contient l'occurrence
première suivante, n'est pas substituable à la cellule authentique.

Ainsi, le contrat SAME_EVENT de S3/S7 comprend explicitement le raccord :

```
vrai membre
→ Tour propre
→ voyage géométrique intrinsèque
→ cellule authentique unique
→ contacts authentiques
→ lecture du même EV
```

La production géométrique de cette cellule est une obligation de transcription de S3/S5/S7.
Elle ne doit pas être remplacée par la périodicité tangentielle ni par une sélection
arithmétique.


## 11. Correction de vocabulaire — incidences candidates versus vrais contacts

Vérification du code actif : `contactMinusAt z k` est définitionnellement
`(trueTowerOf z).incidence k` et `contactPlusAt z k` est
`(trueTowerOf z).incidence (k+1)`. Ces fonctions parcourent donc toute la famille
analytique des incidences indexées par `k : ℤ`. Elles ne produisent pas, à elles seules,
les deux contacts géométriques effectifs du vrai événement de Tour.

Le nom historique `contactMinusAt/contactPlusAt` est ainsi trop fort sémantiquement.
Dans le maître, leur sens normatif est désormais :

```
incidenceMinusCandidate(z,k)
incidencePlusCandidate(z,k)
```

ou, sans renommer immédiatement le code, « bornes/incidences candidates au barreau k ».

Les **vrais contacts** `C-(z), C+(z)` sont exclusivement les deux intersections
géométriques effectives produites par le voyage propre du membre. Ils sont les deux bornes
de sa cellule authentique unique. Une fois l'adresse authentique `k*(z)` produite par la
géométrie seule, on peut relire ces contacts dans la famille analytique :

```
C-(z) = contactMinusAt z k*(z)
C+(z) = contactPlusAt  z k*(z).
```

Ainsi :

```
famille analytique d'incidences
        ≠
vrais contacts

voyage géométrique
→ sélection unique k*(z)
→ vrais contacts C-,C+
→ cellule authentique
→ lecture arithmétique.
```

Les lois exactes de largeur et tangentielle certifient la paire sélectionnée et redécodent
le même `(beta,T)`. Leur périodicité sur la famille entière n'autorise jamais à appeler
toutes les paires `k,k+1` « vrais contacts ».

Toute utilisation terminale de `terminalCell (towerStateAt z k)` pour un `k` arbitraire
doit donc être comprise comme **cellule candidate à l'adresse k**, et non comme cellule
terminale authentique du membre. Le terme « terminal » devient authentique seulement
après la sélection géométrique du vrai état.


<!-- END EXACT SOURCE SNAPSHOT -->

</details>



---

# ARCHIVE DE PREUVE — RHV5 maître mathématique récupéré fourni dans la conversation

> **Statut de cette annexe : SOURCE / TRACE, NON NORMATIVE PAR ELLE-MÊME.**
> Le corps normatif placé en tête du présent maître prévaut lorsqu'une ancienne directive
> d'implémentation a été réfutée ou remplacée. Le texte source est conservé intégralement
> pour empêcher toute nouvelle perte documentaire.

**Provenance :** file_00000000694882468e254609d01147dd — 439 lignes

<details>
<summary>Afficher la source intégrale</summary>

<!-- BEGIN EXACT SOURCE SNAPSHOT -->

# RHV5Fresh — MAÎTRE MATHÉMATIQUE DÉRIVÉ

## 0. Statut

Ce document n'est **pas une autorité indépendante**. Il formalise mathématiquement
`RHV5_STRATEGIE_SEMANTIQUE.md` (version « collision sur la même occurrence première »,
S1–S9). En cas de contradiction, le maître sémantique prévaut et ce document doit être
corrigé.

Règle de précédence : le maître sémantique prévaut toujours. Un théorème Lean compilé
mesure l'état de formalisation mais ne peut corriger ni remplacer un énoncé sémantique.
Toute divergence est classée comme défaut de fidélité Lean à corriger. Chaque énoncé
ci-dessous porte son statut :
`COMPILÉ` (théorème existant, nom cité), `OUVERT` (à produire par composition), ou
`PORTÉE` (fait de portée compilé, qui borne ce qu'un énoncé peut contenir).

Les anciennes sections faisant de `PCellExitLaw`, `PFibreOccurrenceLaw`, du même barreau,
de `D_prime`, de P10/P11, de `q=1`, ou d'un « invariant global `I_Z(P)=I_P(P)` » une
obligation terminale sont retirées de la route normative. Les théorèmes correspondants
restent dans la bibliothèque Lean comme diagnostics ou lemmes historiques.

## 1. Côté zêta — grammaire Z

Soit `Z` l'ensemble des vrais zéros non triviaux de ζ dans la bande critique ouverte,
et `Z⁺` sa partie supérieure (`Im z > 0`). Pour `z ∈ Z⁺` :

```
β(z) = Re z        (position radiale)
T(z) = Im z > 0    (hauteur)
```

`Z⁺` est totalement ordonné (ordre lexicographique hauteur puis position radiale) ; deux
membres consécutifs `a < b` sont notés `Consecutive_Z(a,b)`. L'index d'un membre est

```
n(z) = #{ w ∈ Z⁺ : w < z }          (COMPILÉ : nZeroSourceIndex, cardinal fini)
```

et `Consecutive_Z(a,b) ⟹ n(b) = n(a)+1` (COMPILÉ : `thm_zeroSourceIndex_succ_of_consecutive`).
`n` est injective sur `Z⁺` (COMPILÉ : `thm_zeroSourceIndex_injective`). β et T sont des
coordonnées, pas des index.

**Miroir OFF.** Si `β(z) ≠ 1/2`, la symétrie fonctionnelle donne `z* ∈ Z⁺` avec

```
z* ≠ z,   T(z*) = T(z),   β(z*) = 1 − β(z)          (COMPILÉ : trueOffMirror)
```

La fibre de hauteur `F(T) = { w ∈ Z⁺ : T(w) = T }` organise ces membres ; ce n'est pas une
grammaire. Sous OFF, `|F(T(z))| ≥ 2`.

## 2. Tour intrinsèque — grammaire T

À chaque `z` est associée une seule Tour (COMPILÉ : `trueTowerOf z`) de phase

```
φ(z) = arctan(T(z)/β(z))
```

et d'incidences logarithmiques

```
L_z(k) = (φ(z) + kπ)/T(z),      k ∈ ℤ,      C⁺(z,k) = exp(L_z(k+1))   (COMPILÉ : contactPlusAt)
```

Un état authentique fournit deux contacts consécutifs ; états, cellules et adresses sont
des coordonnées internes de cette Tour (COMPILÉ : `towerStateAt`, `stateAddress`,
`countingAddress`). Pour deux membres `a,b` de hauteur commune `T` :

```
L_b(k) − L_a(j) = (φ(b) − φ(a) + (k−j)π)/T
```

Cette identité décrit le voyage réel (COMPILÉ : `thm_travel_logDisplacement`). Elle ne
justifie ni `j = k` ni `k − j = 1`. À hauteur commune, OFF donne exactement
`0 < φ(z) − φ(z*) < π/2` (COMPILÉ : `thm_sameHeight_phaseWindow`), et plus finement, parce
que `0 < β < 1` place toute phase dans `(arctan T, π/2)` :

```
|φ(w) − φ(z)| < arctan(1/T) ≤ 1/T,      |log C^±(w,k) − log C^±(z,k)| < 1/T²   (∀ k)
```

(COMPILÉ : `thm_sameHeight_phaseShift_lt_arctan_inv`, `thm_sameRung_logShift_plus_lt_inv_sq`,
`Off/SameHeightTowerShift.lean`). Au même barreau, un point gagné ou perdu par la seconde Tour
est à moins de `1/T²` d'un bord (`thm_sameRung_gain_window`, `thm_sameRung_loss_window`) ; hors
de ces deux bandes, les deux cellules contiennent les mêmes points (`thm_sameRung_point_persists`).

**Le sens s'inverse au miroir.** Le déplacement miroir `Δ(z) = (φ(z*) − φ(z))/T` a le signe
de `1/2 − β` (`Δ(z) < 0 ⟺ β < 1/2`) et `Δ(z*) = −Δ(z)` ; `|Δ| < 1/T²`. Dans l'ordre de
`Z⁺` (hauteur puis position radiale), le **second** membre `b` d'une paire de même hauteur est
toujours **en retrait** : à tout étage `k`, `C^±(b,k) < C^±(a,k)` et
`−1/T² < log C^±(b,k) − log C^±(a,k) < 0`. La seconde Tour n'atteint donc jamais un point
au-delà de `C⁺(a,k)` ; elle ne gagne que dans une bande `< 1/T²` sous `C⁻(a,k)` et ne perd que
dans une bande `< 1/T²` sous `C⁺(a,k)`. Sur le passage consécutif, si `p(n(a)+1) > C⁺(canonique a)`,
alors `p(n(a)+1)` est hors de toute cellule de `b` d'étage `≤ k*(a)` (COMPILÉ :
`thm_mirrorPhaseDisplacement_neg_iff`, `thm_mirrorPhaseDisplacement_antisymm`,
`thm_sameHeight_later_behind`, `thm_sameHeight_later_cannot_reach_forward`,
`thm_sameHeight_nextPrime_unreachable_sameStage`, `Off/MirrorOrientation.lean`). L'étage auquel
`b` est lu n'est pas produit par ces énoncés (objet S7, §5).

**Cellule orientée et lecture par franchissement.** Le sens du voyage d'une Tour est le signe
du déplacement miroir : `sense(z) = sign Δ(z)` (direct pour `β ≤ 1/2`, inversé pour `β > 1/2`,
nul exactement sur la ligne critique, `sense(z*) = −sense(z)`). La cellule orientée à l'étage
`k` a une entrée et une sortie : `(C⁻, C⁺)` en sens direct, `(C⁺, C⁻)` en sens inversé —
inversion des contacts du membre miroir OFF — sur le même intervalle algébrique `(C⁻, C⁺]`.
La lecture par franchissement orienté `R(z,k)` est le rang de comptage du dernier événement
premier franchi (sens direct : `π(C⁺)` ; sens inversé : `π(C⁻)+1` si la cellule contient un
premier, `π(C⁻)` sinon). Elle est croissante en `k`, et à même hauteur le postérieur `b`
(en retrait) lit au plus l'antérieur `a` (en sens direct) : `R(b,j) ≤ R(a,k)` pour tout
`j ≤ k` — **cas singleton et pluriel confondus**. Sur la vraie paire `(z, z*)` d'un zéro OFF,
le postérieur des deux ne franchit jamais l'événement suivant. Avec `π(Occ_MZ z) = n(z)+1`, la
soudure « lecture orientée = événement `M^Z` » des deux membres à un étage commun (ou
antérieur pour le postérieur) donne `False` sans distinction de cas ; sous tout sélecteur
d'étage soudé, OFF force l'étage du postérieur strictement au-delà de celui de l'antérieur
(COMPILÉ : `towerSense`, `orientedEntry`, `orientedExit`, `orientedReading`,
`thm_towerSense_mirror`, `thm_offMirror_contacts_inverted`, `thm_oriented_algebraic_interval`,
`thm_sameHeight_passage_within_stage`, `thm_orientedReading_mono`,
`thm_sameHeight_later_orientedReading_le_of_le`, `thm_off_mirror_orientedReading_le`,
`thm_edgeRank_occurrence`, `thm_oriented_weld_sameStage_false`, `thm_off_mirror_weld_false`,
`thm_oriented_route_scope`, `Off/OrientedCell.lean`). Le résidu est exactement l'étage effectif
du postérieur (objet S7, §5) : le passage de même hauteur ne quitte pas l'étage
(`|Δ| < 1/T² < π/T`), mais l'étage du premier membre d'une hauteur n'est pas produit.

**Récupération de la cellule géométrique historique** (`Off/HistoricalCellRecovery.lean`,
audit des scripts `research/e44_*`, `e45_*`, `e60_*`, `e64_*` par leurs équations). Les
expériences n'ont jamais produit une cellule « par voyage sans premier » autre que la
branche `0` : la formule E44 `exp(stage·(arctan(T/β)+branch·π)/T)` avec `stage = 1`,
`branch = 0` est exactement `baseContacts z` (`thm_historical_origin_cell`), vide de premier
pour `T ≥ 7` ; à la branche `k` c'est `contactMinusAt z k`
(`thm_historicalContact_eq_contactMinusAt`, reproduction numérique des 15 zéros à la précision
stockée). L'« orientation inversée » observée par E44 est la conjugaison `γ ↦ −γ`,
`k ↦ −k−1`, qui rend `(C⁺, C⁻)` (`thm_historicalContact_conj_swap`) — elle concerne `ρ̄`,
non le miroir `1−ρ̄`. Le miroir fonctionnel translate la cellule de `Δ` (`|Δ| < 1/T²`) et
ne permute jamais les contacts pour `1 ≤ T` (`thm_mirror_not_swap`). La branche portant le
premier (E45 `⌊(T·log p − φ)/π⌋`, gelée dans E60/E64) est sélectionnée par le pivot : c'est
`countingAddress z p`, donc `canonicalAddress z` pour `p = Occ_MZ z`
(`thm_historicalBranch_eq_countingAddress`, `thm_historicalAssertion_eq_canonicalAddress`).
Le « même premier dans 100 % des cas » de E60 lit un `reference_prime` commun aux deux
membres à un étage de capture choisi jusqu'à ce que le pivot soit dans les deux cellules ;
sous `M^Z = M`, `Occ_MZ z ≠ Occ_MZ z*` (`thm_e60_common_pivot_presupposes_collision`) :
ce protocole présuppose S7, il ne le démontre pas. La donnée historique manquante est
donc exactement l'objet S7 : aucune formule historique ne produit une branche `k ≠ 0` à
partir de `(β, T)` seuls.

**Producteur d'étage intrinsèque** (`Off/TowerStageProducer.lean`, compilé). La graduation
complète de la Tour est portée : quantum `π/T` (`log C⁺ − log C⁻ = π/T`), inversions
`T = π / log(C⁺/C⁻)` et `β = T / tan(T log C⁻)` (branche absorbée par la périodicité de
`tan`), règle `towerStageOf z x = ⌈(T log x − φ)/π⌉ − 1` (= `countingAddress`, mot pour
mot) qui gradue les contacts (`C⁺(z,k) ↦ k`, origine `baseContacts ↦ 0`). Miroir en unités
d'étage : `δ = Δ/(π/T) = (arctan(T/(1−β)) − arctan(T/β))/π`, `|δ| < 1/(πT) < 1` pour
`T ≥ 1` ; le contact `C⁺(z*,k)` lu sur la règle de `z` est `k` (`β ≤ 1/2`) ou `k+1`
(`β > 1/2`), jamais `k+2`. La règle lue au point `Occ z` est `canonicalAddress z` **par
définition** : la géométrie fournit la règle, non le point ; tout producteur de point
`s : Z⁺ → ℝ` porte l'occurrence ssi `towerStageOf z (s z) = canonicalAddress z`, et les
points intrinsèques (contacts propres, contacts miroir) forment une famille homogène sous
`k ↦ k+1`. La cible « `g(postérieur) ≤ g(antérieur)` » pour tout `g` soudé est
**équivalente à `β = 1/2`** (`thm_stage_target_iff_onLine`) : c'est le terminal, pas un
lemme. Numérotation à rebours du postérieur (`k ↦ −k−1`, Tour conjuguée) : la soudure
donne `False` sous `−j'−1 ≤ k` — le sens de numérotation renomme le résidu d'étage, il
ne le supprime pas ; les seuls `+1` de la route sont ceux de la Couture (`n(b) = n(a)+1`
dans l'ordre de `Z⁺`, `π(Occ z) = n(z)+1`), indépendants de tout sens de Tour.

## 3. Côté premier — grammaire M

Le côté premier normatif est unique :

```
𝓟 = (Prime, π, p_n, succ, g_n)
```

avec `p_n = Nat.nth Nat.Prime n` (COMPILÉ : `fnPrimeAtRank`), `succ n = p_{n+1}`,
`g_n = p_{n+1} − p_n`. `n ↦ p_n` est strictement croissante donc injective
(COMPILÉ : `thm_primeAtRank_lt_successor`, `thm_primeAtRank_injective`).

Les comptages locaux aux contacts sont des évaluations de cette même histoire :

```
#{ p : x < p ≤ y } = π(y) − π(x)             (COMPILÉ : thm_cellFoundCount_eq_edgeRankDifference)
```

Ils ne constituent pas une seconde grammaire première.

## 4. Seam analytique zéro/premier — `M^Z = M`

Une seule chaîne, entièrement compilée et auditée (`audits/R0_SEAM_PROVENANCE.md`) :

```
ζ  →  Z (zéros non triviaux, résidus)
   →  smoothedZeroFormula x = smoothedVonMangoldtSum x    (x > 1)   [formule explicite lissée]
   →  psiRecoveredFromZeros x = ψ(x)                       (x ≥ 2)
   →  rPsiZeroChannel                                                [canal zéro, sans objet premier]
   →  fnReconstructGrammar rPsiZeroChannel = M^Z
   →  M^Z.{isPrime, primeAt, counting, gapAt, succ} = {Prime, p_·, π, g_·, succ}   (M9a/M9b)
```

L'occurrence d'un membre est **définie côté zéro** :

```
Occ_MZ(z) := M^Z.primeAt(n(z))                  (COMPILÉ : memberMZOccurrence)
```

et le Seam est le **théorème**

```
Occ_MZ(z) = p_{n(z)}                            (COMPILÉ : thm_M9_memberOccurrence_eq_canonicalAnchor)
```

Il n'est pas une définition qui injecte `p_{n(z)}` du côté zéro (vérifié en R0 :
`IMPLEMENTATION_SHORTCUT_FOUND = FALSE`). Conséquences compilées :

```
Consecutive_Z(a,b) ⟹ Occ_MZ(b) = succ(n(a))     (thm_M9_memberOccurrence_succ_of_passage)
Occ_MZ injective sur Z⁺                          (thm_M9_memberOccurrence_injective)
```

**Point d'alignement (solution compilée).** `Occ_MZ(z)` ne dépend de `z` que par
`n(z)` ; la Tour, ses contacts et ses cellules n'entrent pas dans sa définition. C'est
la seule occurrence grammaticale compilée d'un membre. Toute lecture « par la Tour » d'une
occurrence (place comptée `π(C⁺(S))`, ancre, réception) est une observable de §3 et non
une seconde occurrence.

## 5. Événement canonique unique — contrat mathématique central

La démonstration ne contient pas deux événements indépendants « membre » et « hauteur ».
Elle suit un seul événement grammatical canonique `E`. Les constructions Lean peuvent
avoir plusieurs représentations, mais le maître impose leurs raccords comme transcription
du même objet sémantique.

Pour deux vrais membres consécutifs `a,b` :

```
Consecutive_Z(a,b)
⇒ n(b)=n(a)+1
⇒ E(b)=E(a)+1.
```

Via M^Z=M :

```
E(a) ↦ p_n
E(b) ↦ p_(n+1).
```

Donc, avant toute hypothèse OFF :

```
p_n ≠ p_(n+1).
```

Ce bloc est la préparation du piège ; il ne doit pas être déplacé après OFF.

## 6. Injection OFF dans le même événement

Pour un vrai zéro OFF `z`, soit `z*` son miroir réel :

```
z* ≠ z,
T(z*)=T(z),
β(z*)=1-β(z).
```

Comme `z,z*` sont les membres auxquels la progression grammaticale s'applique, la
contrainte pré-OFF est :

```
E(z*) = E(z)+1.
```

Mais la lecture par hauteur du **même événement E** donne, puisque T est inchangé :

```
E(z*) = E(z).
```

La formalisation n'a pas le droit de remplacer ces deux équations par deux fonctions
indépendantes `E_Z` et `E_HE` puis de déclarer leur raccord « ouvert ». Le raccord est
le contrat SAME EVENT dérivé du maître sémantique.

Il doit être transcrit par les théorèmes de conservation/raccord déjà spécifiés entre
grammaire Z, Tour/fibre/contacts, événement et M^Z=M, ou produit directement comme leur
composition Lean sans nouvelle prémisse.

## 7. Collision arithmétique

Par M^Z=M, la collision événementielle devient :

```
E(z*) = E(z)+1   ↦   p_(n+1)
E(z*) = E(z)     ↦   p_n
```

Comme il s'agit du même E(z*) :

```
p_(n+1)=p_n.
```

Mais l'histoire première M est strictement ordonnée :

```
p_n < p_(n+1),
```

donc :

```
p_n ≠ p_(n+1).
```

Contradiction.

## 8. Forme terminale

```
Consecutive/member progression
→ SAME EVENT successor : E* = E+1
→ OFF same-height read of SAME EVENT : E* = E
→ M^Z=M
→ SAME PRIME : p_(n+1)=p_n
→ prime rigidity : p_(n+1)≠p_n
→ False
→ RH.
```

Il n'existe aucune étape mathématique « S7 ouverte ». Le travail restant éventuel est
exclusivement une transcription Lean des raccords du même événement.

## 9. Interdictions mathématiques

Sont exclus du terminal :

- une loi globale `sameHeight → sameOccurrence` ;
- une nouvelle hypothèse `PFibreOccurrenceLaw` ;
- `heightGap=0` opposé directement à `primeGap>0` ;
- `same-rung` ou `q=1` ;
- une identification définitionnelle `contact=prime` ;
- une identification définitionnelle `TowerAddress=primeRank` ;
- un nouvel invariant abstrait ;
- deux événements scientifiques concurrents `E_Z` et `E_HE`.

## 10. Obligations de transcription Lean dérivées

Le maître Lean doit transcrire, dans cet ordre :

```
M1 SAME_EVENT:
   représentation membre = représentation Tour/fibre/hauteur
   = représentation M^Z du même E

M2 EVENT_SUCCESSOR:
   membres successifs → E_later = E_earlier + 1

M3 OFF_NO_INCREMENT:
   miroir OFF, même T → E_mirror = E_source

M4 EVENT_COLLISION:
   E_source + 1 = E_source

M5 SAME_PRIME:
   via M^Z=M, p_(n+1)=p_n

M6 PRIME_DISTINCT:
   p_(n+1)≠p_n

M7 TERMINAL:
   False → RiemannHypothesis
```

M1 n'est pas une nouvelle proposition scientifique à découvrir : c'est la fidélité
d'implémentation exigée par le fait sémantique que les différentes lectures suivent le
**même événement**.

## 11. Statut

Sémantique : FERMÉE.
Mathématique : FERMÉE.

Lean : état à mesurer par fidélité à M1–M7 ; ne jamais étiqueter M1–M5 « question
scientifique ouverte ».

`RH_FOUND=TRUE` seulement après compilation d'un terme Lean inconditionnel de type
`RiemannHypothesis` avec les axiomes autorisés.



## Synchronisation de statut — 2026-09-19 / HEAD scientifique af53e802

Cette section remplace, pour le statut courant, toute conclusion antérieure incompatible.

### Résultats compilés désormais acquis

- `Off/GeometricSelectorScope.lean` : les sélecteurs effectivement formalisés ne réalisent pas le voyage géométrique expérimental ; ils ne réfutent donc pas la thèse sémantique de la cellule effectivement parcourue.
- `Off/TwoStepReading.lean` : la soudure naïve `EV_Z = EV_height` n'est pas un raccord gratuit ; sur OFF, la décomposition `n=h+d` donne `d(b)=d(a)+1`. La lecture hauteur ne doit plus être substituée à la lecture géométrique de Tour.
- `Off/MirrorOrientation.lean` (af53e802) : le miroir inverse l'orientation. Pour la paire OFF ordonnée `(a,b)`, à tout étage commun `k`,
  `C⁻(b,k)<C⁻(a,k)` et `C⁺(b,k)<C⁺(a,k)`, avec déplacement logarithmique strictement négatif de module `<1/T²`. La seconde Tour est en retrait ; elle ne cherche pas le premier suivant vers l'avant.
- Le schéma `Cell_k(beta) → Cell_{k+1}(1-beta)` et l'utilisation de `chainAddress/receptionState` comme lecture miroir terminale sont donc des erreurs d'implémentation de l'orientation.
- Dans le cas singleton `C⁺(a)<Occ(b)`, toute lecture de `b` à un étage `j≤k(a)` ne peut contenir `Occ(b)` : `thm_sameHeight_sameStage_reading_singleton_false`.
- Le cas pluriel n'est pas contradictoire par la seule géométrie same-stage : `thm_sameHeight_sameStage_reading_plural_consistent`.

### Ce qui n'est PAS réfuté

La thèse normative n'est pas « choisir arbitrairement un barreau contenant un premier ». Elle est : le voyage propre de la Tour détermine la cellule effectivement parcourue ; les contacts de cette cellule sont ensuite lus arithmétiquement. Aucun build ayant testé un sélecteur différent ne réfute cette thèse.

La ligne de statut `RÉFUTÉ (maîtres) : RIEN` ne signifie donc pas que Lean est fidèle : elle signifie au contraire que les contre-tests ont jusqu'ici réfuté des **implémentations/substitutions**, pas la démonstration maîtresse. Tant que le terminal maître ne compile pas, toute divergence mesurée entre le sens maître et le chemin Lean doit être traitée comme défaut de fidélité potentiel avant de conclure à une lacune scientifique.

### Statut certification

`BUILD = PASS` (4038 jobs, rapport af53e802) ; `SORRY = 0` ; `ADMIT = 0` ; axiomes rapportés `[propext, Classical.choice, Quot.sound]`.
`RIEMANN_HYPOTHESIS_TERM = ABSENT`.
`RH_FOUND = FALSE`.


### Forme mathématique TDD du verrou restant

Soit `(a,b)` la paire OFF consécutive extraite, `T(a)=T(b)`, et soit `J(z)` l'étage/cellule effectivement parcouru par le voyage de la Tour (notation de spécification, pas nouvel axiome). Le résultat terminal recherché se factorise en quatre obligations testables :

```
TDD-1 ORIENTATION:
  C±(b,k) < C±(a,k), |Δlog C±| < 1/T².
  STATUT: PROUVÉ/COMPILÉ.

TDD-2 JOURNEY CELL:
  le voyage existant détermine la cellule lue de a et la transformation miroir détermine celle de b,
  sans recherche du premier suivant.
  STATUT: À TRANSCRIRE FIDÈLEMENT depuis l'algorithme/les objets du voyage ; ne pas remplacer par canonicalAddress.

TDD-3 SAME-PRIME MIRROR:
  primeRead(CellJourney(b)) = primeRead(CellJourney(a)).
  Doit couvrir singleton ET pluriel.
  STATUT: singleton partiellement fermé sous la borne d'étage ; pluriel NON FERMÉ.

TDD-4 TERMINAL:
  progression Z/M^Z donne Occ(b)=p_(n+1) ≠ p_n,
  TDD-3 donne la lecture miroir conservée p_n,
  identification à la même lecture événementielle → False → RH.
  STATUT: composition finale seulement après TDD-2/TDD-3.
```

Aucune de TDD-2/TDD-3 ne peut être remplacée par `EV_Z=EV_height`, `canonicalState b`, `chainState`, `receptionState`, un `same-rung` arbitraire ou une nouvelle prémisse.

<!-- END EXACT SOURCE SNAPSHOT -->

</details>



---

# ARCHIVE DE PREUVE — RHV5 maître Lean reconstruction minimale

> **Statut de cette annexe : SOURCE / TRACE, NON NORMATIVE PAR ELLE-MÊME.**
> Le corps normatif placé en tête du présent maître prévaut lorsqu'une ancienne directive
> d'implémentation a été réfutée ou remplacée. Le texte source est conservé intégralement
> pour empêcher toute nouvelle perte documentaire.

**Provenance :** formalization/RHV5Fresh/RHV5_STRATEGIE_LEAN.md @ af53e80271ba47373b0d61bb94a514f33343cb45

<details>
<summary>Afficher la source intégrale</summary>

<!-- BEGIN EXACT SOURCE SNAPSHOT -->

# RHV5Fresh — MAÎTRE LEAN ACTIF — RECONSTRUCTION MINIMALE

## 0. Autorité

Hiérarchie obligatoire :

```
RHV5_STRATEGIE_SEMANTIQUE.md
  ↓
RHV5_STRATEGIE_MATHEMATIQUE.md   (dérivé, non autonome)
  ↓
RHV5_STRATEGIE_LEAN.md
  ↓
code Lean
```

Ce document transcrit le maître sémantique réécrit. Il remplace entièrement l'ancienne
architecture R0–R6 comme prescription normative.

Le terminal à implémenter est maintenant explicite :

```
OFF structuré
→ même occurrence première dans M^Z
→ M^Z=M
→ même occurrence première dans M
→ rigidité de M : occurrences distinctes
→ False
→ RH
```

Il est interdit de remplacer ce terminal par :

```
heightGap = 0  vs  primeGap > 0
```

ou par un « invariant global » abstrait non défini.

## 1. État chiffré de départ — base f38969c4

Diagnostic mesuré fourni pour la refonte :

```
RHV5Fresh :
46 fichiers
6 097 lignes
488 déclarations
128 déclarations (31 %) jamais utilisées
13 modules hors de tout chemin terminal

fermeture RHV3 importée :
79 modules
30 249 lignes
65 identifiants réellement consommés

RiemannHypothesis :
2 théorèmes, tous deux conditionnels à une loi

False inconditionnel :
0

Props-lois :
9 + 21

BUILD = PASS
SORRY = 0
ADMIT = 0
AXIOMS = [propext, Classical.choice, Quot.sound]
```

Ce volume n'est pas la cible. La nouvelle route doit réduire radicalement la surface
directement visible du terminal.

Cible :

```
≤ 80 déclarations sur le chemin terminal direct
NEW_SCIENTIFIC_PREMISES = 0
PROPS_LAWS_IN_TERMINAL = 0
```

## 2. Cardinalités scientifiques canoniques

### 2.1 Trois grammaires

Exactement trois :

| Grammaire | Canonique |
|---|---|
| Z — vrais zéros | `TUpperNonTrivialZetaZero` |
| T — Tour propre du membre | `trueTowerOf z` |
| M — histoire première | `Nat.Prime`, `Nat.primeCounting`, `fnPrimeAtRank`, successeur, gap |

L'axe algébrique positif n'est pas une quatrième grammaire.

### 2.2 Support algébrique

Les contacts vivent sur A = ℝ⁺.

Objets de lecture conservables :

```
TAlgebraicInterval
contactPlusAt
countedPlace
nCellFoundCount
```

Ils sont des observables, pas une grammaire.

### 2.3 Trois index seulement

```
n : ordinal du zéro          → nZeroSourceIndex
k : adresse/barreau de Tour  → stateAddress / countingAddress
r : rang premier             → rang dans M
```

β, T et φ sont des coordonnées, pas des index.

Aucune conversion n↔k↔r n'est définitionnelle sans théorème correspondant.

### 2.4 Quatre relations

```
R1 : z     → trueTowerOf z
R2 : (z,k) → C⁺(z,k) ∈ ℝ⁺
R3 : x     → π(x)             -- plusieurs-vers-un
R4 : z     → Occ_MZ(z)        -- raccord grammatical, identifié à M par le Seam
```

R4 est la relation grammaticale décisive. Elle ne doit pas être remplacée par R2 ou R3.

### 2.5 Voyage multi-événements

« Un zéro saute plusieurs événements premiers » signifie seulement que le voyage Tour
peut rencontrer plusieurs premiers :

```
q = k-j ≥ 1
π(C⁺(w,k)) - π(C⁺(z,j)) ≥ 1
```

Le théorème `thm_twoRung_travel_count` peut être réutilisé. Cela ne crée ni grammaire ni
index supplémentaire.

## 3. Ce que signifient réellement les anciens noms

### 3.1 `TZeroPassage`

Sa définition RHV3 est seulement :

```
earlier : TNonTrivialZetaZero
later   : TNonTrivialZetaZero
hConsecutive : PZeroMembersConsecutive earlier later
```

Il ne représente pas un voyage.

Dans la nouvelle API terminale, préférer directement :

```
z w : TUpperNonTrivialZetaZero
hc : PZeroMembersConsecutive z.1 w.1
```

`TZeroPassage` peut rester comme emballage legacy lorsque requis par un ancien théorème,
mais il ne compte plus comme objet scientifique normatif.

### 3.2 « nullité »

`PZeroPassageRelationNull P` signifie exactement :

```
rZeroHeight P.zEarlierMember = rZeroHeight P.zLaterMember
```

La nouvelle route ne doit plus employer « nullity » pour cette propriété.

Écrire explicitement :

```
sameHeight
heightGap
primeGap
towerDisplacement
primeCountVariation
```

selon la grandeur réellement mesurée.

Aucune contradiction ne peut être obtenue en opposant `sameHeight` à `primeGap > 0`.

## 4. Duplications à éliminer du chemin terminal

Diagnostic de départ :

```
zéro                 6 → 1 (+ 1 coercion de canal)
miroir               5 → 1
index de zéro         6 → 1
état                  9 → 1
adresse               9 → 2
contacts             11 → 2
comptages            10 → 2
occurrence           14 → 2
passage              13 → 0 objet normatif
lois                 30 → 0 prémisse terminale
```

Attention particulière : `selectedAddress` utilise une convention ⌊·⌋ alors qu'une autre
adresse utilise ⌈·⌉−1. Cette divergence doit être auditée et une seule convention
canonique retenue par usage scientifique ; elle ne doit pas être masquée par un bridge.

### Occurrences : les deux seules lectures légitimes

Conserver conceptuellement :

```
Occ_MZ(z)                           -- occurrence reconstruite côté zéro
fnPrimeAtRank (nZeroSourceIndex z)  -- lecture dans M
```

Le théorème M9 qui les relie est le Seam. Cette paire n'est PAS un doublon à fusionner par
définition.

Tous les autres anchors/places/occurrences/events ne doivent apparaître dans le nouveau
terminal que s'ils sont indispensables à la preuve d'un de ces deux termes.

## 5. Sept défauts Lean à corriger

### D1 — faux invariant R5

R5 a composé :

```
sameHeight
primeGap > 0
```

qui sont deux Props hétérogènes.

Correction : supprimer cette route terminale. La contradiction est :

```
Occ_M(z)=Occ_M(z*)
∧
Occ_M(z)≠Occ_M(z*)
```

### D2 — Seam consommé trop haut

Le Seam est actuellement consommé par des wrappers entiers et ψ n'est pas réellement
évalué sur la configuration terminale ; `thm_passage_psiChannel` reçoit un argument
inutilisé.

Correction : ne pas inventer un invariant ψ de passage. Utiliser ψ/von
Mangoldt/formule explicite pour certifier M^Z=M, puis travailler sur l'occurrence
grammaticale qui est la sortie pertinente du Seam.

### D3 — sélecteurs/adresses concurrents

Sept sélecteurs et huit adresses ont produit des résidus A24–A29.

Correction : deux adresses normatives maximum pour la Tour, et aucune adresse dans la
signature du terminal final.

### D4 — deux types de zéro

Le terminal historique transporte encore `TNonTrivialZetaZero` puis répète
`0 < rZeroHeight`.

Correction : le nouveau terminal utilise `TUpperNonTrivialZetaZero` dès l'entrée.
Les coercions vers le type inférieur restent internes aux anciens théorèmes.

### D5 — cinq miroirs

Il existe plusieurs représentations du miroir.

Correction : choisir un seul constructeur/théorème canonique de miroir OFF et dériver de
lui :

```
mirror ≠ source
sameHeight
betaMirror
```

Aucun second miroir dans la nouvelle route.

### D6 — terminaux conditionnels

Les terminaux historiques prennent des lois en arguments.

Correction : aucune `P...Law` dans la signature du nouveau terminal.

### D7 — RHV3 réexporté en masse

79 modules / 30 249 lignes sont importés pour 65 identifiants consommés.

Correction : créer une surface d'import minimale. Ne pas recopier les théorèmes ; importer
les modules sources strictement nécessaires.

## 6. Nouvelle architecture : trois objets scientifiques, pas de nouvelle couche

Le chemin normatif doit être lisible ainsi :

```
                         z : TRUE ZERO
                         │
              ┌──────────┴──────────┐
              │                     │
         trueTowerOf z           ZERO CHANNEL
              │                     │
       contacts/cellules             ▼
              │                     M^Z
              │                     │
              └──────────────┐      │
                             │    M^Z=M
                             │      │
                             ▼      ▼
                         OFF COLLISION
                             │
                     SAME PRIME OCCURRENCE
                             │
                     PRIME RIGIDITY IN M
                             │
                         NOT SAME PRIME
                             │
                            False
                             │
                             RH
```

Aucun objet `Invariant`, `Passage`, `AssemblyState`, `CollisionState` ou nouveau
`Seam` ne doit être créé.

Le Seam est un ensemble de théorèmes existants, pas une structure.

## 7. Principe de refonte : UN SEUL ÉVÉNEMENT

La refonte Lean ne cherche plus un théorème autonome `S7 SAME PRIME`.

Elle doit rendre explicite dans les types et théorèmes qu'il existe **un même événement
scientifique E**, dont les anciennes familles Lean sont des représentations :

```
memberGrammarEvent
heightEvent
primeEvent
MZ occurrence/event
```

Aucune nouvelle structure `CanonicalEvent` n'est créée si une représentation existante
peut servir de canonique. Choisir la représentation la plus primitive déjà présente, puis
prouver les égalités/projections nécessaires par composition des contrats existants.

Une absence actuelle d'égalité entre wrappers est classée :

```
LEAN_TRANSCRIPTION_MISSING
```

et jamais :

```
SEMANTIC_OPEN
MATHEMATICAL_OPEN
```

## 8. Phase A — réduction et choix de la représentation canonique

Créer/mettre à jour `audits/TERMINAL_REDUCTION.md`.

En plus de l'inventaire de doublons, produire une table obligatoire :

```
REPRESENTATION
FILE
SEMANTIC_OBJECT = SAME_EVENT
INDEX_USED
SUCCESSOR_THEOREM
SAME_HEIGHT_THEOREM
MZ_PROJECTION_THEOREM
CANONICAL = TRUE/FALSE
REPLACED_OR_PROJECTED_BY
```

Inclure au minimum les représentations membre, hauteur, prime-gap et M^Z.

Le but n'est pas de demander si elles représentent le même événement : **le maître impose
qu'elles le représentent**. Le but est d'identifier le chemin Lean minimal qui matérialise
cette identité sans hypothèse.

Conserver les objectifs de réduction :

```
zero 6→1 (+ coercion)
mirror 5→1
zero index 6→1
state 9→1
address 9→2
contacts 11→2
counts 10→2
occurrence 14→2
passage 13→0 scientifique
terminal laws 30→0
direct terminal declarations ≤ 80
```

## 9. Phase B — façade minimale

La façade minimale doit exposer seulement les objets nécessaires à M1–M7 du maître
mathématique.

Elle doit notamment exposer les théorèmes déjà disponibles de progression et de
non-incrémentation, dont les candidats actuellement compilés :

```
thm_zeroSourceIndex_succ_of_consecutive
thm_M9_memberOccurrence_succ_of_passage
thm_authenticPair_rankIncreases
thm_nextEvent_strict_advance
thm_rhv4_sameHeight_sameHeightEvent
thm_rhv4_betaChange_does_not_increment_primeEvent
thm_rhv4_sameHeight_samePrimeEvent
thm_sameHeight_passage_indices_diverge
thm_M9_memberOccurrence_injective
M9 seam theorems
trueOffMirror
```

Ces noms sont des ressources d'implémentation, pas la définition du sens.

## 10. Phase C — M1 SAME_EVENT

C'est la première production Lean à réaliser après réduction.

But : sur les membres utilisés par la démonstration, les lectures événementielles
historiques doivent être ramenées au **même événement canonique E**.

Ne pas produire :

```
sameHeight → sameOccurrence
PFibreOccurrenceLaw
nouvelle P...Law
nouvel axiome
nouvelle structure scientifique
```

Produire des théorèmes de raccord/reformulation sans prémisse scientifique supplémentaire.

Le résultat attendu doit permettre d'utiliser sur le **même E** :

```
EVENT_SUCCESSOR
OFF_NO_INCREMENT
```

et non deux faits portant sur deux index indépendants.

## 11. Phase D — M2 EVENT_SUCCESSOR

Réutiliser la progression déjà compilée pour les vrais membres successifs :

```
n(later)=n(earlier)+1
EV(later)=EV(earlier)+1
```

Ne pas la redémontrer si un théorème existant convient après M1.

La progression est acquise AVANT l'injection OFF.

## 12. Phase E — M3 OFF_NO_INCREMENT

Utiliser le miroir réel et la conservation de hauteur :

```
z* ≠ z
T(z*)=T(z)
```

puis la lecture hauteur du **même E** pour obtenir :

```
EV(z*)=EV(z).
```

Les théorèmes `thm_rhv4_betaChange_does_not_increment_primeEvent` et
`thm_rhv4_sameHeight_samePrimeEvent` sont à consommer après M1, pas à isoler dans une
seconde grammaire événementielle.

## 13. Phase F — M4/M5 collision et M^Z=M

Composer sur le même E :

```
EV(z*)=EV(z)+1
EV(z*)=EV(z)
→ EV(z)+1=EV(z).
```

Puis utiliser le Seam déjà compilé :

```
M^Z=M
```

pour lire cette collision dans l'unique histoire première :

```
p_(n+1)=p_n.
```

C'est le théorème SAME PRIME recherché. Il n'est plus traité comme une proposition
scientifique autonome à découvrir.

## 14. Phase G — M6/M7 rigidité et terminal

Utiliser la stricte croissance/injectivité déjà compilée de `fnPrimeAtRank` :

```
p_(n+1)≠p_n.
```

Puis :

```
p_(n+1)=p_n
p_(n+1)≠p_n
→ False
→ RiemannHypothesis.
```

Le terminal final doit être court et ne prendre aucune loi scientifique en argument.

## 15. Interdictions

1. aucune nouvelle prémisse scientifique ;
2. aucune nouvelle `P...Law` ;
3. aucune hypothèse équivalente à RH ;
4. aucun `sameHeight→sameOccurrence` global ;
5. aucun `same-rung`, `q=1`, `contact=prime`, `address=rank` ;
6. aucune « nullité » générique ;
7. aucun nouvel invariant abstrait ;
8. aucun deuxième événement scientifique créé par un wrapper Lean ;
9. aucun classement `S7 OPEN` ou « question scientifique ouverte » ;
10. aucun résultat compilé utilisé pour réécrire le sens du maître ;
11. zéro `sorry`, zéro `admit` ;
12. axiomes seulement `[propext, Classical.choice, Quot.sound]`.

## 16. Rapport obligatoire

```
HEAD =
BUILD =
SORRY =
ADMIT =
AXIOMS =

SAME_EVENT_CANONICAL_REPRESENTATION =
SAME_EVENT_RACCORDS =
EVENT_SUCCESSOR =
OFF_NO_INCREMENT =
EVENT_COLLISION =
SAME_PRIME =
PRIME_DISTINCT =
TERMINAL_FALSE =
RIEMANN_HYPOTHESIS_TERM =
RH_FOUND =

ZERO_TYPES_ON_TERMINAL =
MIRROR_REPRESENTATIONS_ON_TERMINAL =
EVENT_REPRESENTATIONS_BEFORE =
EVENT_REPRESENTATIONS_AFTER =
PASSAGE_TYPES_ON_TERMINAL =
PROP_LAWS_ON_TERMINAL =
DIRECT_DECLARATIONS_ON_TERMINAL =
```

`RH_FOUND=TRUE` seulement lorsqu'un terme inconditionnel de type
`RiemannHypothesis` compile.

## 17. Ordre d'exécution

```
A. REDUCTION + SAME-EVENT INVENTORY
   ↓
B. MINIMAL SURFACE
   ↓
C. M1 SAME_EVENT
   ↓
D. M2 EVENT_SUCCESSOR
   ↓
E. M3 OFF_NO_INCREMENT
   ↓
F. M4 EVENT_COLLISION + M5 SAME_PRIME
   ↓
G. M6 PRIME_DISTINCT + M7 FALSE → RH
```

Le prochain travail Lean n'est donc pas « trouver pourquoi S7 serait vraie ». Il est de
**transcrire fidèlement le fait déjà fixé par les maîtres que toutes les lectures
concernées portent sur le même événement**, puis de composer les deux contraintes
`EV→EV+1` et `EV→EV`.


## 18. Précision d'implémentation — producteur géométrique de l'état authentique

Le diagnostic `2db773a2` impose la distinction suivante.

### 18.1 Les lois de contacts sont des certificats, pas un sélecteur

`TTrueHarmonicTowerState.consecutive_width` et `tangent_law` redécodent exactement
`T` et `beta` d'un état fourni. Elles ne déterminent pas son adresse : le constructeur
`towerStateAt z k` satisfait ces deux lois pour tout `k : ℤ`, par périodicité de
`tan`.

Il est donc interdit d'implémenter S7 en choisissant « l'unique k qui satisfait la loi
tangentielle » : un tel `k` n'est pas unique dans l'API actuelle.

### 18.2 Objet à transcrire

La transcription fidèle doit retrouver/produire le **producteur géométrique de l'état
authentique du membre** déjà exigé par le maître sémantique :

```
authenticState : (z : TUpperNonTrivialZetaZero) → TTrueHarmonicTowerState z
```

Le nom Lean est indicatif : ne créer ce symbole que si aucun producteur existant ne porte
déjà exactement ce sens.

Sa sélection doit dépendre exclusivement des données intrinsèques de la Tour et de son
voyage géométrique : phase, rotation, position radiale, angle/incidence et condition
géométrique terminale. Elle ne doit dépendre d'aucun premier, rang premier,
`memberMZOccurrence`, `canonicalAddress`, `countingAddress`, `chainState` ou
`receptionState`.

Obligations de fidélité du producteur :

```
AUTHENTIC_FROM_TOWER_GEOMETRY
UNIQUE_AUTHENTIC_STATE
AUTHENTIC_CONTACTS_DECODE_SOURCE
NO_PRIME_INPUT_IN_SELECTION
SAME_EVENT_READ_AT_AUTHENTIC_STATE
```

Après production de l'état authentique, le comptage `countedPlace` et le Seam M^Z=M
lisent cette cellule ; ils ne la sélectionnent pas.

### 18.3 Impact sur le terminal OFF

Les théorèmes qui quantifient sur un barreau arbitraire ou qui choisissent un barreau à
partir de `p(n)` restent des contrôles auxiliaires. Le terminal doit instancier les deux
mâchoires sur `authenticState a` et `authenticState b`, produits avant toute lecture
première.

Une cellule ultérieure qui contient `p(n+1)` ne peut pas remplacer l'état authentique de
`b`. La seule question Lean de cette couche est donc la transcription du producteur
géométrique déjà exigé par S3/S5/S7, puis la recomposition des théorèmes existants sur
cet état.


## 19. Correction API — `contactMinusAt/contactPlusAt` sont des incidences candidates

Audit du code actif :

```
contactMinusAt z k = (trueTowerOf z).incidence k
contactPlusAt  z k = (trueTowerOf z).incidence (k+1)
towerStateAt z k.contactMinus = contactMinusAt z k
towerStateAt z k.contactPlus  = contactPlusAt  z k
```

et `towerStateAt z k` satisfait T1/T2 pour tout `k : ℤ`.

Conséquence normative : malgré leurs noms historiques, `contactMinusAt` et
`contactPlusAt` ne sont pas des producteurs de **vrais contacts**. Ils sont l'API de la
famille complète des **incidences/bornes candidates** de la Tour.

De même :

```
terminalCell (towerStateAt z k)
```

est seulement la cellule candidate au barreau `k` tant que `k` n'a pas été produit par
le voyage géométrique authentique.

La future couche de sélection doit donc fournir, sans premier :

```
authenticTowerAddress : TUpperNonTrivialZetaZero → ℤ
authenticState z      := towerStateAt z (authenticTowerAddress z)
authenticContactMinus z := contactMinusAt z (authenticTowerAddress z)
authenticContactPlus  z := contactPlusAt  z (authenticTowerAddress z)
authenticTerminalCell z := (authenticState z).terminalCell
```

avec les obligations :

```
GEOMETRIC_SELECTION
UNIQUE_AUTHENTIC_ADDRESS
AUTHENTIC_MINUS_IS_SELECTED_INCIDENCE
AUTHENTIC_PLUS_IS_NEXT_SELECTED_INCIDENCE
AUTHENTIC_CONTACTS_DECODE_SOURCE
NO_PRIME_SELECTION
```

Interdiction de fidélité : aucun théorème terminal ne peut traiter
`contactMinusAt/contactPlusAt z k` pour un `k` arbitraire comme les vrais contacts du
membre. Les anciens théorèmes paramétriques restent valides comme géométrie de la famille
candidate ; leur nom ne leur confère aucune authenticité événementielle.

Le commentaire actuel de `Off/AxialIncidenceReading.lean` disant que chaque incidence
est un point de l'axe reste compatible avec cette correction : être un point du support
`ℝ+` ne signifie pas être l'intersection/contact géométrique effectif du vrai événement.
Cette distinction doit être conservée dans toute nouvelle transcription.


<!-- END EXACT SOURCE SNAPSHOT -->

</details>



---

# ARCHIVE DE PREUVE — Inventaire de contamination RHV6

> **Statut de cette annexe : SOURCE / TRACE, NON NORMATIVE PAR ELLE-MÊME.**
> Le corps normatif placé en tête du présent maître prévaut lorsqu'une ancienne directive
> d'implémentation a été réfutée ou remplacée. Le texte source est conservé intégralement
> pour empêcher toute nouvelle perte documentaire.

**Provenance :** formalization/RHV6Fresh/RHV6_CONTAMINATION_INVENTORY.md @ 2a33ee6b965abd76e377458f9629bb39be847dbd

<details>
<summary>Afficher la source intégrale</summary>

<!-- BEGIN EXACT SOURCE SNAPSHOT -->

# RHV6 contamination inventory

Generated from RHV5Fresh after reading the three active masters at `d0b4ce22`. A declaration is listed when its declaration block matches at least one requested scan term. “DEPENDENCY_ONLY” permits algebra inside the authentic-cell construction and forbids use as a competing event mechanism.

| FILE | LINE | DECLARATION | CLASSIFICATION | REASON | DEPENDENTS | RHV6_ACTION | MATCHES |
|---|---:|---|---|---|---|---|---|
| Bridge/CellExit.lean | 37 | PCellExit | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/StateSeparation.lean, Off/OffGrammaticalProgression.lean, Bridge/InterMemberProgression.lean, Tower/SelectedState.lean, Diagnostics/EventChangeDepAudit.lean | REJECT | rung |
| Bridge/CellExit.lean | 42 | PSameRung | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/StateSeparation.lean, Off/OffGrammaticalProgression.lean, Off/PassageRoles.lean, Bridge/InterMemberProgression.lean, Tower/SelectedState.lean, Tower/CountingChain.lean (+1) | REJECT | samerung |
| Bridge/CellExit.lean | 47 | PCellExitLaw | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Bridge/InterMemberProgression.lean, Tower/SelectedState.lean, Diagnostics/M9AuthenticClosure.lean, Diagnostics/EventChangeDepAudit.lean, Terminal/ConditionalRH.lean | REJECT | samerung |
| Bridge/InterMemberProgression.lean | 15 | thm_p1_trueTower | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Bridge/InterMemberProgression.lean | 25 | authenticCell | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Core/ConsecutiveTriple.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Bridge/InterMemberProgression.lean | 33 | thm_p3_authenticContacts | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Bridge/InterMemberProgression.lean | 70 | thm_blockCount_eq_rankDifference | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Bridge/InterMemberProgression.lean | 85 | thm_authenticCell_progression_quanta | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat |
| Bridge/InterMemberProgression.lean | 205 | thm_towerQuantum_definition | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | samerung |
| Diagnostics/ContinuousChainAudit.lean | 35 | forbidden | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/ZeroOnlySelectorAudit.lean, Diagnostics/P0P3DepAudit.lean, Diagnostics/M9AuthenticClosure.lean, Diagnostics/PreOffTrapDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | towerstateat |
| Diagnostics/EventChangeDepAudit.lean | 74 | forbiddenOffPhase | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, contactminusat, countingaddress, orientedreading, rung, samerung |
| Diagnostics/HeightAddressIndependence.lean | 42 | thm_sameHeight_anyAddressDisplacement | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | towerstateat |
| Diagnostics/M9AuthenticClosure.lean | 14 | mirrorOccurrenceEquality_iff_RH | UNDECIDED | Lexical match is not enough to establish a normative role. | NONE | DO_NOT_PORT | receptionstate |
| Diagnostics/P0P6DepAudit.lean | 16 | forbiddenP4P6 | UNDECIDED | Lexical match is not enough to establish a normative role. | NONE | DO_NOT_PORT | s7 |
| Diagnostics/PreOffTrapDepAudit.lean | 18 | forbiddenTrap | UNDECIDED | Lexical match is not enough to establish a normative role. | NONE | DO_NOT_PORT | s7 |
| Diagnostics/S7S8Scope.lean | 27 | thm_S8_offMirror_notSamePrime | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | s7 |
| Diagnostics/S7S8Scope.lean | 46 | thm_S7_offMirrorSamePrime_iff_riemannHypothesis | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | s7 |
| Event/SameEvent.lean | 99 | thm_upperZero_ext | UNDECIDED | Lexical match is not enough to establish a normative role. | NONE | DO_NOT_PORT | s7 |
| Event/TowerReading.lean | 104 | thm_P3_cell_decodes_member | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/P0P3DepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | towerstateat |
| Event/TowerReading.lean | 116 | thm_P3_tower_state_chain | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/P0P3DepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | towerstateat |
| Event/TowerReading.lean | 129 | thm_P3_address_is_not_event | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/P0P3DepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | towerstateat |
| Off/AuthenticOrientedReadout.lean | 29 | authentic_orientedReading_reversed | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | orientedreading |
| Off/AuthenticOrientedReadout.lean | 49 | authentic_reversed_reading_eq_occurrence_iff | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/GlobalGrammarReadout.lean | REJECT | orientedreading |
| Off/AuthenticOrientedReadout.lean | 83 | authentic_reversed_reading_ne_occurrence_iff | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | orientedreading |
| Off/AxialIncidenceReading.lean | 46 | thm_sameHeight_axialIncidence_address | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | barreau, contactplusat, countingaddress |
| Off/AxialIncidenceReading.lean | 64 | thm_sameHeight_axialIncidence_place | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | barreau, samerung, towerstateat |
| Off/AxialIncidenceReading.lean | 81 | thm_off_axialIncidence_reads_at_least_previous | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | canonicaladdress, countingaddress, towerstateat |
| Off/AxialIncidenceReading.lean | 95 | thm_off_axialIncidence_dichotomy | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | canonicaladdress, contactplusat, s7, towerstateat |
| Off/AxialIncidenceReading.lean | 120 | thm_off_axialIncidence_scope | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | canonicaladdress, contactplusat, countingaddress, towerstateat |
| Off/CellPrimeReadout.lean | 24 | off_mirror_tower_retreat_sameStage | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactminusat |
| Off/CellPrimeReadout.lean | 36 | off_mirror_tower_retreat_sameStage_plus | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactminusat, contactplusat |
| Off/CellPrimeReadout.lean | 50 | primeReadFromTowerCell | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/AuthenticOrientedReadout.lean, Off/GlobalGrammarReadout.lean | REJECT | orientedreading |
| Off/CellPrimeReadout.lean | 55 | primeReadFromTowerCell_eq_zero_iff | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | orientedreading |
| Off/CellPrimeReadout.lean | 71 | primeReadFromTowerCell_eq_memberOccurrence_iff | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/AuthenticOrientedReadout.lean | REJECT | orientedreading |
| Off/ChainAddressWeldBoundary.lean | 23 | thm_sameHeight_chainAddress_ne | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | chainaddress, samerung |
| Off/ChainAddressWeldBoundary.lean | 32 | thm_no_sameHeight_consecutive_chainAddress_weld | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | chainaddress, samerung |
| Off/ChainAddressWeldBoundary.lean | 44 | thm_offPair_chainAddress_weld_boundary | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | chainaddress, contactminusat, contactplusat |
| Off/EventChangeConstat.lean | 44 | thm_sameHeight_plural_canonicalAddress_le_succ | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | canonicaladdress, contactplusat |
| Off/EventChangeConstat.lean | 54 | thm_sameHeight_plural_canonicalAddress_cases | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, canonicaladdress |
| Off/EventChangeConstat.lean | 65 | thm_sameHeight_sameCanonicalAddress_noProgression | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/EventChangeContradiction.lean | REJECT | canonicaladdress, samerung |
| Off/EventChangeConstat.lean | 75 | thm_sameHeight_nextCanonicalAddress_progression_iff | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | canonicaladdress, contactplusat |
| Off/EventChangeConstat.lean | 88 | thm_sameHeight_canonical_trichotomy | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | barreau, canonicaladdress, contactplusat |
| Off/EventChangeConstat.lean | 115 | thm_sameHeight_canonical_noProgression_iff | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | canonicaladdress, contactplusat |
| Off/EventChangeConstat.lean | 147 | thm_canonicalState_reads_own_index | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | canonicaladdress, countingaddress |
| Off/EventChangeConstat.lean | 157 | thm_sameHeight_canonical_noProgression_imp_plural | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | receptionstate |
| Off/EventChangeConstat.lean | 166 | thm_sameHeight_singleton_progression_is_reception | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | receptionstate |
| Off/EventChangeConstat.lean | 177 | thm_sameHeight_canonical_offReading_scope | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | canonicaladdress, contactplusat |
| Off/EventChangeContradiction.lean | 51 | thm_off_passage_two_jaws | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | barreau, samerung, towerstateat |
| Off/EventChangeContradiction.lean | 78 | thm_off_conservedRung_dichotomy | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | barreau, canonicaladdress, contactplusat, rung, samerung, towerstateat |
| Off/EventChangeContradiction.lean | 104 | thm_off_conservedRung_read_iff_sameCanonicalAddress | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | barreau, canonicaladdress, contactplusat, rung |
| Off/EventChangeContradiction.lean | 123 | thm_off_conservedRung_conflict_iff_false | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | barreau, canonicaladdress, contactplusat, rung |
| Off/EventChangeContradiction.lean | 138 | thm_off_conservedRung_forces_plural | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | barreau, canonicaladdress, contactplusat, rung |
| Off/EventChangeContradiction.lean | 165 | thm_off_passage_residual | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/GeometricSelectorScope.lean, Diagnostics/EventChangeDepAudit.lean | REJECT | canonicaladdress, rung, towerstateat |
| Off/ExactMirrorDisplacement.lean | 99 | thm_mirror_full_internal_step_and_small_separation | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | travel |
| Off/GeometricSelectorScope.lean | 49 | thm_countingAddress_unique | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/HistoricalCellRecovery.lean, Off/TowerStageProducer.lean, Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, contactminusat, contactplusat, countingaddress |
| Off/GeometricSelectorScope.lean | 67 | thm_selector_carries_occurrence_iff | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/TowerStageProducer.lean, Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, contactminusat, contactplusat, countingaddress |
| Off/GeometricSelectorScope.lean | 92 | thm_incidence_gt_one_iff | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | barreau, contactminusat |
| Off/GeometricSelectorScope.lean | 112 | thm_firstRung_prime_free | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/HistoricalCellRecovery.lean, Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactplusat, rung, towerstateat |
| Off/GeometricSelectorScope.lean | 138 | thm_originSelector_not_carrying | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/TowerStageProducer.lean, Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, contactminusat, contactplusat |
| Off/GeometricSelectorScope.lean | 162 | thm_off_selector_scope | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/MirrorOrientation.lean, Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, contactminusat, contactplusat, towerstateat |
| Off/GlobalGrammarReadout.lean | 38 | authentic_reversed_reading_eq_globalCount_iff | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | orientedreading |
| Off/HeightEventCell.lean | 80 | thm_sameHeight_heightEventState_samePrime | UNDECIDED | Lexical match is not enough to establish a normative role. | Diagnostics/EventChangeDepAudit.lean | DO_NOT_PORT | barreau |
| Off/HistoricalCellRecovery.lean | 57 | historicalContact | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat |
| Off/HistoricalCellRecovery.lean | 61 | thm_historicalContact_eq_contactMinusAt | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/TowerStageProducer.lean, Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Off/HistoricalCellRecovery.lean | 69 | thm_historicalContact_succ_eq_contactPlusAt | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Off/HistoricalCellRecovery.lean | 77 | thm_historical_origin_cell | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/TowerStageProducer.lean, Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Off/HistoricalCellRecovery.lean | 88 | thm_historical_origin_cell_prime_free | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactplusat, rung, towerstateat |
| Off/HistoricalCellRecovery.lean | 100 | thm_historicalContact_conj_swap | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Off/HistoricalCellRecovery.lean | 116 | thm_conj_cell_eq_swapped_contacts | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/TowerStageProducer.lean, Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Off/HistoricalCellRecovery.lean | 137 | thm_historical_mirror_translation_eq_displacement | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat |
| Off/HistoricalCellRecovery.lean | 145 | thm_mirror_not_swap | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Off/HistoricalCellRecovery.lean | 170 | historicalBranch | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | countingaddress |
| Off/HistoricalCellRecovery.lean | 175 | thm_historicalBranch_eq_countingAddress | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, countingaddress |
| Off/HistoricalCellRecovery.lean | 184 | thm_historicalBranch_occurrence_eq_canonicalAddress | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, countingaddress |
| Off/HistoricalCellRecovery.lean | 192 | thm_historicalAssertion_eq_canonicalAddress | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, contactminusat, contactplusat, countingaddress, s7 |
| Off/MirrorOrientation.lean | 99 | thm_mirrorPhaseDisplacement_eq_contactShift | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/CellPrimeReadout.lean, Off/HistoricalCellRecovery.lean, Off/TowerStageProducer.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat |
| Off/MirrorOrientation.lean | 106 | thm_mirrorPhaseDisplacement_abs_lt_inv_sq | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/HistoricalCellRecovery.lean, Off/TowerStageProducer.lean, Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | samerung |
| Off/MirrorOrientation.lean | 114 | thm_sameHeight_later_logShift_minus | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, samerung |
| Off/MirrorOrientation.lean | 125 | thm_sameHeight_later_logShift_plus | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/OrientedCell.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactplusat, samerung |
| Off/MirrorOrientation.lean | 137 | thm_sameHeight_contactMinus_lt | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Off/MirrorOrientation.lean | 144 | thm_sameHeight_later_behind | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/OrientedCell.lean, Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Off/MirrorOrientation.lean | 153 | thm_sameHeight_later_cannot_reach_forward | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactplusat |
| Off/MirrorOrientation.lean | 162 | thm_sameHeight_later_gain_backward | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Off/MirrorOrientation.lean | 181 | thm_sameHeight_later_loss_top | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Off/MirrorOrientation.lean | 200 | thm_canonicalState_contactPlus_eq | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, contactplusat |
| Off/MirrorOrientation.lean | 206 | thm_sameHeight_nextPrime_unreachable_sameStage | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, contactplusat |
| Off/MirrorOrientation.lean | 215 | thm_sameHeight_sameStage_countedPlace_le | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, towerstateat |
| Off/MirrorOrientation.lean | 224 | thm_offPair_reversed_sense | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/ChainAddressWeldBoundary.lean, Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, contactminusat, contactplusat, s7, towerstateat |
| Off/MirrorOrientation.lean | 250 | thm_sameHeight_sameStage_reading_singleton_false | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, contactplusat |
| Off/MirrorOrientation.lean | 260 | thm_sameHeight_sameStage_reading_plural_consistent | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Diagnostics/EventChangeDepAudit.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, contactminusat, contactplusat, samerung |
| Off/OffGrammaticalProgression.lean | 76 | thm_state_contactPlus_eq_contactPlusAt | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageRoles.lean | REJECT | contactplusat |
| Off/OffGrammaticalProgression.lean | 82 | thm_countedPlace_eq_at_address | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageRoles.lean | REJECT | contactplusat, towerstateat |
| Off/OffGrammaticalProgression.lean | 93 | thm_offCase1_sameEvent_noProgression | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactplusat, samerung, towerstateat |
| Off/OffGrammaticalProgression.lean | 118 | thm_offCase2_earlierEvent_noProgression | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageDichotomy.lean | REJECT | contactplusat, samerung, towerstateat |
| Off/OffGrammaticalProgression.lean | 136 | thm_offCase2_eventRank_lt | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, contactplusat, towerstateat |
| Off/OffGrammaticalProgression.lean | 149 | thm_off_sameRung_cases | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageDichotomy.lean | REJECT | barreau, contactplusat, samerung, towerstateat |
| Off/OffGrammaticalProgression.lean | 158 | thm_sameHeight_sameRung_noProgression | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/EventChangeContradiction.lean, Off/EventChangeConstat.lean, Off/PassageRoles.lean, Diagnostics/EventChangeDepAudit.lean | REJECT | barreau, chainaddress, contactplusat, receptionstate, samerung, syncstate, towerstateat |
| Off/OffGrammaticalProgression.lean | 199 | thm_chainState_def | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, chainaddress, towerstateat |
| Off/OffGrammaticalProgression.lean | 206 | thm_composition_residue | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Terminal/ConditionalRH.lean | REJECT | barreau, chainaddress, contactplusat, samerung |
| Off/OffGrammaticalProgression.lean | 218 | thm_composition_compatible | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Terminal/ConditionalRH.lean | REJECT | chainaddress, contactplusat, samerung, towerstateat |
| Off/OrientedCell.lean | 95 | orientedEntry | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactminusat, contactplusat |
| Off/OrientedCell.lean | 99 | orientedExit | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactminusat, contactplusat |
| Off/OrientedCell.lean | 112 | thm_oriented_direct | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactminusat, contactplusat |
| Off/OrientedCell.lean | 119 | thm_oriented_reversed | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactminusat, contactplusat |
| Off/OrientedCell.lean | 126 | thm_oriented_algebraic_interval | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | contactminusat, contactplusat |
| Off/OrientedCell.lean | 156 | thm_offMirror_contacts_inverted | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | contactminusat, contactplusat |
| Off/OrientedCell.lean | 166 | thm_contactMinusAt_mono | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactminusat, contactplusat |
| Off/OrientedCell.lean | 174 | thm_sameHeight_passage_within_stage | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | contactminusat, contactplusat |
| Off/OrientedCell.lean | 206 | orientedReading | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/CellPrimeReadout.lean, Off/AuthenticOrientedReadout.lean, Off/GlobalGrammarReadout.lean, Off/TowerStageProducer.lean | REJECT | contactminusat, contactplusat, orientedreading |
| Off/OrientedCell.lean | 212 | thm_orientedReading_direct | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | orientedreading, towerstateat |
| Off/OrientedCell.lean | 220 | thm_orientedReading_reversed_crossed | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactminusat, contactplusat, orientedreading |
| Off/OrientedCell.lean | 229 | thm_orientedReading_reversed_primeFree | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactminusat, contactplusat, orientedreading |
| Off/OrientedCell.lean | 238 | thm_orientedReading_le_countedPlace | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactplusat, orientedreading |
| Off/OrientedCell.lean | 246 | thm_edgeRank_minus_le_orientedReading | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactminusat, orientedreading |
| Off/OrientedCell.lean | 255 | thm_orientedReading_mono | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/TowerStageProducer.lean, Diagnostics/EventChangeDepAudit.lean | REJECT | contactminusat, contactplusat, orientedreading |
| Off/OrientedCell.lean | 268 | thm_sameHeight_later_orientedReading_le_countedPlace | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactplusat, orientedreading |
| Off/OrientedCell.lean | 276 | thm_sameHeight_later_orientedReading_le | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | orientedreading, towerstateat |
| Off/OrientedCell.lean | 284 | thm_sameHeight_later_orientedReading_le_of_le | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | orientedreading |
| Off/OrientedCell.lean | 310 | thm_offMirror_orientedReading_le | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | orientedreading |
| Off/OrientedCell.lean | 318 | thm_offMirror_orientedReading_le' | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | orientedreading |
| Off/OrientedCell.lean | 327 | thm_off_mirror_orientedReading_le | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | orientedreading |
| Off/OrientedCell.lean | 353 | thm_oriented_weld_sameStage_false | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | orientedreading |
| Off/OrientedCell.lean | 373 | thm_off_mirror_weld_false | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/CellPrimeReadout.lean, Off/TowerStageProducer.lean, Diagnostics/EventChangeDepAudit.lean | REJECT | orientedreading, s7 |
| Off/OrientedCell.lean | 401 | thm_oriented_route_scope | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/TowerStageProducer.lean, Diagnostics/EventChangeDepAudit.lean | REJECT | orientedreading |
| Off/PassageArithmetic.lean | 183 | thm_countedPlace_eq_index_succ_iff | UNDECIDED | Lexical match is not enough to establish a normative role. | NONE | DO_NOT_PORT | barreau |
| Off/PassageArithmetic.lean | 205 | canonicalAddress | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/PassageTravel.lean, Off/PassageDichotomy.lean, Off/GeometricSelectorScope.lean, Off/MirrorOrientation.lean, Off/EventChangeContradiction.lean, Off/HistoricalCellRecovery.lean (+5) | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | barreau, canonicaladdress, countingaddress |
| Off/PassageArithmetic.lean | 213 | thm_canonicalState_address | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/EventChangeConstat.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress |
| Off/PassageArithmetic.lean | 217 | thm_canonicalState_def | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/GeometricSelectorScope.lean, Off/MirrorOrientation.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, towerstateat |
| Off/PassageArithmetic.lean | 233 | thm_canonicalState_engagedEvent_rank_ge | UNDECIDED | Lexical match is not enough to establish a normative role. | NONE | DO_NOT_PORT | barreau |
| Off/PassageArithmetic.lean | 241 | thm_canonicalAddress_le_of_occurrence_le | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/EventChangeContradiction.lean, Off/AxialIncidenceReading.lean, Off/EventChangeConstat.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | barreau, canonicaladdress, contactminusat, contactplusat |
| Off/PassageArithmetic.lean | 261 | thm_lt_canonicalAddress_of_contactPlus_lt | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/EventChangeContradiction.lean, Off/AxialIncidenceReading.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, contactplusat |
| Off/PassageArithmetic.lean | 312 | thm_canonical_reception_eq_canonical | UNDECIDED | Lexical match is not enough to establish a normative role. | Off/EventChangeConstat.lean | DO_NOT_PORT | receptionstate |
| Off/PassageArithmetic.lean | 332 | thm_canonical_engagedEvent_later_of_plural | UNDECIDED | Lexical match is not enough to establish a normative role. | Off/EventChangeContradiction.lean, Event/ExpectedMinimum.lean | DO_NOT_PORT | barreau |
| Off/PassageArithmetic.lean | 349 | thm_sameHeight_sameRung_occurrence_transfer | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, contactplusat, samerung |
| Off/PassageArithmetic.lean | 359 | thm_sameHeight_passageEvent_residue | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Terminal/ConditionalRH.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | barreau, contactplusat, samerung, towerstateat |
| Off/PassageArithmetic.lean | 371 | thm_sameHeight_occurrence_above_passageEvent | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, towerstateat |
| Off/PassageArithmetic.lean | 382 | thm_sameHeight_canonicalAddress_gt | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/PassageTravel.lean, Off/EventChangeConstat.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | barreau, canonicaladdress |
| Off/PassageArithmetic.lean | 397 | thm_sameHeight_canonical_compatible | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | canonicaladdress, syncstate |
| Off/PassageDichotomy.lean | 84 | thm_canonical_progression | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Terminal/ConditionalRH.lean | REJECT | barreau |
| Off/PassageDichotomy.lean | 98 | thm_readAtMostPassage_iff | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageTravel.lean | REJECT | barreau, contactplusat, towerstateat |
| Off/PassageDichotomy.lean | 107 | thm_reachedOccurrence_iff | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageTravel.lean, Off/EventChangeContradiction.lean, Off/AxialIncidenceReading.lean | REJECT | contactplusat, towerstateat |
| Off/PassageDichotomy.lean | 119 | thm_caseA_vs_canonical | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Terminal/ConditionalRH.lean | REJECT | contactplusat, samerung, towerstateat |
| Off/PassageDichotomy.lean | 129 | thm_caseB_vs_canonical | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Terminal/ConditionalRH.lean | REJECT | barreau, contactplusat, towerstateat |
| Off/PassageDichotomy.lean | 138 | thm_off_localRead_vs_canonical | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Terminal/ConditionalRH.lean | REJECT | barreau, localread, samerung, towerstateat |
| Off/PassageDichotomy.lean | 150 | thm_sameHeight_bridge_refuted | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageTravel.lean, Terminal/ConditionalRH.lean | REJECT | barreau, towerstateat |
| Off/PassageDichotomy.lean | 164 | thm_sameHeight_twoRung_read_lt | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageTravel.lean, Terminal/ConditionalRH.lean | REJECT | barreau, contactplusat, towerstateat, tworung |
| Off/PassageDichotomy.lean | 177 | thm_belowCanonical_readAtMostPassage | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | canonicaladdress, contactminusat, contactplusat, towerstateat |
| Off/PassageDichotomy.lean | 194 | thm_canonical_reachedOccurrence | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, canonicaladdress, towerstateat |
| Off/PassageDichotomy.lean | 203 | thm_sameHeight_localRead_exists | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageTravel.lean, Terminal/ConditionalRH.lean | REJECT | barreau, canonicaladdress, localread, towerstateat, tworung |
| Off/PassageDichotomy.lean | 218 | thm_a28_residue | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Terminal/ConditionalRH.lean | REJECT | localread, towerstateat |
| Off/PassageRoles.lean | 62 | receptionAddress | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | countingaddress |
| Off/PassageRoles.lean | 68 | receptionState | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageDichotomy.lean, Off/OffGrammaticalProgression.lean, Off/EventChangeConstat.lean, Off/PassageArithmetic.lean, Tower/CountingChain.lean, Diagnostics/M9AuthenticClosure.lean (+1) | REJECT | receptionstate |
| Off/PassageRoles.lean | 73 | thm_receptionState_address | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | receptionstate |
| Off/PassageRoles.lean | 78 | thm_receptionState_def | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | receptionstate, towerstateat |
| Off/PassageRoles.lean | 87 | thm_reception_contains_target | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | receptionstate |
| Off/PassageRoles.lean | 97 | thm_reception_progression | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageDichotomy.lean, Off/EventChangeConstat.lean, Off/PassageArithmetic.lean | REJECT | receptionstate |
| Off/PassageRoles.lean | 104 | thm_reception_progression_self | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | receptionstate |
| Off/PassageRoles.lean | 114 | thm_chainState_eq_receptionState | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/OffGrammaticalProgression.lean | REJECT | receptionstate |
| Off/PassageRoles.lean | 121 | thm_chainAddress_eq_receptionAddress | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | chainaddress, countingaddress |
| Off/PassageRoles.lean | 130 | thm_chain_progression_of_reception | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, receptionstate |
| Off/PassageRoles.lean | 140 | syncState | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageDichotomy.lean, Off/OffGrammaticalProgression.lean, Off/PassageArithmetic.lean, Terminal/ConditionalRH.lean | REJECT | syncstate, towerstateat |
| Off/PassageRoles.lean | 145 | thm_syncState_address | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | syncstate, towerstateat |
| Off/PassageRoles.lean | 150 | thm_syncState_sameRung | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, samerung, syncstate |
| Off/PassageRoles.lean | 158 | thm_sameHeight_sync_insideCell | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, samerung, syncstate |
| Off/PassageRoles.lean | 165 | thm_sameHeight_sync_countedPlace_le | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageArithmetic.lean | REJECT | barreau, samerung, syncstate |
| Off/PassageRoles.lean | 174 | thm_sameHeight_sync_noProgression | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageArithmetic.lean | REJECT | samerung, syncstate |
| Off/PassageRoles.lean | 186 | thm_sameHeight_receptionAddress_gt | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Tower/CountingChain.lean | REJECT | contactplusat |
| Off/PassageRoles.lean | 207 | thm_chain_addressAdvance_of_reception | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, chainaddress, receptionstate |
| Off/PassageRoles.lean | 217 | thm_sameHeight_progression_addressGt | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Terminal/ConditionalRH.lean | REJECT | contactplusat |
| Off/PassageRoles.lean | 237 | thm_sameHeight_sync_ne_reception | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/OffGrammaticalProgression.lean, Terminal/ConditionalRH.lean | REJECT | barreau, receptionstate, syncstate |
| Off/PassageRoles.lean | 248 | thm_sameHeight_sync_reception_notSameRung | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | receptionstate, samerung, syncstate |
| Off/PassageRoles.lean | 262 | thm_roles_residue | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | receptionstate, syncstate |
| Off/PassageRoles.lean | 273 | thm_roles_compatible | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | receptionstate, syncstate |
| Off/PassageTravel.lean | 53 | thm_log_contactPlusAt | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/TowerStageProducer.lean | REJECT | contactplusat |
| Off/PassageTravel.lean | 58 | thm_log_contactMinusAt | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/SameHeightTowerShift.lean, Off/MirrorOrientation.lean, Off/TowerStageProducer.lean | REJECT | barreau, contactminusat |
| Off/PassageTravel.lean | 65 | thm_travel_logDisplacement | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, contactplusat, travel |
| Off/PassageTravel.lean | 76 | thm_sameHeight_crossDisplacement | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/SameHeightTowerShift.lean | REJECT | contactplusat |
| Off/PassageTravel.lean | 89 | thm_sameHeight_phaseWindow | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau |
| Off/PassageTravel.lean | 100 | thm_sameHeight_interleave | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/AxialIncidenceReading.lean, Off/EventChangeConstat.lean | REJECT | barreau, contactplusat |
| Off/PassageTravel.lean | 114 | thm_twoRung_read_contacts | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, contactplusat, towerstateat, tworung |
| Off/PassageTravel.lean | 124 | thm_twoRung_travel_phaseBound | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, contactplusat, towerstateat, travel, tworung |
| Off/PassageTravel.lean | 142 | thm_sameHeight_crossDisplacement_window | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactplusat |
| Off/PassageTravel.lean | 155 | thm_countedPlace_towerStateAt | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/OrientedCell.lean, Off/MirrorOrientation.lean, Off/HistoricalCellRecovery.lean | REJECT | contactplusat, towerstateat |
| Off/PassageTravel.lean | 160 | travelInterval | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactplusat, towerstateat, travel, tworung |
| Off/PassageTravel.lean | 173 | thm_twoRung_travel_count | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, towerstateat, travel, tworung |
| Off/PassageTravel.lean | 195 | thm_contactPlusAt_pred | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/OrientedCell.lean, Off/GeometricSelectorScope.lean, Off/MirrorOrientation.lean, Off/AxialIncidenceReading.lean | REJECT | canonicaladdress, contactminusat, contactplusat |
| Off/PassageTravel.lean | 204 | thm_sameHeight_canonicalAddress_le | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/EventChangeContradiction.lean, Off/EventChangeConstat.lean | REJECT | canonicaladdress, contactminusat, contactplusat |
| Off/PassageTravel.lean | 229 | thm_passage_span_eq_log | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau |
| Off/PassageTravel.lean | 245 | thm_sameHeight_canonicalTravel_spanWindow | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, canonicaladdress, contactminusat, contactplusat, travel |
| Off/PassageTravel.lean | 309 | thm_a29_travel_compatible | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Terminal/ConditionalRH.lean | REJECT | canonicaladdress, contactplusat, localread, towerstateat, travel, tworung |
| Off/SameHeightTowerShift.lean | 65 | thm_sameHeight_phaseShift_lt_inv | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | barreau |
| Off/SameHeightTowerShift.lean | 73 | thm_sameRung_logShift_plus | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/MirrorOrientation.lean | REJECT | contactplusat, samerung |
| Off/SameHeightTowerShift.lean | 80 | thm_sameRung_logShift_minus | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/MirrorOrientation.lean | REJECT | barreau, contactminusat, samerung |
| Off/SameHeightTowerShift.lean | 90 | thm_sameRung_logShift_plus_lt | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactplusat, samerung |
| Off/SameHeightTowerShift.lean | 98 | thm_sameRung_logShift_minus_lt | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactminusat, samerung |
| Off/SameHeightTowerShift.lean | 107 | thm_sameRung_logShift_plus_lt_inv_sq | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/MirrorOrientation.lean, Diagnostics/EventChangeDepAudit.lean | REJECT | contactplusat, samerung |
| Off/SameHeightTowerShift.lean | 118 | thm_sameRung_logShift_minus_lt_inv_sq | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/MirrorOrientation.lean | REJECT | contactminusat, samerung |
| Off/SameHeightTowerShift.lean | 130 | thm_sameRung_logShift_lt_width_fraction | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, contactplusat, samerung |
| Off/SameHeightTowerShift.lean | 144 | thm_sameRung_gain_window | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | contactplusat, samerung |
| Off/SameHeightTowerShift.lean | 157 | thm_sameRung_loss_window | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, contactminusat, samerung |
| Off/SameHeightTowerShift.lean | 174 | thm_sameRung_point_persists | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | contactminusat, contactplusat, samerung |
| Off/SameRungCounting.lean | 37 | thm_arctan_sub_le | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau |
| Off/SameRungCounting.lean | 70 | thm_sameHeight_sameRung_logWindow_le | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | barreau, contactplusat, samerung |
| Off/SameRungCounting.lean | 86 | thm_sameHeight_sameRung_countedPlace_le | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/EventChangeContradiction.lean, Off/AxialIncidenceReading.lean, Off/OffGrammaticalProgression.lean, Off/PassageRoles.lean | REJECT | samerung, towerstateat |
| Off/SameRungCounting.lean | 98 | thm_sameHeight_sameRung_countedPlace_eq_iff | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactplusat, samerung, towerstateat |
| Off/SameRungCounting.lean | 115 | thm_sameHeight_sameRung_countedPlace_eq_iff_noPrimeInWindow | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageDichotomy.lean, Off/OffGrammaticalProgression.lean | REJECT | contactplusat, samerung, towerstateat |
| Off/SameRungCounting.lean | 138 | thm_sameHeight_sameRung_samePointedPrime | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/OffGrammaticalProgression.lean | REJECT | barreau, samerung, towerstateat |
| Off/SameRungCounting.lean | 151 | thm_sameHeight_sameRung_contradicts_chain | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/ChainAddressWeldBoundary.lean | REJECT | chainaddress, rung, samerung, towerstateat |
| Off/StateSeparation.lean | 21 | thm_sameHeight_phaseShift_lt_halfPi | UNDECIDED | Lexical match is not enough to establish a normative role. | Off/PassageTravel.lean, Off/SameHeightJunction.lean | DO_NOT_PORT | rung |
| Off/StateSeparation.lean | 44 | thm_sameRung_sameHeight_logGap | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | rung, samerung |
| Off/StateSeparation.lean | 59 | thm_sameRung_sameHeight_insideCell | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/PassageRoles.lean | REJECT | rung, samerung |
| Off/StateSeparation.lean | 83 | thm_sameHeightPair_cellExit_impossible | UNDECIDED | Lexical match is not enough to establish a normative role. | Terminal/ConditionalRH.lean | DO_NOT_PORT | samerung |
| Off/TowerStageProducer.lean | 76 | thm_stageQuantum_eq_logStep | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | contactminusat, contactplusat |
| Off/TowerStageProducer.lean | 85 | thm_tower_inversion_height | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | contactminusat, contactplusat |
| Off/TowerStageProducer.lean | 94 | thm_height_mul_log_contactMinusAt | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactminusat |
| Off/TowerStageProducer.lean | 103 | thm_tower_inversion_beta | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | contactminusat |
| Off/TowerStageProducer.lean | 114 | towerStageOf | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | countingaddress |
| Off/TowerStageProducer.lean | 118 | thm_towerStageOf_eq_countingAddress | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | countingaddress |
| Off/TowerStageProducer.lean | 122 | thm_towerStageOf_cell | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactminusat, contactplusat |
| Off/TowerStageProducer.lean | 127 | thm_towerStageOf_unique | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactminusat, contactplusat, countingaddress |
| Off/TowerStageProducer.lean | 132 | thm_towerStageOf_contactPlus | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | contactplusat |
| Off/TowerStageProducer.lean | 138 | thm_towerStageOf_contactMinus | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactminusat, contactplusat |
| Off/TowerStageProducer.lean | 149 | thm_towerStageOf_origin | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | contactminusat |
| Off/TowerStageProducer.lean | 199 | thm_mirror_contactPlus_shift | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | contactplusat |
| Off/TowerStageProducer.lean | 206 | thm_towerStageOf_mirror_contact_le | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | contactminusat, contactplusat |
| Off/TowerStageProducer.lean | 233 | thm_towerStageOf_mirror_contact_gt | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | contactminusat, contactplusat |
| Off/TowerStageProducer.lean | 260 | thm_towerStageOf_occurrence | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | canonicaladdress |
| Off/TowerStageProducer.lean | 266 | thm_pointProducer_carries_iff | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | canonicaladdress, contactminusat, contactplusat |
| Off/TowerStageProducer.lean | 276 | thm_contactProducer_carries_iff | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | canonicaladdress, contactminusat, contactplusat |
| Off/TowerStageProducer.lean | 285 | thm_stage_target_false | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | orientedreading |
| Off/TowerStageProducer.lean | 297 | thm_stage_target_iff_onLine | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | orientedreading |
| Off/TowerStageProducer.lean | 317 | reversedReading | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | orientedreading |
| Off/TowerStageProducer.lean | 321 | thm_reversedReading_antitone | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | orientedreading |
| Off/TowerStageProducer.lean | 328 | thm_reversed_numbering_weld_false | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | orientedreading |
| Off/TowerStageProducer.lean | 342 | thm_reversed_numbering_route_scope | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Diagnostics/EventChangeDepAudit.lean | REJECT | orientedreading |
| Terminal/ConditionalRH.lean | 83 | thm_sameHeightPassage_impossible_of_cellExitLaw | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | NONE | REJECT | rung |
| Tower/AuthenticAddress.lean | 22 | TAddressedContacts | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Tower/AuthenticAddress.lean | 32 | thm_addressedContacts_minus | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat |
| Tower/AuthenticAddress.lean | 37 | thm_addressedContacts_plus | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactplusat |
| Tower/AuthenticAddress.lean | 67 | thm_addressedContacts_next_logDisplacement | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat |
| Tower/AuthenticContacts.lean | 44 | contactMinusAt | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/CellPrimeReadout.lean, Off/PassageTravel.lean, Off/PassageDichotomy.lean, Off/OrientedCell.lean, Off/SameHeightTowerShift.lean, Off/GeometricSelectorScope.lean (+11) | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat |
| Tower/AuthenticContacts.lean | 49 | contactPlusAt | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/CellPrimeReadout.lean, Off/PassageTravel.lean, Off/PassageDichotomy.lean, Off/SameRungCounting.lean, Off/OrientedCell.lean, Off/SameHeightTowerShift.lean (+18) | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactplusat |
| Tower/AuthenticContacts.lean | 54 | thm_baseContactMinus_eq_incidence_zero | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/HistoricalCellRecovery.lean, Tower/StateAddress.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat |
| Tower/AuthenticContacts.lean | 62 | thm_baseContactPlus_eq_incidence_one | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/HistoricalCellRecovery.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactplusat |
| Tower/AuthenticContacts.lean | 70 | thm_contactAt_consecutive_logWidth | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/OrientedCell.lean, Off/HistoricalCellRecovery.lean, Bridge/InterMemberProgression.lean, Tower/StateAddress.lean, Tower/AuthenticAddress.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Tower/AuthenticContacts.lean | 77 | thm_contactAt_ordered | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/OrientedCell.lean, Off/TowerStageProducer.lean, Bridge/InterMemberProgression.lean, Tower/StateAddress.lean, Tower/AuthenticAddress.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat |
| Tower/AuthenticContacts.lean | 83 | thm_contactMinusAt_positive | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/PassageTravel.lean, Off/TowerStageProducer.lean, Bridge/InterMemberProgression.lean, Tower/StateAddress.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat |
| Tower/AuthenticContacts.lean | 89 | thm_contactPlusAt_positive | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/PassageTravel.lean, Off/OrientedCell.lean, Off/GeometricSelectorScope.lean, Off/AxialIncidenceReading.lean, Off/TowerStageProducer.lean, Tower/StateAddress.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactplusat |
| Tower/CountingChain.lean | 93 | thm_zeroPredecessor_of_consecutive | UNDECIDED | Lexical match is not enough to establish a normative role. | NONE | DO_NOT_PORT | barreau |
| Tower/CountingChain.lean | 101 | countingAddress | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/GeometricSelectorScope.lean, Off/HistoricalCellRecovery.lean, Off/AxialIncidenceReading.lean, Off/TowerStageProducer.lean, Off/EventChangeConstat.lean, Off/PassageArithmetic.lean (+1) | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | countingaddress |
| Tower/CountingChain.lean | 104 | thm_countingCell_contains | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/GeometricSelectorScope.lean, Off/AxialIncidenceReading.lean, Off/TowerStageProducer.lean, Off/PassageArithmetic.lean, Off/HeightEventCell.lean, Off/PassageRoles.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat, countingaddress |
| Tower/CountingChain.lean | 138 | countingState | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/AxialIncidenceReading.lean, Off/EventChangeConstat.lean, Off/PassageArithmetic.lean, Off/HeightEventCell.lean, Off/PassageRoles.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | countingaddress, towerstateat |
| Tower/CountingChain.lean | 142 | thm_countingState_address | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/PassageArithmetic.lean, Off/PassageRoles.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | countingaddress, towerstateat |
| Tower/CountingChain.lean | 250 | chainAddress | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/SameRungCounting.lean, Off/ChainAddressWeldBoundary.lean, Off/OffGrammaticalProgression.lean, Off/PassageRoles.lean, Diagnostics/HeightAddressIndependence.lean, Terminal/ConditionalRH.lean | REJECT | chainaddress, countingaddress |
| Tower/CountingChain.lean | 253 | thm_chainState_address | UNDECIDED | Lexical match is not enough to establish a normative role. | Off/OffGrammaticalProgression.lean, Off/PassageRoles.lean | DO_NOT_PORT | chainaddress |
| Tower/CountingChain.lean | 329 | thm_contactPlusAt_eq | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/PassageTravel.lean, Off/SameRungCounting.lean, Off/GeometricSelectorScope.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactplusat |
| Tower/CountingChain.lean | 337 | thm_contactPlusAt_mono | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/PassageTravel.lean, Off/PassageDichotomy.lean, Off/OrientedCell.lean, Off/GeometricSelectorScope.lean, Off/MirrorOrientation.lean, Off/AxialIncidenceReading.lean (+3) | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactplusat |
| Tower/CountingChain.lean | 357 | thm_sameHeight_contactPlus_lt | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/PassageTravel.lean, Off/PassageDichotomy.lean, Off/SameRungCounting.lean, Off/OrientedCell.lean, Off/MirrorOrientation.lean, Off/EventChangeContradiction.lean (+3) | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | barreau, contactplusat |
| Tower/CountingChain.lean | 375 | thm_sameHeight_chain_addressAdvance | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/ChainAddressWeldBoundary.lean, Off/OffGrammaticalProgression.lean, Off/PassageRoles.lean, Diagnostics/HeightAddressIndependence.lean, Terminal/ConditionalRH.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | barreau, chainaddress, contactplusat |
| Tower/CountingChain.lean | 391 | thm_sameHeight_chain_notSameRung | CONTAMINATED | Uses a local-stage/read/travel object as passage semantics, excluded by the active masters. | Off/SameRungCounting.lean | REJECT | samerung |
| Tower/SelectedState.lean | 26 | thm_memberAnchorReal_pos | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Tower/M9AuthenticContacts.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | barreau |
| Tower/SelectedState.lean | 56 | thm_selectedAddress_unique | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Tower/M9AuthenticContacts.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | towerstateat |
| Tower/SelectedState.lean | 78 | selectedState | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/PassageRoles.lean, Tower/M9AuthenticContacts.lean, Diagnostics/M9AuthenticClosure.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | towerstateat |
| Tower/SelectedState.lean | 81 | thm_selectedState_address | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | towerstateat |
| Tower/SelectedState.lean | 85 | thm_selectedState_contactMinus_le_anchor | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Tower/M9AuthenticContacts.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat |
| Tower/SelectedState.lean | 96 | thm_anchor_lt_selectedState_contactPlus | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Tower/M9AuthenticContacts.lean | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactplusat |
| Tower/SelectedState.lean | 125 | PCanonicalCellExitLaw | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | samerung |
| Tower/StateAddress.lean | 169 | thm_baseContacts_address | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | NONE | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat |
| Tower/StateAddress.lean | 190 | towerStateAt | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/PassageTravel.lean, Off/PassageDichotomy.lean, Off/SameRungCounting.lean, Off/OrientedCell.lean, Off/GeometricSelectorScope.lean, Off/MirrorOrientation.lean (+11) | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, contactplusat, towerstateat |
| Tower/StateAddress.lean | 212 | thm_towerStateAt_address | DEPENDENCY_ONLY | Useful algebraic/internal coordinate fact; it must not drive event progression. | Off/EventChangeContradiction.lean, Off/OffGrammaticalProgression.lean, Off/PassageRoles.lean, Event/TowerReading.lean, Tower/SelectedState.lean, Tower/CountingChain.lean (+1) | USE_ONLY_INSIDE_AUTHENTIC_CONSTRUCTION | contactminusat, towerstateat |
| Tower/TowerTravel.lean | 75 | thm_logRightVariation | UNDECIDED | Lexical match is not enough to establish a normative role. | NONE | DO_NOT_PORT | travel |
| Tower/TowerTravel.lean | 86 | thm_towerTravel_q_formula | UNDECIDED | Lexical match is not enough to establish a normative role. | NONE | DO_NOT_PORT | travel |

## Counts

- `KEEP_AUTHENTIC`: 0
- `CONTAMINATED`: 170
- `DEPENDENCY_ONLY`: 87
- `UNDECIDED`: 15
- `TOTAL`: 272


<!-- END EXACT SOURCE SNAPSHOT -->

</details>



---

# ARCHIVE DE PREUVE — Snapshot sémantique EXPECTED MINIMUM écrasé

> **Statut de cette annexe : SOURCE / TRACE, NON NORMATIVE PAR ELLE-MÊME.**
> Le corps normatif placé en tête du présent maître prévaut lorsqu'une ancienne directive
> d'implémentation a été réfutée ou remplacée. Le texte source est conservé intégralement
> pour empêcher toute nouvelle perte documentaire.

**Provenance :** formalization/RHV5Fresh/RHV5_STRATEGIE_SEMANTIQUE.md @ 2a33ee6b965abd76e377458f9629bb39be847dbd

<details>
<summary>Afficher la source intégrale</summary>

<!-- BEGIN EXACT SOURCE SNAPSHOT -->

# RHV5Fresh — MAÎTRE SÉMANTIQUE ACTIF — EXPECTED MINIMUM — 2026-09-21

## 0. Correction normative

La progression est universelle. Elle s'applique à tout couple authentique consécutif.
Aucun paramètre supplémentaire n'intervient dans la loi de progression.

La contradiction terminale doit être formulée uniquement à partir de l'événement attendu :

événement courant
→ événement suivant
→ occurrence première suivante
→ minimum primal attendu
→ minimum attendu au moins égal au prochain premier
→ les contacts de l'état courant n'atteignent pas ce minimum attendu
→ contradiction avec l'exigence que l'événement suivant soit réalisé.

## 1. Progression universelle

Pour tout couple authentique consécutif a,b :

EV(b) = succ(EV(a)).

Le raccord M^Z=M donne alors :

Occ(a) = p_n,
Occ(b) = p_(n+1),
p_n ≠ p_(n+1).

Cette progression ne dépend d'aucune propriété particulière de a ou b autre que leur consécutivité grammaticale.

## 2. Minimum primal attendu

La Tour de l'événement courant définit le premier premier strictement au-delà de son contact supérieur :

q_min(a) := nextCountedAnchor(canonicalState(a)).

Le théorème universel déjà compilé impose :

p_(n+1) ≤ q_min(a).

Donc l'événement attendu ne peut être antérieur au prochain premier.

De plus :

C⁺(a) < q_min(a).

Les contacts de l'état courant n'atteignent donc pas le minimum primal de l'événement suivant.

## 3. Forme terminale

La seule mâchoire arithmétique requise est :

EXPECTED_EVENT_MINIMUM:
p_(n+1) ≤ q_min(a).

avec :

CONTACT_BOUND:
C⁺(a) < q_min(a).

Le terminal ne doit introduire aucun autre critère de progression.

## 4. Théorèmes normatifs déjà compilés

- thm_trap_expectedMinimum
- thm_expectedMinimum_ge_nextPrime
- thm_expectedMinimum_cases
- thm_P2_consecutive_event_succ
- thm_passage_occurrence_succ
- thm_passage_occurrence_lt
- thm_canonical_nextAnchor_ge_occurrence
- thm_contactPlus_lt_nextCountedAnchor
- thm_nextCountedAnchor_minimal

## 5. Interdictions du terminal

Ne pas utiliser dans la route terminale :
- lecture de hauteur ;
- fibre comme condition de progression ;
- SAME-PRIME comme étape terminale ;
- orientation géométrique ;
- FORWARD/BACKWARD ;
- R-PASS ;
- Null_Z / Null_P ;
- conversion de gaps ;
- stage/reach/rung ;
- nouveau lecteur ou nouveau sélecteur ;
- nouvelle prémisse scientifique.

## 6. Statut

Le terminal RHV6 doit exposer directement la progression universelle et
EXPECTED_MINIMUM >= NEXT_PRIME. Aucun autre mécanisme ne doit être présenté comme source
de la progression.


<!-- END EXACT SOURCE SNAPSHOT -->

</details>



---

# ARCHIVE DE PREUVE — Snapshot mathématique EXPECTED MINIMUM écrasé

> **Statut de cette annexe : SOURCE / TRACE, NON NORMATIVE PAR ELLE-MÊME.**
> Le corps normatif placé en tête du présent maître prévaut lorsqu'une ancienne directive
> d'implémentation a été réfutée ou remplacée. Le texte source est conservé intégralement
> pour empêcher toute nouvelle perte documentaire.

**Provenance :** formalization/RHV5Fresh/RHV5_STRATEGIE_MATHEMATIQUE.md @ 2a33ee6b965abd76e377458f9629bb39be847dbd

<details>
<summary>Afficher la source intégrale</summary>

<!-- BEGIN EXACT SOURCE SNAPSHOT -->

# RHV5Fresh — MAÎTRE MATHÉMATIQUE — EXPECTED MINIMUM — 2026-09-21

## 1. Couple consécutif arbitraire

Soient a,b deux vrais membres consécutifs de la grammaire ordonnée.

Posons :

n := nZeroSourceIndex(a).

La reconstruction M^Z=M donne :

Occ(a)=p_n,
Occ(b)=p_(n+1).

Donc :

p_n < p_(n+1).

Cette loi vaut pour tout passage authentique consécutif.

## 2. Minimum attendu du prochain événement

Pour l'état canonique de a, définissons :

q_min(a) := nextCountedAnchor(canonicalState(a)).

Par définition arithmétique de nextCountedAnchor :

C⁺(a) < q_min(a),

et q_min(a) est minimal parmi les nombres premiers strictement au-delà de C⁺(a).

Le théorème compilé thm_canonical_nextAnchor_ge_occurrence, combiné à
Occ(b)=p_(n+1), donne :

p_(n+1) ≤ q_min(a).

Ainsi :

boxed( p_(n+1) ≤ q_min(a) ).

C'est la borne minimale de l'événement attendu.

## 3. Donnée de contradiction

Les deux faits à transporter au terminal sont uniquement :

p_(n+1) ≤ q_min(a),

et

C⁺(a) < q_min(a).

Aucun invariant supplémentaire n'est requis pour définir ou justifier la progression.

## 4. Théorèmes Lean correspondants

- thm_trap_expectedMinimum
- thm_expectedMinimum_ge_nextPrime
- thm_passage_occurrence_succ
- thm_canonical_nextAnchor_ge_occurrence
- thm_contactPlus_lt_nextCountedAnchor
- thm_nextCountedAnchor_minimal

La preuve terminale doit rester une composition de ces résultats universels.


<!-- END EXACT SOURCE SNAPSHOT -->

</details>



---

# ARCHIVE DE PREUVE — Snapshot Lean EXPECTED MINIMUM écrasé

> **Statut de cette annexe : SOURCE / TRACE, NON NORMATIVE PAR ELLE-MÊME.**
> Le corps normatif placé en tête du présent maître prévaut lorsqu'une ancienne directive
> d'implémentation a été réfutée ou remplacée. Le texte source est conservé intégralement
> pour empêcher toute nouvelle perte documentaire.

**Provenance :** formalization/RHV5Fresh/RHV5_STRATEGIE_LEAN.md @ 2a33ee6b965abd76e377458f9629bb39be847dbd

<details>
<summary>Afficher la source intégrale</summary>

<!-- BEGIN EXACT SOURCE SNAPSHOT -->

# RHV5Fresh — MAÎTRE LEAN ACTIF — EXPECTED MINIMUM — 2026-09-21

## 0. Route unique

La route terminale active est :

CONSECUTIVE_MEMBERS
→ EVENT_SUCCESSOR
→ OCCURRENCE_SUCCESSOR
→ NEXT_PRIME
→ EXPECTED_MINIMUM
→ EXPECTED_MINIMUM >= NEXT_PRIME
→ CONTACT_PLUS < EXPECTED_MINIMUM
→ TERMINAL.

Aucun paramètre de hauteur ne figure dans cette chaîne.

## 1. Producteur principal

Le producteur normatif est déjà compilé :

RHV5Fresh.thm_trap_expectedMinimum

Signature conceptuelle :

PZeroMembersConsecutive a b
→ EV(b)=succ(EV(a))
→ Occ(a)=p_n
→ Occ(b)=p_(n+1)
→ Occ(a)≠Occ(b)
→ Occ(b)≤q_min(a)
→ C⁺(a)<q_min(a)
→ minimalité de q_min(a).

Forme courte déjà compilée :

RHV5Fresh.thm_expectedMinimum_ge_nextPrime

qui produit exactement :

fnPrimeSuccessor(nZeroSourceIndex a)
  ≤ nextCountedAnchor(canonicalState a)

et

(canonicalState a).contactPlus
  < nextCountedAnchor(canonicalState a).

## 2. Progression universelle

À conserver dans le terminal :

- thm_P2_consecutive_event_succ
- thm_passage_occurrence_succ
- thm_passage_occurrence_lt
- thm_canonical_nextAnchor_ge_occurrence
- thm_contactPlus_lt_nextCountedAnchor
- thm_nextCountedAnchor_minimal
- thm_trap_expectedMinimum
- thm_expectedMinimum_ge_nextPrime
- thm_expectedMinimum_cases

## 3. À sortir de la route terminale

Ne pas importer ou citer comme source de progression :
- modules d'orientation ;
- R-PASS/nullité ;
- règles de lecture à étage/barreau ;
- toute loi dont la signature ajoute un paramètre autre que la consécutivité pour établir la progression.

Les fichiers historiques peuvent rester dans la bibliothèque s'ils sont nécessaires au build,
mais ils sont hors graphe terminal actif.

## 4. Surface RHV6 exigée

Le terminal RHV6 doit exposer :

UNIVERSAL_EVENT_SUCCESSOR
UNIVERSAL_OCCURRENCE_SUCCESSOR
EXPECTED_NEXT_PRIME
EXPECTED_MINIMUM_GE_NEXT_PRIME
CONTACT_PLUS_LT_EXPECTED_MINIMUM
EXPECTED_MINIMUM_MINIMAL

Le fichier Audit.lean ne doit importer que cette composition.

## 5. Validation

RH_FOUND=TRUE uniquement lorsqu'un terme final RiemannHypothesis compile sans prémisse
scientifique résiduelle.


## APPEND — 2026-09-21 — tentative SAME-PRIME sur 8d294e78

Directive utilisateur de cette session, prioritaire pour la tentative RHV6 :
STRICT_PRIME_SUCCESSION=PROVED
SAME_PRIME_MECHANISM=PROVED (lecture hauteur; lecture de contacts conditionnelle au comptage égal)
AUTHENTIC_SAME_PRIME_WELD=MISSING
EXPECTED_MINIMUM_TERMINAL_ROUTE=ABANDONED
OFF_SINGLETON_ENGAGED_EVENT_NE_PASSAGE_EVENT=NOT_REQUIRED
TERMINAL_CONTRADICTION=SAME_PRIME_AND_STRICT_PRIME_SUCCESSION

Le fichier Diagnostics/SamePrimeProvenance.lean vérifie les dépendances de sélection
et compose les deux lectures existantes sur les mêmes membres. Ce fichier est un
diagnostic, pas un producteur authentique ni un théorème RH.

heightEventState z = countingState z (heightEventPrime z) : le premier de hauteur
précède la cellule. selectedAddress dépend transitivement de memberMZOccurrence.
Ces constructions ne répondent donc pas au producteur indépendant demandé.
Le mécanisme sameRung n'est pas utilisé comme prémisse terminale.

Le raccord hauteur/membre équivaut exactement à nFibreLaterCount z = 0.
Le passage OFF extrait fournit une lecture membre différente de la lecture hauteur
pour son second membre. Aucune identification n'a été ajoutée comme hypothèse.
Le premier maillon non produit est la sélection authentique d'un état depuis le
membre sans premier cible, accompagnée de sa justification événementielle.
Classification C : aucune preuve de cette sélection et de cette justification
n'est donnée par les maîtres présents au HEAD de base. Aucun nouveau sélecteur.
Les maîtres sémantique et mathématique restent intacts; ils décrivent encore
EXPECTED MINIMUM. La présente tentative suit explicitement la nouvelle instruction
utilisateur, sans prétendre que ces documents prouvent une autre construction.


<!-- END EXACT SOURCE SNAPSHOT -->

</details>


---

# CORRECTION NORMATIVE TERMINALE — 2026-09-21 — EXPECTED/OBSERVED PRIME DIRECT

## Autorité de cette correction

Cette section est **normative et prioritaire** sur toute formulation antérieure incompatible du présent document concernant la contradiction terminale, notamment les routes :
`SAME-EVENT`, `SAME-PRIME`, `EVENT_OFF = 0`, `engagedEvent`, `receptionState`,
`syncState = receptionState`, nullité, hauteur, barreau, rung, stage ou collision artificielle.

Aucune ligne historique n'est supprimée : elle reste conservée comme trace de développement,
mais elle ne définit plus la fermeture terminale active.

La cascade scientifique active est désormais exclusivement :

```text
PROGRESSION PREMIÈRE UNIVERSELLE DÉJÀ PROUVÉE
        ↓
PREMIER MINIMUM ATTENDU
        │
        │       SECONDE TOUR DU ZÉRO OFF
        │                    ↓
        │          CONTACTS AUTHENTIQUES PROPRES
        │                    ↓
        │       COMPTAGE VON MANGOLDT / CHEBYSHEV
        │                    ↓
        │             PREMIER CONSTATÉ
        │                    │
        └──────── COMPARAISON DIRECTE ────────┘
```

## 1. Progression universelle — mâchoire positive

Pour tout passage authentique auquel les règles de la grammaire s'appliquent, sans distinguer
ON et OFF dans la loi de progression, la première partie de la démonstration fixe une
progression première obligatoire.

Si `a` est l'événement courant, on note :

```text
p_min_attendu(a)
```

le premier minimal imposé par cette progression.

La seule conséquence terminale à conserver de la branche positive est :

```text
p_min_attendu(a) ≤ p_compté(b)
```

lorsque `b` est le véritable événement suivant et que `p_compté(b)` est le premier
effectivement lu par comptage aux contacts authentiques propres de sa Tour.

Cette inégalité ne peut jamais être obtenue en construisant les contacts de `b` depuis
`p_min_attendu`, depuis `Occ(b)`, depuis un rang cible, ni depuis un état de réception.

## 2. Lecture indépendante de la seconde Tour

La seconde Tour du couple OFF obéit exactement aux mêmes lois de Tour que toute autre Tour.

Sa lecture terminale doit être produite dans l'ordre causal :

```text
vrai zéro b
→ Tour propre de b
→ voyage propre de b
→ contacts authentiques propres de b
→ comptage Von Mangoldt/Chebyshev à ces contacts
→ premier constaté p_compté(b).
```

Le premier constaté est donc **sortie du comptage**, jamais entrée de la construction des
contacts.

Sont explicitement interdits pour produire cette lecture indépendante :

```text
occurrence b
memberMZOccurrence b
p_min_attendu
expectedMinimumPrime a
nextCountedAnchor comme cible de sélection
canonicalAddress construit depuis une occurrence
countingAddress construit depuis une occurrence
receptionState
chainState de réception
countingState b q avec q cible
tout état dont la cellule est choisie pour contenir d'avance le premier attendu.
```

## 3. Mâchoire OFF exacte

Pour le miroir OFF, la seconde Tour et ses contacts authentiques propres doivent être lus
avant toute comparaison au minimum attendu.

Le résultat terminal recherché est exactement :

```text
p_compté_aux_contacts_authentiques(b) < p_min_attendu(a).
```

C'est la traduction arithmétique de :

```text
la seconde Tour OFF n'atteint pas le premier minimal exigé
```

et non une égalité de premiers, non une égalité d'événements, non une nullité, non un
argument de hauteur.

## 4. Contradiction unique

Les mêmes règles universelles imposent simultanément :

```text
p_min_attendu(a) ≤ p_compté_aux_contacts_authentiques(b)
```

et la lecture OFF impose :

```text
p_compté_aux_contacts_authentiques(b) < p_min_attendu(a).
```

Donc :

```text
p_min_attendu(a)
≤ p_compté_aux_contacts_authentiques(b)
< p_min_attendu(a)
```

ce qui est impossible.

La contradiction terminale est donc **uniquement** une contradiction d'ordre sur deux
nombres premiers de la même histoire première, dont l'un est la borne minimale attendue et
l'autre la lecture effectivement comptée aux contacts authentiques de la seconde Tour.

## 5. Conséquence OFF → RH

La cascade finale est :

```text
OFF
→ seconde Tour authentique
→ contacts authentiques propres
→ comptage premier indépendant
→ p_compté < p_min_attendu
→ progression universelle : p_min_attendu ≤ p_compté
→ False
→ aucun zéro non trivial OFF
→ Re(ρ)=1/2 pour tout zéro non trivial
→ RiemannHypothesis.
```

## 6. Interdictions terminales renforcées

La fermeture active n'utilise pas :

```text
hauteur comme objet terminal
barreau / rung / stage comme objet terminal
nullité
R-PASS
SAME-PRIME
SAME-EVENT comme mécanisme de contradiction
engagedEvent
receptionState
syncState
égalité de deux états
égalité de deux cellules
contact = prime par définition
sélecteur construit depuis le premier attendu
sélecteur construit depuis l'occurrence reconstruite
nouvelle prémisse scientifique portant directement p_compté < p_min_attendu.
```

Des coordonnées techniques internes peuvent apparaître à l'intérieur d'une preuve de
construction des contacts authentiques, mais elles ne sont jamais des données sémantiques
de la contradiction.

## 7. Statut documentaire et statut Lean

```text
TERMINAL_SEMANTIC_ROUTE=DIRECT_EXPECTED_VS_COUNTED_PRIME
EXPECTED_MINIMUM_ROLE=TERMINAL_CORE
OBSERVED_PRIME_SOURCE=VON_MANGOLDT_CHEBYSHEV_COUNT_AT_AUTHENTIC_CONTACTS
OFF_TERMINAL_TARGET=p_counted < p_expected_min
PROGRESSION_TERMINAL_TARGET=p_expected_min <= p_counted
TERMINAL_CONTRADICTION=p_expected_min <= p_counted < p_expected_min
SAME_PRIME_TERMINAL=REJECTED
SAME_EVENT_TERMINAL=REJECTED
RECEPTION_STATE_TERMINAL=REJECTED
HEIGHT_TERMINAL=REJECTED
NULLITY_TERMINAL=REJECTED
NEW_SCIENTIFIC_PREMISE=FORBIDDEN
```

Cette section fixe la **bonne conclusion en cascade**. Elle ne déclare
`RH_FOUND=true` que lorsqu'un terme Lean inconditionnel de type `RiemannHypothesis`
compile effectivement.
