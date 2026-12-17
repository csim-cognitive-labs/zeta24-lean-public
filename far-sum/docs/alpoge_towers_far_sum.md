# Grande somme éloignée façon Alpöge, contexte Tours

Charles, 16 décembre 2026. Local, aucun push, RH non revendiquée.
Question : membre bas prisonnier, premières Tours mangent l'espace,
reste limité, limite de la somme d'Alpöge = Tour précédente ?
Utiliser la grande somme éloignée pour échapper aux compensations,
développer la même méthode dans le contexte Tours.

## Verdict simple

La grande somme éloignée fait bien le travail anti-compensation, et
c'est un vrai gain de méthode dans le contexte Tours. Mais elle ne
fabrique pas le plafond : elle le consomme. Ce qui empêche la preuve
n'est ni le prisonnier, ni l'espace mangé, ni les signes : c'est
l'absence d'un plafond d'énergie lointaine indépendant, l'équivalent
Tours de l'entrée thêta/moments d'Alpöge. La Tour précédente n'est pas
la limite : les autres Tours ensemble la dépassent largement.

## 1. Ce que la grande somme éloignée règle : les compensations

Énergie lointaine, fenêtre longue en u = log x, 200 premières Tours
exactes + queue modèle : termes croisés entre Tours (la compensation
des signes/phases) tombent à +0,69 % de l'énergie dès L = 7,6, +0,46 %
à L = 20, −0,30 % à L = 100, ~0 à L = 500. RMS fenêtre stable loin :
0,2044 (U=16, L=7,6), 0,2048 (U=100), 0,2050 (U=1000), 0,2053
(U=10000), contre budget famille 200 = 0,2051. En énergie, chaque Tour
paie son carré, positif : aucune compensation ne peut cacher une Tour
dans la grande somme. C'est exactement le geste d'Alpöge/Landau,
transposé : on ne lit plus un raccord, on lit un budget.

## 2. Espace mangé et reste : vrai, mais conditionnel au budget total

Budget variance total identifié (ON) 0,04620, RMS 0,21494. Première
Tour 21,6 % variance, 5 premières 47,0 %, 50 premières 80,3 %, 200
premières 91,1 %. Reste après 50 : RMS 0,095 ; queue après 200 : RMS
0,0643 (8,94 % variance). Les premières mangent l'espace, oui. Mais
« reste limité » = reste ≤ budget total − premières, et le budget
total est précisément le plafond à démontrer. Sans lui, l'espace mangé
ne borne rien : contre-modèle duplication première Tour (contacts,
enroulement, prisonnier inchangés, seule la sélection m=2 change) :
RMS 0,2371, +0,0221 au-dessus de l'identifié. Sélection alignée aux
signes m∈[0,2] : énergie RMS 0,3307. La grande somme transforme le
problème signes/compensation en problème sélection/multiplicité en
énergie — plus propre, pas résolu.

## 3. Prisonnier bas : vrai, et sans force loin

Paire OFF δ : membre bas décroît e^(−δu), membre haut croît e^(+δu),
énergie paire en cosh(2δu). Le prisonnier bas disparaît loin ; c'est
le membre haut qui domine la grande somme, exactement là où le
prisonnier ne dit rien (`lower_member_prisoner`,
`upper_member_escapes_iff`). La grande somme détecte l'évasion, elle
ne l'empêche pas : excès d'énergie OFF égal à toute la queue (0,00413)
à u = 63 (T=21, δ=0,01), 125 (T=50), 188 (T=100), 303 (T=320) ;
excès égal au budget total à u = 155, 238, 307, 423. δ=0,001 :
dix fois plus loin. À toute fenêtre finie, un δ assez petit est
invisible ; à fenêtre infinie, tout δ>0 finit par casser tout plafond
fixe — si le plafond est donné.

## 4. Tour précédente = limite ? Non

RMS première 0,1000, RMS autres 0,1903 (×1,90), somme amplitudes
autres/première 3,21. La limite de la grande somme n'est pas la Tour
précédente, c'est le budget total 0,21494, dont la première n'est que
21,6 %. Chez Alpöge non plus la limite n'est pas un terme précédent :
c'est un plafond sur la somme tordue entière, obtenu par thêta/
moments, extérieur à la somme des zéros.

## 5. Route nouvelle, précise

Conditionnel propre, maintenant énonçable en Tours : SI un plafond
d'énergie lointaine indépendant B existe pour la famille de Tours
(ou une famille tordue de Tours, analogue primeError_d), ALORS queue
≤ B − premières, duplication/sélection bornées, et tout OFF δ>0 est
exclu au-delà de l'horizon u(δ,T) ci-dessus. Manquant unique : B.
Côté premiers, B pour la somme non tordue équivaut RH (plafond ψ).
La route Alpöge-Tours à développer est donc : famille tordue de Tours
(caractères, analogue λ/primeError_d, facteur φ(M)=3840 déjà audité)
+ plafond d'énergie lointaine par moments/thêta dans le langage
contacts, puis transfert au membre prisonnier/évasion. Non fait à ce
jour ; c'est le chantier que la question ouvre.

Lean bookkeeping compilé sans sorry : `lean/FarSumBookkeeping.lean`
(queue ≤ budget − premières conditionnel, duplication dépasse,
énergie termes positifs). Script/résultats : `far_sum.py`,
`results.json`.
