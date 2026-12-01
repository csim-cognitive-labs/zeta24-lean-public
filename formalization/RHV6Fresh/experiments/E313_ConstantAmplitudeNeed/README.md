# E313 — besoin de synchronisation constant aux points de rencontre (2026-10-15)

Directive de l'auteur : « raffine et termine les expériences sur les premiers si nécessaire pour généraliser la démarche (T4c, T6 ;
conserver T4a–T4b et T5), puis formalise la contrainte mathématique correspondante sans présupposer l'amplitude recherchée.
L'amplitude attendue ne change pas, seule la fréquence change entre deux zéros. Le besoin de synchronisation reste constant à cause
des points de rencontre. »

Protocole (déclaré avant exécution, dans le script) : premiers seuls (poids Λ, X = 1e8), canal lissé démontré, échelle de la ligne ;
aucun zéro fabriqué, aucun signal synthétique à paramètre modifié ; douze raies, fréquences lues sur les premiers seuls (pic spectral ;
les hauteurs publiées ne servent qu'à nommer la raie) ; témoin ζ(s−δ)ζ(s+δ), δ = 0,1 (poids différents, contrôle).

## Résultats (`e313_run.log`, `e313_output.md`, `e313_metrics.json`, figure `e313_constant_amplitude_need.png`)

T4c PASS 12/12 (exposant du résidu minimal 0,5 sur la grille 0,30…0,70, résidu croissant de part et d'autre ; témoin > 0,5 sur 12/12, lu 0,575 pour une paire 1/2 ± 0,1 ajustée par un seul exposant) ; T6 : gain d'une paire libre à la même fréquence ≤ 1,8 % sur 12/12 (la fréquence n'apparaît pas deux fois), mais le second critère déclaré (amplitude totale < 1,5 × un signal) échoue sur 6/12 raies (4, 5, 7, 8, 9, 10 : 1,34 à 1,78, d̂ 0,07–0,10, coefficients mal conditionnés quand d̂ → 0) : T6 FAIL au sens déclaré ; T7a : rapport des besoins à deux rencontres consécutives 1 ± 0,002 sur 10/12 raies, 0,9947 et 0,9940 aux raies 9 et 10 (fenêtre), témoin 1,0046–1,018 (sous le rapport d'un signal unique à 1/2 + δ, paire lue par un exposant) : FAIL au seuil déclaré (0,005 et δπ/(2T)) sur les raies 9, 10 ; T7b PASS 12/12 (pente du besoin −0,0024 à +0,0021 ; témoin +0,078 à +0,083) ; T7c PASS 12/12 (espacement des rencontres = π/T à 0,1 %, besoin moyen = amplitude attendue à 5 %, 0,9991 à 1,048) ; T7d PASS (besoins attendus strictement décroissants d'une raie à la suivante). Fréquences lues sur les premiers seuls (pic spectral) ; 20 s.

Lecture : T4c généralise T4b à douze fréquences et à une grille fine : à chaque fréquence lue sur les premiers, une seule amplitude
est compatible avec la courbe, celle de la ligne, et le résidu croît avec l'écart dans les deux sens. T6 : la fréquence n'est pas
portée deux fois (gain d'une paire ≤ 1,8 %) ; le critère d'amplitude de la paire est mal conditionné quand la paire dégénère et
n'est pas conservé comme test. T7 : à chaque fréquence, le besoin aux points de rencontre est constant (rapport 1, pente nulle) ; d'une
fréquence à la suivante, seuls l'espacement des rencontres (π/T) et l'amplitude attendue changent, et celle-ci décroît ; le témoin a
un besoin croissant (+0,08 par unité de log x).

Portée : mesures finies ; rien n'est démontré par ce script. La contrainte correspondante est écrite en Lean sans présupposer
l'amplitude : `RHV6Fresh/Terminal/ConstantAmplitudeNeed.lean` (besoin constant ⟺ signal de la ligne ; entre deux besoins constants
seule la fréquence change ; deux rencontres où le besoin n'a pas diminué excluent un signal décroissant ; la loi quantifiée a la
force de RH). Le but de la chaîne est réduit à deux rencontres de la courbe des premiers, à la hauteur du zéro suivant, où le besoin
n'a pas diminué ; il reste ouvert. `e313_run_slow_partial.log` : premier passage (fréquence libre dans chaque ajustement), arrêté
après la première raie pour lenteur ; même résultat sur cette raie.
