# E325 — Triple conjoint (fréquence, rencontre lissée, amplitude) sur les écarts premiers

Canal LISSÉ (celui de la loi par écart démontrée en Lean) : `R(x) = Σ_{n<x} Λ(n)(1 − n/x) − fond`, formule explicite
`R(x) = Σ_ρ −m x^ρ/(ρ(ρ+1))`. Contribution d'un zéro (paire conjuguée comptée une fois) : `−2 x^β cos(T log x − θ_s)/(|ρ||ρ+1|)`,
`θ_s = arctan(T/β) + arctan(T/(β+1))`. Rencontres du terme lissé en `x = exp((θ_s + kπ)/T)`, distinctes des contacts bruts.

## Fichiers
- `e325_joint_gap_triple.py` : expérience (x ≤ 10^6, 78 329 écarts, 5000 zéros d'Odlyzko en contrôle, ~7 min). `e325_postprocess.py` : tableau des modes validés et lecture linéarisée de la rencontre.
- `results.json`, `results_postprocess.json`, `e325_output.md`, `e325_run.log`.
- Figures : `e325_T1_identity.png`, `e325_T2_beta_readings.png`, `e325_T3_meeting_amp.png`, `e325_T4_gap_by_gap.png`, `e325_beta_env_vs_meeting_errors.png`.

## Méthode
Lecture principale depuis les premiers seuls : `ΔR` sur chaque écart `[p_n, p_{n+1}]`. (a) Les fréquences sont lues par poursuite
gloutonne (base `x^{1/2+iT}` pour repérer `T`, sans lire `β`). (b) Ajustement conjoint des 20 modes, amplitudes complexes libres,
exposants `β_j` libres (2 paramètres : β, phase, `T` fixé) puis `T_j` aussi libres (3 paramètres). Le modèle est brut (`x^β`), aucune
normalisation par `√x` ; seul le poids `1/√x` des moindres carrés compense la croissance. La rencontre est lue par inversion de `θ_s(β,T)`
sur la phase ajustée (référence `x = 1`). Les zéros publiés ne servent qu'au contrôle (T1) et à la comparaison (T4, hauteurs). Aucun zéro fabriqué.

## Résultats (voir `e325_output.md`)
- T1 PASS : `ΔR` par écart = somme des 5000 zéros publiés + queue ; résidu relatif rms 5,5e-2 (écart seul), 2,9e-2 / 1,8e-2 / 1,0e-2 (fenêtres 12/24/36).
- T2 : sur 14 modes dont la fréquence lue est à moins de 0,2 d'une hauteur publiée, l'enveloppe donne `β` médian 0,508 (min 0,448, max 0,723 au rang 15, fréquence mal conditionnée) ; pour j ≤ 12 validés `|β − 1/2| ≤ 0,057`, σ formel 0,003–0,017. Le critère codé « max |β−1/2| < 0,1 sur 20 modes » est FAIL à cause des modes 2 et 20 (fréquences parasites de la poursuite, non validées) : le FAIL est conservé tel quel.
- T3 FAIL : la lecture par la rencontre n'est pas informative. `dθ_s/dβ ≈ −2/T` (0,14 à j=1, 0,02 à j=20) tandis que l'erreur de phase est `δT·log x` (≈ 0,013 rad pour `δT = 10^-3`) : le couplage T–phase noie `β` (σ_T de 0,3 à 25). L'accord enveloppe/rencontre à 2σ n'a lieu que pour 5 des 14 modes validés. (F) ne lit pas `β` (l'espacement des rencontres ne voit que `T`) ; `T` lu diffère du publié de 0,03 (médiane) à 0,3 (modes mal résolus).
- T4 PASS (j ≤ 3) : écart par écart, la contribution de ligne (`T` lu) s'éloigne du zéro publié de 0,06–0,2 (relatif), la lecture conjointe de 0,02–0,08 ; erreur d'abord portée par `δT·u`.

## Portée honnête
Mesure finie (x ≤ 10^6, résolution en `log x` ≈ 0,9 : la poursuite confond ou manque des fréquences au-delà de ~50), pas une dérivation. Le triple (F, C, A) est lu conjointement ; l'enveloppe est compatible avec `β = 1/2` aux rangs bien résolus, la rencontre lissée n'est pas assez sensible pour trancher à cette résolution. La loi quantifiée (`β = 1/2` pour tout zéro) a la force de RH. Le canal J (`li(x^ρ)`) n'est pas utilisé.
