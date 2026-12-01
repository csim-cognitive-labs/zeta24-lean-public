# E340 — Audit de fenêtre 12/24/36 écarts dans le plan du comptage

Exécution : 18 octobre 2026. **Statut : contrôle direct, NON inversion premiers → zéros, NON preuve RH.**

## Fenêtre choisie
36 écarts consécutifs, de 2→3 à 151→157 ; préfixes 12 (fin 41) et 24 (fin 97). Ce choix **n'est pas certifié** comme fenêtre complète de méta-pattern de la grammaire RHV6Fresh. L'étape suivante exige de vérifier ses frontières canoniques avant d'effectuer une inversion.

## Formules
Zéros certifiés fournis uniquement pour le **contrôle direct** : ρ_j = 1/2 + i T_j, avec T = 14.134725141734693, 21.022039638771555, 25.01085758014569.

J₀(x) = Σ_{p^k<x}1/k + 1/2 Σ_{p^k=x}1/k.
F(x) = li(x) − log(2) + ∫_x^∞dt/[t(t²−1)log t].
d_{j,n} = −2 Re(Ei(ρ_j log p_{n+1}) − Ei(ρ_j log p_n)).
D_n = J₀(p_{n+1}) − J₀(p_n) − [F(p_{n+1}) − F(p_n)].
R_n = D_n − Σ_{j=1}³ d_{j,n}.

## Mesures exécutées
| Écarts | Dernier premier | RMS R_n | max abs R_n | abs(d1)>abs(d2) | abs(d1)>abs(d3) |
|---:|---:|---:|---:|---:|---:|
| 12 | 41 | 0.169879174 | 0.346403638 | 8/12 | 8/12 |
| 24 | 97 | 0.272703418 | 0.661435687 | 14/24 | 13/24 |
| 36 | 157 | 0.346404304 | 1.031446410 | 20/36 | 21/36 |

## Audit des théorèmes
- `SpectralUniqueness.lean` : unicité de la **représentation spectrale exacte complète**, pas d'un modèle tronqué ajusté sur 36 écarts.
- `AmplitudeStableSynchronization.lean` : amplitude stable entre arrivées ⇔ même β ; sa loi universelle sous ancre ⇔ RH, pas une prémisse.
- `e218_e223_rapport_mathematique.md` : `onLine_amplitude_hierarchy` assure la hiérarchie individuelle des amplitudes ON, pas la domination signée ou intégrée sur chaque écart. Les amplitudes relatives de densité ON sont |ρ1|/|ρ2|=0.672606809 et |ρ1|/|ρ3|=0.565384069.
- `E221` : compensation sur fenêtre finie possible ; pas de contradiction avec la non-insertion dans la famille authentique complète.

## Critère de passage vers l'inversion
**NON SATISFAIT.** (1) Aucune certification que les 36 écarts forment un méta-pattern complet. (2) Le complément spectral n'est pas borné indépendamment par le champ arithmétique. (3) L'identifiabilité de trois couples (T,β) sur ces écarts n'est pas établie. (4) La mesure directe utilise les zéros certifiés en entrée.

Ne pas inférer β=1/2 ni entreprendre une inversion de ces 36 écarts en leur attribuant le complément. Il faut d'abord définir la frontière grammaticale et construire un estimateur du reste qui n'utilise pas les paramètres cibles.
