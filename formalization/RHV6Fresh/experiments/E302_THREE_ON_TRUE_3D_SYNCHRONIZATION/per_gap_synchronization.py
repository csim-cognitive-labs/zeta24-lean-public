#!/usr/bin/env python3
"""E302 (correction de l'auteur, 2026-10-14) — synchronisation ÉCART PAR ÉCART, signal exact, β conservé.

Correction demandée : la synchronisation doit être PRÉSENTE sur chaque écart premier, puis redémarrer au premier suivant
(saut du comptage), et suivre ainsi TOUS les écarts ; la mesure globale (RMS sur toute la plage, S4 de three_on_3d.py) ne le
montrait pas. Ici, pour chaque écart [p_n, p_{n+1}] (x ≤ 1000) :

  * demande intérieure  D_n = Δ(J₀ − li − C) sur [p_n + δ, p_{n+1} − δ]  (puissances de premiers intérieures incluses) ;
  * demande au saut     S_n = Δ(J₀ − li − C) sur [p − δ, p + δ]        (redémarrage : saut 1 de J₀ en p) ;
  * réponse de chaque Tour, SIGNAL EXACT du canal J : b_ρ(x) = −2 Re Ei(ρ log x), dont la dérivée est la forme de l'auteur
    −2 x^{β−1} cos(T log x)/log x ... (vérifiée par quadrature) : le facteur radial x^{β−1} n'est jamais normalisé ;
  * réponse collective avec 3, 300, 5000 zéros, résidu de troncature écart par écart.

Contrôle hypothétique demandé par l'auteur (« ce n'est pas le cas d'un OFF ») : le premier zéro est REMPLACÉ par la paire
miroir 1/2 ± d + iT₁ à poids ½ chacun (égale au zéro ON pour d = 0 : seul l'effet radial est mesuré), les 4999 autres zéros
conservés. Portée : c'est un remplacement dans la famille authentique (théorème compilé `replacement_not_reconstruct`),
pas un zéro hors ligne authentique. Aucune conclusion sur RH.
"""
from pathlib import Path
import csv, json, math, time, sys
import numpy as np
from scipy.special import expi, exp1
from scipy.integrate import quad
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import plotly.graph_objects as go

T0 = time.time()
HERE = Path(__file__).resolve().parent
EXP = HERE.parent
FIG = HERE / 'figures'
X_MAX = 1000
ODL = np.loadtxt(EXP / 'data' / 'odlyzko_zeros1_first5000.txt')
NZ = len(ODL)
checks = []


def check(name, ok, detail=''):
    checks.append({'name': name, 'result': 'PASS' if ok else 'FAIL', 'detail': str(detail)})
    print(('PASS ' if ok else 'FAIL ') + name + ' :: ' + str(detail)[:200], flush=True)


sv = np.ones(X_MAX + 200, bool); sv[:2] = False
for p in range(2, math.isqrt(len(sv)) + 1):
    if sv[p]:
        sv[p * p::p] = False
PR = np.flatnonzero(sv)
PRX = PR[PR <= X_MAX]
EV = []                                              # puissances de premiers p^k, poids 1/k
for p in PR:
    qq, k = int(p), 1
    while qq <= X_MAX + 200:
        EV.append((qq, 1.0 / k)); qq *= int(p); k += 1
EVX = np.array([e[0] for e in EV], float); EVW = np.array([e[1] for e in EV])


def J0(x):
    x = np.atleast_1d(np.asarray(x, float))
    return (x[:, None] > EVX[None, :]) @ EVW          # points d'évaluation jamais sur un saut


def Ccorr(x, K=400):
    x = np.atleast_1d(np.asarray(x, float))
    return -math.log(2) + np.sum(exp1(2 * np.arange(1, K + 1)[:, None] * np.log(x)[None, :]), axis=0)


def b_of(rho, x):
    """contribution exacte du canal J d'un zéro ρ et de son conjugué : −2 Re Ei(ρ log x) (aucune normalisation)."""
    rho = np.atleast_1d(rho)
    return -2 * np.real(expi(rho[:, None] * np.log(x)[None, :]))


# ---- points : bords intérieurs de chaque écart et bords de chaque saut -------------------------------------------
gaps = [(int(PR[n]), int(PR[n + 1])) for n in range(len(PRX))]
DEL = lambda p, q: 0.25 if q - p == 1 else 0.5
A = np.array([p + DEL(p, q) for p, q in gaps]); B = np.array([q - DEL(p, q) for p, q in gaps])
JL = np.array([p - (0.25 if p <= 3 else 0.5) for p in PRX]); JR = np.array([p + (0.25 if p <= 3 else 0.5) for p in PRX])
pts = np.unique(np.concatenate([A, B, JL, JR]))
ix = {v: i for i, v in enumerate(pts)}
iA, iB = np.array([ix[v] for v in A]), np.array([ix[v] for v in B])
iL, iR = np.array([ix[v] for v in JL]), np.array([ix[v] for v in JR])

need = J0(pts) - expi(np.log(pts)) - Ccorr(pts)            # ce que la somme sur les zéros doit fournir en chaque point
bON = np.zeros((NZ, len(pts)))
for j0 in range(0, NZ, 500):
    bON[j0:j0 + 500] = b_of(0.5 + 1j * ODL[j0:j0 + 500], pts)
cum = {N: bON[:N].sum(0) for N in (1, 2, 3, 300, 1000, 2000, NZ)}

# ---- forme de l'auteur : dérivée −2 x^{β−1} cos(T log x − 0)/log x ... vérifiée par quadrature sur des écarts ------------
def author_integrand(t, beta, T):
    return -2 * t ** (beta - 1) * math.cos(T * math.log(t)) / math.log(t)


err_q = 0.0
for beta in (0.5, 0.25, 0.75):
    for (p, q) in [(2, 3), (23, 29), (113, 127), (887, 907)]:
        rho = beta + 1j * ODL[0]
        lhs = quad(author_integrand, p, q, args=(beta, ODL[0]), limit=400, epsabs=1e-13, epsrel=1e-12)[0]
        rhs = float(b_of(rho, np.array([float(q)]))[0, 0] - b_of(rho, np.array([float(p)]))[0, 0])
        err_q = max(err_q, abs(lhs - rhs))
check('exact_gap_contribution_keeps_beta', err_q < 1e-8,
      f'Δb_ρ(écart) = −2∫ t^(β−1) cos(T log t)/log t dt pour β = 1/4, 1/2, 3/4 (écart max {err_q:.1e}) : facteur radial t^(β−1) conservé')
# sensibilité radiale de la contribution sur chaque écart (théorème A compilé : density_radial_injective)
h = 1e-5
dB = (b_of(0.5 + h + 1j * ODL[0], pts) - b_of(0.5 - h + 1j * ODL[0], pts))[0] / (2 * h)
dgap = dB[iB] - dB[iA]
check('gap_contribution_reads_beta', np.all(np.abs(dgap) > 0), f'∂Δb₁/∂β ≠ 0 sur {np.sum(np.abs(dgap) > 0)}/{len(gaps)} écarts (min {np.min(np.abs(dgap)):.2e})')

# ---- synchronisation écart par écart (ON, famille authentique) ------------------------------------------------------
Dint = need[iB] - need[iA]; Djmp = need[iR] - need[iL]
own = {j: bON[j][iB] - bON[j][iA] for j in range(3)}
rows = []
res = {}
for N in (3, 300, NZ):
    res[N] = (Dint - (cum[N][iB] - cum[N][iA]), Djmp - (cum[N][iR] - cum[N][iL]))
present = all(np.all(np.abs(own[j]) > 0) for j in range(3))
check('each_tower_present_on_every_gap', present, 'chaque Tour ON apporte une contribution non nulle sur chacun des ' + str(len(gaps)) + ' écarts')
r_int, r_jmp = res[NZ]
# échelle de troncature : à N zéros, une somme tronquée lisse chaque saut sur une largeur relative 1/T_N en log x ; à la distance δ
# de chaque saut e = p^k (poids w_e) le reste de Gibbs est d'ordre w_e/(π T_N |log x − log e|). Propriété de la TRONCATURE.
dA = np.array([DEL(p, q) for p, q in gaps])
def gibbs(x):                                   # Σ des restes de Gibbs de TOUS les sauts p^k (poids 1/k) : Σ w/(π T_N |log x − log p^k|)
    return (EVW[None, :] / (math.pi * ODL[-1] * np.abs(np.log(np.atleast_1d(x))[:, None] - np.log(EVX)[None, :]))).sum(1)


scale_i = gibbs(A) + gibbs(B); scale_j = gibbs(JL) + gibbs(JR)
sign_ok = np.mean(np.sign(cum[NZ][iB] - cum[NZ][iA]) == np.sign(Dint))
check('gap_interiors_followed_5000', np.all(np.abs(r_int) <= scale_i) and sign_ok == 1.0,
      f'intérieurs : |résidu| ≤ échelle de Gibbs Σ_e w_e/(πT_N|log x − log e|) aux deux bords sur {np.sum(np.abs(r_int) <= scale_i)}/{len(gaps)} écarts (rapport max {np.max(np.abs(r_int) / scale_i):.2f}) ; '
      f'|résidu| médian {np.median(np.abs(r_int)):.1e} contre |demande| médiane {np.median(np.abs(Dint)):.3f} ; signe suivi sur {sign_ok * 100:.0f} % des écarts')
check('jumps_restart_5000', np.all(np.abs(r_jmp) <= scale_j),
      f'sauts (redémarrage en chaque premier) : |résidu| ≤ échelle de Gibbs Σ_e w_e/(πT_N|log x − log e|) aux deux bords sur {np.sum(np.abs(r_jmp) <= scale_j)}/{len(PRX)} ; demande médiane {np.median(Djmp):.3f}')
band = [(2, 30), (30, 100), (100, 300), (300, 1001)]
tab = []
for lo, hi in band:
    m = (A >= lo) & (A < hi)
    tab.append((lo, hi, [float(np.median(np.abs(Dint[m] - (cum[N][iB] - cum[N][iA])[m]))) for N in (1000, 2000, NZ)]))
dec = all(t[2][0] > t[2][1] > t[2][2] for t in tab)
check('per_gap_residual_shrinks_with_N_every_band', dec,
      ' ; '.join(f'[{lo},{hi}[ N=1000/2000/5000 : ' + '/'.join(f'{v:.1e}' for v in t) for lo, hi, t in tab))
mono = [np.median(np.abs(res[N][0])) for N in (3, 300, NZ)] + [np.median(np.abs(res[N][1])) for N in (3, 300, NZ)]
check('per_gap_residual_decreases_with_N', mono[0] > mono[1] > mono[2] and mono[3] > mono[4] > mono[5],
      'résidu médian intérieurs 3/300/5000 : ' + ' → '.join(f'{v:.3e}' for v in mono[:3]) + ' ; sauts : ' + ' → '.join(f'{v:.3e}' for v in mono[3:]))

# ---- contrôle hypothétique : ρ₁ remplacé par la paire miroir 1/2 ± d + iT₁, poids ½ chacun ------------------------------
off = {}
for d in (0.05, 0.1, 0.25):
    pair = 0.5 * (b_of((0.5 - d) + 1j * ODL[0], pts) + b_of((0.5 + d) + 1j * ODL[0], pts))[0]
    defect = pair - bON[0]                                          # écart de la somme remplacée à la somme authentique
    tot = cum[NZ] + defect
    ri, rj = Dint - (tot[iB] - tot[iA]), Djmp - (tot[iR] - tot[iL])
    di, dj = defect[iB] - defect[iA], defect[iR] - defect[iL]
    beat_i = np.mean(np.abs(ri) > np.abs(r_int)); beat_j = np.mean(np.abs(rj) > np.abs(r_jmp))
    grow = np.abs(di) / np.abs(own[0])
    off[d] = dict(ri=ri, rj=rj, di=di, dj=dj, beat_i=beat_i, beat_j=beat_j, grow=grow)
    det_i = np.mean(np.abs(di) > np.abs(r_int)); det_j = np.mean(np.abs(dj) > np.abs(r_jmp))
    # limite N → ∞ (même complément pour les deux familles) : résidu ON → 0, résidu remplacé → −défaut, non nul sur chaque écart
    check(f'off_replacement_d{d}_never_restored', np.all(np.abs(di) > 0) and np.all(np.abs(dj) > 0),
          f'd = {d} : défaut du remplacement non nul sur {np.sum(np.abs(di) > 0)}/{len(gaps)} intérieurs et {np.sum(np.abs(dj) > 0)}/{len(PRX)} sauts '
          f'(résidu limite = −défaut ; ON : résidu limite 0) ; déjà plus grand que le résidu de troncature ON à 5000 zéros sur '
          f'{det_i * 100:.0f} % des intérieurs, {det_j * 100:.0f} % des sauts ; défaut/contribution propre médiane {np.median(grow):.3f}, '
          f'20 derniers écarts {grow[-20:].mean():.3f}')
d1 = off[0.1]['di']; d2 = off[0.05]['di']
ratio = np.median(np.abs(d1) / np.maximum(np.abs(d2), 1e-300))
check('off_defect_order_d2', 3.6 < ratio < 4.4, f'défaut(d = 0,1)/défaut(d = 0,05) médian {ratio:.3f} (ordre d², paire paire en d)')

for n, (p, q) in enumerate(gaps):
    rows.append([n + 1, p, q, q - p, f'{Dint[n]:.10g}', *[f'{own[j][n]:.10g}' for j in range(3)],
                 *[f'{res[N][0][n]:.6e}' for N in (3, 300, NZ)], f'{Djmp[n]:.10g}', *[f'{res[N][1][n]:.6e}' for N in (3, 300, NZ)],
                 *[f'{off[d]["ri"][n]:.6e}' for d in (0.05, 0.1, 0.25)], *[f'{off[d]["rj"][n]:.6e}' for d in (0.05, 0.1, 0.25)],
                 f'{dgap[n]:.6e}'])
with open(HERE / 'per_gap_synchronization.csv', 'w', newline='') as f:
    w = csv.writer(f)
    w.writerow(['n', 'p_n', 'p_n+1', 'g_n', 'demande_interieur', 'Db_Z1', 'Db_Z2', 'Db_Z3',
                'residu_int_N3', 'residu_int_N300', 'residu_int_N5000', 'demande_saut_en_p_n',
                'residu_saut_N3', 'residu_saut_N300', 'residu_saut_N5000',
                'residu_int_OFFhyp_d0.05', 'residu_int_OFFhyp_d0.1', 'residu_int_OFFhyp_d0.25',
                'residu_saut_OFFhyp_d0.05', 'residu_saut_OFFhyp_d0.1', 'residu_saut_OFFhyp_d0.25', 'dDb1_dbeta'])
    w.writerows(rows)

# ---- figure 8 : chaque écart, demande, réponse ON, réponse remplacée ----------------------------------------------------
u = np.log((A + B) / 2)
fig = go.Figure()
fig.add_trace(go.Scatter3d(x=u, y=0 * u, z=Dint, mode='markers', marker=dict(size=3, color='#2e8b57'), name='demande intérieure Δ(J₀ − li − C) (voie 0)'))
for j, c in enumerate(['#2a78b5', '#c4632b', '#6f4ea8']):
    fig.add_trace(go.Scatter3d(x=u, y=0 * u + j + 1, z=own[j], mode='lines+markers', marker=dict(size=2, color=c), line=dict(color=c, width=1),
                               name=f'Δb_{j+1} exact sur chaque écart (voie {j+1})'))
fig.add_trace(go.Scatter3d(x=u, y=0 * u + 4, z=cum[NZ][iB] - cum[NZ][iA], mode='markers', marker=dict(size=3, color='#222222'),
                           name='réponse des 5000 zéros (voie 4)'))
fig.add_trace(go.Scatter3d(x=u, y=0 * u + 5, z=r_int, mode='lines', line=dict(color='#222222', width=3), name='résidu ON 5000 (voie 5)'))
for d, c in ((0.1, '#d9822b'), (0.25, '#b22222')):
    fig.add_trace(go.Scatter3d(x=u, y=0 * u + 6, z=off[d]['ri'], mode='lines', line=dict(color=c, width=3),
                               name=f'résidu, ρ₁ remplacé par la paire 1/2 ± {d} (hypothétique, voie 6)'))
fig.update_layout(title='FIGURE 8 — synchronisation écart par écart (x ≤ 1000), signal exact du canal J. Repère PARAMÉTRÉ : (log x, voie, incrément).',
                  height=780, scene=dict(xaxis_title='u = log x au milieu de l’écart', yaxis_title='voie', zaxis_title='incrément (unités J)'))
fig.write_html(FIG / 'fig8_synchronisation_par_ecart.html', include_plotlyjs='directory')
f_, ax = plt.subplots(3, 1, figsize=(12, 10), sharex=True)
ax[0].plot(u, Dint, '.', color='#2e8b57', ms=3, label='demande'); ax[0].plot(u, cum[NZ][iB] - cum[NZ][iA], '-', color='#222222', lw=0.6, label='5000 zéros')
for j, c in enumerate(['#2a78b5', '#c4632b', '#6f4ea8']):
    ax[0].plot(u, own[j], '-', color=c, lw=0.6, label=f'Δb_{j+1}')
ax[0].legend(fontsize=7); ax[0].set_ylabel('intérieur d’écart')
ax[1].semilogy(u, np.abs(r_int), color='#222222', lw=0.7, label='ON 5000')
for d, c in ((0.05, '#e3b23c'), (0.1, '#d9822b'), (0.25, '#b22222')):
    ax[1].semilogy(u, np.abs(off[d]['ri']), color=c, lw=0.7, label=f'ρ₁ → paire 1/2 ± {d} (hyp.)')
ax[1].legend(fontsize=7); ax[1].set_ylabel('|résidu| intérieur')
ax[2].semilogy(np.log(PRX), np.abs(r_jmp), color='#222222', lw=0.7, label='ON 5000')
for d, c in ((0.05, '#e3b23c'), (0.1, '#d9822b'), (0.25, '#b22222')):
    ax[2].semilogy(np.log(PRX), np.abs(off[d]['rj']), color=c, lw=0.7, label=f'paire ± {d}')
ax[2].legend(fontsize=7); ax[2].set_ylabel('|résidu| au saut'); ax[2].set_xlabel('u = log x')
f_.suptitle('FIGURE 8 — synchronisation écart par écart puis redémarrage à chaque premier (x ≤ 1000)')
f_.tight_layout(); f_.savefig(FIG / 'fig8_synchronisation_par_ecart.png', dpi=130); f_.savefig(FIG / 'fig8_synchronisation_par_ecart.svg'); plt.close(f_)

summary = {'checks_pass': sum(c['result'] == 'PASS' for c in checks), 'checks_fail': sum(c['result'] == 'FAIL' for c in checks),
           'gaps': len(gaps), 'runtime_s': round(time.time() - T0, 1),
           'scope': 'ON authentique écart par écart ; contrôle OFF = remplacement hypothétique de ρ₁ dans la famille authentique, pas un zéro authentique',
           'checks': checks}
(HERE / 'per_gap_checks.json').write_text(json.dumps(summary, ensure_ascii=False, indent=1))
print(f"\n{summary['checks_pass']} PASS, {summary['checks_fail']} FAIL, {summary['runtime_s']} s")
sys.exit(1 if summary['checks_fail'] else 0)
