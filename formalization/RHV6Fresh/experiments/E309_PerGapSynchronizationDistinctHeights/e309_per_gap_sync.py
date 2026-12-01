#!/usr/bin/env python3
"""E309 (auteur, 2026-10-15) — étude de synchronisation REFAITE, écart par écart, sans aucun OFF à la hauteur d'un ON.

Règles de l'auteur appliquées :
  * la synchronisation est obligatoire sur CHAQUE écart premier et à CHAQUE saut (redémarrage) ; un seul écart raté suffit ;
  * aucune compensation : on ne réajuste jamais les autres zéros ; aucune normalisation ; signal exact du canal J,
    b_ρ(x) = −2 Re Ei(ρ log x), facteur radial x^{β−1} conservé ;
  * un OFF ne peut pas avoir la hauteur d'un ON : toute configuration fabriquée est placée à une hauteur DISTINCTE de toutes
    les hauteurs de ζ (milieu de deux zéros consécutifs), vérifiée ; les expériences antérieures qui plaçaient un OFF à la
    hauteur d'un ON sont retirées (inventaire séparé).
Portée : la famille authentique (5000 zéros d'Odlyzko, tous ON) est la seule vraie ; toute autre configuration est fabriquée
(ON ou OFF). Un écart raté par une configuration fabriquée montre qu'elle est fausse, il ne dit rien de plus.
"""
from pathlib import Path
import csv, json, math, time, sys
import numpy as np
from scipy.special import expi, exp1
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

T0 = time.time()
HERE = Path(__file__).resolve().parent
EXP = HERE.parent
FIG = HERE / 'figures'
ODL = np.loadtxt(EXP / 'data' / 'odlyzko_zeros1_first5000.txt')
NZ = len(ODL)
checks = []


def check(name, ok, detail=''):
    checks.append({'name': name, 'result': 'PASS' if ok else 'FAIL', 'detail': str(detail)})
    print(('PASS ' if ok else 'FAIL ') + name + ' :: ' + str(detail)[:300], flush=True)


def run(X_MAX):
    sv = np.ones(X_MAX + 200, bool); sv[:2] = False
    for p in range(2, math.isqrt(len(sv)) + 1):
        if sv[p]:
            sv[p * p::p] = False
    PR = np.flatnonzero(sv)
    PRX = PR[PR <= X_MAX]
    EV = []
    for p in PR:
        qq, k = int(p), 1
        while qq <= X_MAX + 200:
            EV.append((qq, 1.0 / k)); qq *= int(p); k += 1
    EVX = np.array([e[0] for e in EV], float); EVW = np.array([e[1] for e in EV])
    J0 = lambda x: (np.atleast_1d(x)[:, None] > EVX[None, :]) @ EVW
    C = lambda x: -math.log(2) + np.sum(exp1(2 * np.arange(1, 401)[:, None] * np.log(x)[None, :]), axis=0)
    b = lambda rho, x: -2 * np.real(expi(np.atleast_1d(rho)[:, None] * np.log(x)[None, :]))
    gaps = [(int(PR[n]), int(PR[n + 1])) for n in range(len(PRX))]
    DEL = lambda p, q: 0.25 if q - p == 1 else 0.5
    A = np.array([p + DEL(p, q) for p, q in gaps]); B = np.array([q - DEL(p, q) for p, q in gaps])
    JL = np.array([p - (0.25 if p <= 3 else 0.5) for p in PRX]); JR = np.array([p + (0.25 if p <= 3 else 0.5) for p in PRX])
    pts = np.unique(np.concatenate([A, B, JL, JR])); ix = {v: i for i, v in enumerate(pts)}
    iA, iB = np.array([ix[v] for v in A]), np.array([ix[v] for v in B])
    iL, iR = np.array([ix[v] for v in JL]), np.array([ix[v] for v in JR])
    need = J0(pts) - expi(np.log(pts)) - C(pts)
    cumN = {}
    acc = np.zeros(len(pts)); done = 0
    for N in (300, 1000, 2000, NZ):
        for j0 in range(done, N, 500):
            acc += b(0.5 + 1j * ODL[j0:min(j0 + 500, N)], pts).sum(0)
        done = N; cumN[N] = acc.copy()
    Dint = need[iB] - need[iA]; Djmp = need[iR] - need[iL]
    gib = lambda x: (EVW[None, :] / (math.pi * ODL[-1] * np.abs(np.log(np.atleast_1d(x))[:, None] - np.log(EVX)[None, :]))).sum(1)
    sc_i = gib(A) + gib(B); sc_j = gib(JL) + gib(JR)
    r_i = Dint - (cumN[NZ][iB] - cumN[NZ][iA]); r_j = Djmp - (cumN[NZ][iR] - cumN[NZ][iL])
    return dict(PRX=PRX, gaps=gaps, A=A, B=B, pts=pts, iA=iA, iB=iB, iL=iL, iR=iR, b=b, cumN=cumN, Dint=Dint, Djmp=Djmp,
                sc_i=sc_i, sc_j=sc_j, r_i=r_i, r_j=r_j)


rows_summary = []
for X in (1000, 10000):
    R = run(X)
    ng, nj = len(R['gaps']), len(R['PRX'])
    miss_i = np.abs(R['r_i']) > R['sc_i']; miss_j = np.abs(R['r_j']) > R['sc_j']
    check(f'X{X}_authentic_every_gap_synchronized', not miss_i.any() and not miss_j.any(),
          f'famille authentique (5000 zéros ON) : intérieurs hors échelle de troncature {miss_i.sum()}/{ng}, sauts {miss_j.sum()}/{nj} ; '
          f'rapport max résidu/échelle {max(np.max(np.abs(R["r_i"]) / R["sc_i"]), np.max(np.abs(R["r_j"]) / R["sc_j"])):.2f}')
    med = [np.median(np.abs(R['Dint'] - (R['cumN'][N][R['iB']] - R['cumN'][N][R['iA']]))) for N in (300, 1000, 2000, NZ)]
    check(f'X{X}_residual_shrinks_with_N', all(med[k] > med[k + 1] for k in range(3)),
          'résidu médian par écart, N = 300/1000/2000/5000 : ' + ' → '.join(f'{v:.2e}' for v in med))
    # configurations fabriquées, toutes à des hauteurs DISTINCTES des hauteurs de ζ
    confs = []
    for k in (1, 10, 100):
        Tm = 0.5 * (ODL[k - 1] + ODL[k])
        for d in (0.0, 0.05, 0.1, 0.25):
            confs.append((f'insertion_k{k}_d{d}', 'insertion', Tm, d, None))
    for d in (0.05, 0.1, 0.25):
        Tm = 0.5 * (ODL[0] + ODL[1])
        confs.append((f'deplacement_rho1_vers_T{Tm:.3f}_d{d}', 'déplacement', Tm, d, 0))
    hmin = min(np.min(np.abs(ODL - c[2])) for c in confs)
    check(f'X{X}_no_fabricated_height_equals_zeta_height', hmin > 0.1,
          f'distance minimale entre une hauteur fabriquée et toutes les hauteurs de ζ : {hmin:.3f}')
    for name, kind, Tm, d, rem in confs:
        add = (0.5 * (R['b']((0.5 - d) + 1j * Tm, R['pts']) + R['b']((0.5 + d) + 1j * Tm, R['pts']))[0] if d > 0
               else R['b'](0.5 + 1j * Tm, R['pts'])[0])
        if rem is not None:
            add = add - R['b'](0.5 + 1j * ODL[rem], R['pts'])[0]
        tot = R['cumN'][NZ] + add
        ri = R['Dint'] - (tot[R['iB']] - tot[R['iA']]); rj = R['Djmp'] - (tot[R['iR']] - tot[R['iL']])
        mi = np.abs(ri) > R['sc_i']; mj = np.abs(rj) > R['sc_j']
        di = add[R['iB']] - add[R['iA']]; dj = add[R['iR']] - add[R['iL']]
        first = int(np.argmax(mi)) if mi.any() else -1
        rows_summary.append([X, name, kind, f'{Tm:.6f}', d, 'ON fabriqué' if d == 0 else 'OFF fabriqué', int(mi.sum()), ng,
                             int(mj.sum()), nj, R['gaps'][first] if first >= 0 else '', int((np.abs(di) > 0).sum()),
                             f'{np.median(np.abs(di)):.3e}', f'{np.median(R["sc_i"]):.3e}'])
        check(f'X{X}_{name}_misses_gaps', mi.any() or mj.any(),
              f'{"OFF" if d > 0 else "ON"} fabriqué à la hauteur {Tm:.3f} ({kind}) : écarts ratés {mi.sum()}/{ng}, sauts ratés {mj.sum()}/{nj}, '
              f'premier écart raté {R["gaps"][first] if first >= 0 else "aucun"} ; défaut non nul sur {(np.abs(di) > 0).sum()}/{ng} écarts')
    if X == 1000:
        u = np.log((R['A'] + R['B']) / 2)
        f_, ax = plt.subplots(2, 1, figsize=(12, 8), sharex=True)
        ax[0].semilogy(u, np.abs(R['r_i']), color='#222222', lw=0.8, label='famille authentique, 5000 zéros ON')
        ax[0].semilogy(u, R['sc_i'], color='#888888', lw=0.6, ls='--', label='échelle de troncature (Gibbs)')
        for (name, kind, Tm, d, rem), c in zip([confs[1], confs[3], confs[-1]], ['#e3b23c', '#d9822b', '#b22222']):
            add = 0.5 * (R['b']((0.5 - d) + 1j * Tm, R['pts']) + R['b']((0.5 + d) + 1j * Tm, R['pts']))[0]
            if rem is not None:
                add = add - R['b'](0.5 + 1j * ODL[rem], R['pts'])[0]
            tot = R['cumN'][NZ] + add
            ax[0].semilogy(u, np.abs(R['Dint'] - (tot[R['iB']] - tot[R['iA']])), color=c, lw=0.7, label=f'{name} (fabriqué)')
        ax[0].set_ylabel('|résidu| sur chaque écart'); ax[0].legend(fontsize=7)
        ax[1].plot(u, R['Dint'], '.', ms=2, color='#2e8b57', label='demande des premiers sur chaque écart')
        ax[1].plot(u, R['cumN'][NZ][R['iB']] - R['cumN'][NZ][R['iA']], '-', lw=0.6, color='#222222', label='réponse des 5000 zéros ON')
        ax[1].set_xlabel('log x au milieu de l’écart'); ax[1].legend(fontsize=7)
        f_.suptitle('E309 — synchronisation écart par écart (x ≤ 1000), hauteurs fabriquées toutes distinctes de celles de ζ')
        f_.tight_layout(); f_.savefig(FIG / 'e309_per_gap.png', dpi=130); plt.close(f_)

with open(HERE / 'e309_configurations.csv', 'w', newline='') as f:
    w = csv.writer(f)
    w.writerow(['X', 'configuration', 'nature', 'hauteur', 'd', 'statut', 'ecarts_rates', 'ecarts', 'sauts_rates', 'sauts',
                'premier_ecart_rate', 'ecarts_defaut_non_nul', 'defaut_median', 'echelle_mediane'])
    w.writerows(rows_summary)
summary = {'checks_pass': sum(c['result'] == 'PASS' for c in checks), 'checks_fail': sum(c['result'] == 'FAIL' for c in checks),
           'runtime_s': round(time.time() - T0, 1), 'checks': checks}
(HERE / 'e309_checks.json').write_text(json.dumps(summary, ensure_ascii=False, indent=1))
print(f"\n{summary['checks_pass']} PASS, {summary['checks_fail']} FAIL, {summary['runtime_s']} s")
