# E397 : remesure de E396 (pente du couple seul pour reference) ; polynome de frequences aux rencontres ; grammaire aux rencontres.
# Specification : E397_PREREG.md (commit 9fb51c47). Aucun ajustement de part : chaque zero contribue exactement -2 Re(x^rho/(rho(rho+1))).
# Seule regression : pente log-log de resumes par bloc. M0 (jumeaux) d'abord ; echec -> exit(2), rien lu.
import numpy as np, math, mpmath, json, time, sys
from concurrent.futures import ThreadPoolExecutor
t0 = time.time(); X1 = 32_452_843; P0 = 200; NB = 8; LAST = (4, 5, 6, 7); SEED = 397
NTH = 8
Z1 = np.loadtxt('../data/odlyzko_zeros1_first5000.txt'); Z = np.loadtxt('../data/odlyzko_zeros6_2001052.txt')
assert len(Z1) == 5000 and len(Z) == 2001052 and np.all(np.diff(Z) > 0) and np.allclose(Z[:5000], Z1)
NZ = len(Z)
# ------------------------------------------------------------------ crible, somme lissee, fond, demande
N = X1 + 1; sv = np.ones(N, bool); sv[:2] = False
for i in range(2, int(N ** 0.5) + 1):
    if sv[i]: sv[i * i::i] = False
pr = np.nonzero(sv)[0]; del sv
Lam = np.zeros(N); Lam[pr] = np.log(pr)
for q0 in pr[pr <= int(N ** 0.5) + 1]:
    q = int(q0) * int(q0); lp = math.log(q0)
    while q < N: Lam[q] = lp; q *= int(q0)
A = np.cumsum(Lam); B = np.cumsum(np.arange(N, dtype=np.float64) * Lam); del Lam
c1 = float(mpmath.diff(mpmath.zeta, -1) / mpmath.zeta(-1))
def bg(x): return x / 2 - math.log(2 * math.pi) + c1 / x - sum(x ** (-2 * n - 2) / ((2 * n + 1) * (2 * n + 2)) for n in range(8))
def Rf(x):
    k = np.floor(x).astype(np.int64); return A[k] - B[k] / x - bg(x)
Pall = pr[pr >= P0]; p_i = Pall[:-1]; pn_i = Pall[1:]
p = p_i.astype(np.float64); pn = pn_i.astype(np.float64)
print('crible fait', len(Pall), 'premiers', round(time.time() - t0, 1), 's', flush=True)
edges = np.linspace(math.log(P0), math.log(X1), NB + 1)
blk_all = np.minimum(np.searchsorted(edges, np.log(pn), side='right') - 1, NB - 1)
NBLK = [int((blk_all == b).sum()) for b in range(NB)]
# ------------------------------------------------------------------ echantillons (graine 397), uniformes en rang DANS chaque bloc
rng = np.random.default_rng(SEED)
sel1 = []; BLK1 = []; RK1 = []
for b in range(NB):
    ib = np.nonzero(blk_all == b)[0]; n = min(200, len(ib))
    d = rng.choice(ib, n, replace=False); sel1.append(d); BLK1.append(np.full(n, b)); RK1.append(np.arange(n))
sel1 = np.concatenate(sel1); BLK1 = np.concatenate(BLK1); RK1 = np.concatenate(RK1)
X = pn[sel1]; LX = np.log(X); SQ = np.sqrt(X); M40 = RK1 < 40     # 40 premiers du tirage de chaque bloc : N = 2 001 052
Rlev = Rf(X) / SQ
sel2 = []; W2 = []
for b in range(NB):
    ib = np.nonzero(blk_all == b)[0]
    if b <= 5: d = ib; w = 1.0
    else: d = np.sort(rng.choice(ib, min(20000, len(ib)), replace=False)); w = len(ib) / len(d)
    sel2.append(d); W2.append(np.full(len(d), w))
BLK2 = np.concatenate([np.full(len(d), b) for b, d in enumerate(sel2)]); sel2 = np.concatenate(sel2); W2 = np.concatenate(W2)
X2 = pn[sel2]; LX2 = np.log(X2)
print('echantillon Q1', [int((BLK1 == b).sum()) for b in range(NB)], 'dont 40/bloc', int(M40.sum()), '; Q2/Q3', [int((BLK2 == b).sum()) for b in range(NB)], flush=True)
# ------------------------------------------------------------------ outils
def blocks(a, x, blk):
    out = []
    for b in range(NB):
        m = blk == b; n = int(m.sum())
        out.append({'bloc': b, 'n': n, 'x_median': float(np.median(x[m])) if n else None,
                    'rms': float(np.sqrt(np.mean(a[m] ** 2))) if n else None, 'max': float(np.abs(a[m]).max()) if n else None,
                    'q90': float(np.quantile(np.abs(a[m]), 0.9)) if n else None})
    return out
def slope(bl, key='rms'):
    for b in LAST:
        if bl[b]['n'] == 0: raise SystemExit('bloc vide parmi 4-7')
    xx = np.log([bl[b]['x_median'] for b in LAST]); yy = np.log([bl[b][key] for b in LAST])
    return float(np.polyfit(xx, yy, 1)[0])   # seule regression : resumes par bloc
def pairlev(T, beta, lx):   # part exacte relative d'un zero synthetique beta+iT : -2 Re(x^(beta-1/2+iT)/(rho(rho+1)))
    rho = beta + 1j * T; return -2 * np.real(np.exp((beta - 0.5) * lx + 1j * T * lx) / (rho * (rho + 1)))
def couple(T, dl, lx): return pairlev(T, 0.5 - dl, lx) + pairlev(T, 0.5 + dl, lx)
def Tstar(k):
    a, b = Z1[k - 1], Z1[k]; T = (a + b) / 2; sp = b - a; d = float(np.min(np.abs(Z - T)))
    if not (a < T < b) or d < 0.25 * sp or T in Z: print('ECHEC T* trop proche d un zero connu', k); sys.exit(1)
    return T, sp, d
KQ1 = (1, 10); DELTAS = (0.05, 0.10); PAIRS = ((1, 10), (10, 100))
TS = {k: Tstar(k) for k in (1, 10, 100)}
res = {'parametres': {'X1': X1, 'P0': P0, 'NB': NB, 'blocs_pente': list(LAST), 'graine': SEED, 'prereg_commit': '9fb51c47',
                      'n_par_bloc_Q1': 200, 'n_par_bloc_Q1_N2M': 40, 'Q2Q3': 'blocs 0-5 toutes ; blocs 6-7 : 20000 tires (graine 397), poids N_b/n_b pour les moyennes ponderees',
                      'effectif_blocs_total': NBLK, 'effectif_Q1': [int((BLK1 == b).sum()) for b in range(NB)], 'effectif_Q2Q3': [int((BLK2 == b).sum()) for b in range(NB)]},
       'T_etoiles': [{'k': k, 'T': TS[k][0], 'espacement': TS[k][1], 'dist_plus_proche': TS[k][2], 'ratio': TS[k][2] / TS[k][1]} for k in sorted(TS)]}
# ------------------------------------------------------------------ sommes ON (parts exactes) par paquets, fils paralleles
CC = 1 / ((0.5 + 1j * Z) * (1.5 + 1j * Z))
CPS = [1, 10, 100000, NZ]
def on_cum(lx, cps, nth=NTH, ch=500):
    out = {cp: np.zeros(len(lx)) for cp in cps}
    def work(sl):
        l = lx[sl]; acc = np.zeros(len(l)); i0 = 0; got = {}
        for cp in cps:
            while i0 < cp:
                i1 = min(i0 + ch, cp); E = np.exp(1j * np.outer(Z[i0:i1], l))
                acc -= 2 * np.real(CC[i0:i1] @ E); i0 = i1
            got[cp] = acc.copy()
        return sl, got
    parts = np.array_split(np.arange(len(lx)), nth)
    with ThreadPoolExecutor(nth) as ex:
        for sl, got in ex.map(work, [pp for pp in parts if len(pp)]):
            for cp in cps: out[cp][sl] = got[cp]
    return out
ON = on_cum(LX, CPS)
print('ON cumules faits (1600 points x 2 001 052 zeros)', round(time.time() - t0, 1), 's', flush=True)
ON2M = ON[NZ]; RES_REEL = Rlev - ON2M     # residu reel de troncature (N = 2 001 052)
# ================================================== M0 : jumeaux
m0 = {'monde': 'JUMEAU', 'Q1a': [], 'Q1b': {}, 'Q1c': [], 'Q2a': [], 'Q2b': [], 'Q3a': {}}; ok = True
rj = np.random.default_rng(3970); ia = rj.choice(len(X), 20, replace=False); xa = X[ia]; lxa = LX[ia]
for k in sorted(TS):
    for dl in DELTAS:
        rho = 0.5 + dl + 1j * TS[k][0]; lev = np.abs(np.exp(rho * lxa) / (rho * (rho + 1))) / np.sqrt(xa); th = xa ** dl / (abs(rho) * abs(rho + 1))
        e = float(np.max(np.abs(lev - th) / th)); m0['Q1a'].append({'k': k, 'delta': dl, 'err_rel_max': e, 'ok': bool(e < 1e-10)}); ok &= e < 1e-10
# Q1-(b) : bilan exact (manque + couple + ON = demande) a 1e-12 de l'echelle ; et sommation ON refaite en ordre inverse, autre paquetage
errb = 0.0
for k in KQ1:
    for dl in DELTAS:
        C = couple(TS[k][0], dl, LX)
        for N_, onv in ((k, ON[k]), (100000, ON[100000]), (NZ, ON2M)):
            man = Rlev - C - onv
            sc = np.abs(man) + np.abs(C) + np.abs(onv) + np.abs(Rlev); errb = max(errb, float(np.max(np.abs(man + C + onv - Rlev) / sc)))
ia2 = ia[:20]; l2 = LX[ia2]; chk = np.zeros(20); i1 = NZ
while i1 > 0:
    i0 = max(0, i1 - 777); E = np.exp(1j * np.outer(Z[i0:i1], l2)); chk -= 2 * np.real(CC[i0:i1] @ E); i1 = i0
err_sum = float(np.max(np.abs(chk - ON2M[ia2])))
m0['Q1b'] = {'err_bilan_rel_max': errb, 'err_somme_ordre_inverse_abs_max': err_sum, 'niveau_ON2M_max_20pts': float(np.max(np.abs(ON2M[ia2]))), 'ok': bool(errb < 1e-12 and err_sum < 1e-10)}
ok &= m0['Q1b']['ok']
# Q1-(c) : domination (ne declenche pas exit 2 : decide la retenue de k)
RETAIN = {}
for k in KQ1:
    for dl in DELTAS:
        C = couple(TS[k][0], dl, LX); blc = blocks(C, X, BLK1); blr = blocks(RES_REEL, X, BLK1)
        ratios = [blc[b]['rms'] / blr[b]['rms'] for b in LAST]; r = bool(min(ratios) >= 3.0); RETAIN[(k, dl)] = r
        m0['Q1c'].append({'k': k, 'delta': dl, 'rapports_RMS_couple_sur_residu_blocs_4_7': ratios, 'retenu': r})
# Q2-(a) identite, en haute precision (mpmath) et evaluation flottante rapportee
mpmath.mp.dps = 40
def cj(T, dl): rho = 0.5 + dl + 1j * T; return -1 / (rho * (rho + 1))
def Pfun(Ts, dl, u): return sum(cj(T, dl) * np.exp(1j * T * u) for T in Ts)
for (ka, kb) in PAIRS:
    Ts = (TS[ka][0], TS[kb][0])
    for dl in DELTAS:
        e_mp = 0.0; e_fl = 0.0
        for xv, lxv in zip(xa, lxa):
            xm = mpmath.mpf(int(xv)); lm = mpmath.log(xm); s_dir = mpmath.mpf(0); s_pol = mpmath.mpc(0)
            for T in Ts:
                rho = mpmath.mpc(mpmath.mpf('0.5') + mpmath.mpf(str(dl)), mpmath.mpf(T)); s_dir += -2 * mpmath.re(mpmath.power(xm, rho) / (rho * (rho + 1)))
                s_pol += (-1 / (rho * (rho + 1))) * mpmath.exp(mpmath.mpc(0, 1) * mpmath.mpf(T) * lm)
            s_pol = xm ** (mpmath.mpf('0.5') + mpmath.mpf(str(dl))) * 2 * mpmath.re(s_pol)
            scale = abs(s_dir) + abs(s_pol) + mpmath.mpf(10) ** -30
            e_mp = max(e_mp, float(abs(s_dir - s_pol) / scale))
            fl = float(xv) ** (0.5 + dl) * 2 * np.real(Pfun(Ts, dl, lxv)); e_fl = max(e_fl, float(abs(fl - float(s_dir)) / (abs(float(s_dir)) + 1e-300)))
        m0['Q2a'].append({'paire': [ka, kb], 'delta': dl, 'err_rel_mp': e_mp, 'err_rel_flottant_vs_mp': e_fl, 'ok': bool(e_mp < 1e-12)}); ok &= e_mp < 1e-12
# Q2-(b) Parseval continu
def mean_sq(Ts, dl):
    s = 0.0; n = 0
    for st in range(0, 2_000_000, 200_000):
        u = (np.arange(st, st + 200_000) + 0.5) * 1e-4; s += float(np.sum(np.abs(Pfun(Ts, dl, u)) ** 2)); n += 200_000
    return s / n
for (ka, kb) in PAIRS:
    Ts = (TS[ka][0], TS[kb][0])
    for dl in DELTAS:
        ms = mean_sq(Ts, dl); par = sum(abs(cj(T, dl)) ** 2 for T in Ts); e = abs(ms - par) / par
        m0['Q2b'].append({'paire': [ka, kb], 'delta': dl, 'moyenne_carre_grille': ms, 'somme_carres_coeff': par, 'err_rel': float(e), 'ok': bool(e < 0.01)}); ok &= e < 0.01
# Q3-(a) alternance sur TOUTE la suite des premiers > 3
q = pr[pr > 3].astype(np.int64); s_ = q % 6; cl = np.diff(q) % 6
nz = cl[cl != 0]; viol_alt = int(np.sum(nz[1:] == nz[:-1])); cls_ok = bool(np.all(np.isin(cl, (0, 2, 4))))
t15 = (s_[:-1] == 1) & (s_[1:] == 5); t51 = (s_[:-1] == 5) & (s_[1:] == 1)
c15 = np.cumsum(t15); c51 = np.cumsum(t51)
i15 = np.nonzero(t15)[0]; i51 = np.nonzero(t51)[0]
viol_15 = int(np.sum(c51[i15[1:]] - c51[i15[:-1]] < 1)); viol_51 = int(np.sum(c15[i51[1:]] - c15[i51[:-1]] < 1))
m0['Q3a'] = {'premiers_testes': int(len(q)), 'dernier': int(q[-1]), 'classes_dans_0_2_4': cls_ok, 'violations_alternance_classes_non_nulles': viol_alt,
             'paires_1_5_sans_5_1_entre': viol_15, 'paires_5_1_sans_1_5_entre': viol_51, 'nb_1_5': int(t15.sum()), 'nb_5_1': int(t51.sum()),
             'ok': bool(cls_ok and viol_alt == 0 and viol_15 == 0 and viol_51 == 0 and abs(int(t15.sum()) - int(t51.sum())) <= 1)}
ok &= m0['Q3a']['ok']
m0['ok'] = bool(ok); res['JUMEAU_M0'] = m0
print('M0 Q1a max', max(v['err_rel_max'] for v in m0['Q1a']), '| Q1b', m0['Q1b'], flush=True)
print('M0 Q1c', [(v['k'], v['delta'], [round(r, 1) for r in v['rapports_RMS_couple_sur_residu_blocs_4_7']], v['retenu']) for v in m0['Q1c']], flush=True)
print('M0 Q2a', [(v['paire'], v['delta'], v['err_rel_mp'], v['err_rel_flottant_vs_mp']) for v in m0['Q2a']], flush=True)
print('M0 Q2b', [(v['paire'], v['delta'], round(v['err_rel'], 7)) for v in m0['Q2b']], flush=True)
print('M0 Q3a', m0['Q3a'], flush=True)
if not ok:
    res['duree_s'] = round(time.time() - t0, 1); json.dump(res, open('e397_results.json', 'w'), indent=1); print('M0 ECHEC, rien lu, exit 2'); sys.exit(2)
print('M0 OK', flush=True)
# ================================================== M1 (Q1)
res['REEL_PREMIERS'] = {'monde': 'REEL_PREMIERS', 'demande_Rf_sur_racine_x_blocs': blocks(Rlev, X, BLK1)}
res['REEL_ZEROS'] = {'monde': 'REEL_ZEROS_ODLYZKO', 'residu_reel_N2M_blocs': blocks(RES_REEL, X, BLK1),
                     'ON_niveau_blocs': {str(cp): blocks(ON[cp], X, BLK1) for cp in CPS}}
res['M1'] = {'monde': 'SYNTHETIQUE+REEL_PREMIERS+REEL_ZEROS_ODLYZKO (lecture combinee : couple synthetique, demande et zeros reels)', 'cas': []}
for k in KQ1:
    for dl in DELTAS:
        T = TS[k][0]; C = couple(T, dl, LX)
        ent = {'k': k, 'delta': dl, 'T_etoile': T, 'retenu_par_Q1c': bool(RETAIN[(k, dl)])}
        blC = blocks(C, X, BLK1); ent['monde_couple'] = 'SYNTHETIQUE'; ent['i_couple_seul'] = {'blocs': blC, 'pente': slope(blC)}
        blC40 = blocks(C[M40], X[M40], BLK1[M40]); ent['i_couple_seul_sur_40'] = {'pente': slope(blC40), 'note': 'information : meme echantillon de 40/bloc que (iv)'}
        if RETAIN[(k, dl)]:
            man_hist = (Rlev - C - ON[k]) - RES_REEL; man_1e5 = (Rlev - C - ON[100000]) - RES_REEL; man_2m = ((Rlev - C - ON2M) - RES_REEL)[M40]
            ent['ii_historique'] = {'N': k}; ent['iii_N100000'] = {'N': 100000}; ent['iv_N2001052'] = {'N': NZ}
            for key, a, x_, b_ in (('ii_historique', man_hist, X, BLK1), ('iii_N100000', man_1e5, X, BLK1), ('iv_N2001052', man_2m, X[M40], BLK1[M40])):
                bl = blocks(a, x_, b_); ent[key].update({'blocs': bl, 'pente': slope(bl), 'ecart_a_couple_seul': slope(bl) - ent['i_couple_seul']['pente'],
                                                         'meme_pente_regle_0_02': bool(abs(slope(bl) - ent['i_couple_seul']['pente']) <= 0.02)})
            ent['iv_N2001052']['ecart_a_couple_seul_40'] = ent['iv_N2001052']['pente'] - ent['i_couple_seul_sur_40']['pente']
            print('M1 k', k, 'delta', dl, 'pentes (i)', round(ent['i_couple_seul']['pente'], 4), '(ii)', round(ent['ii_historique']['pente'], 4),
                  '(iii)', round(ent['iii_N100000']['pente'], 4), '(iv)', round(ent['iv_N2001052']['pente'], 4), flush=True)
        else:
            print('M1 k', k, 'delta', dl, 'ECARTE par Q1-(c)', flush=True)
        res['M1']['cas'].append(ent)
# ================================================== M2 (Q2) et M3 (Q3)
pt = p[sel2]; ptn = pn[sel2]
s0 = (p_i[sel2] % 6); s1 = (pn_i[sel2] % 6); dcl = (pn_i[sel2] - p_i[sel2]) % 6
assert np.all(np.isin(dcl, (0, 2, 4))) and np.all(np.isin(s0, (1, 5))) and np.all(np.isin(s1, (1, 5)))
TR = np.where(s0 == 1, np.where(s1 == 1, 0, 1), np.where(s1 == 1, 2, 3)); CLS = dcl // 2
wl = np.log(ptn) / ptn * W2; lg = np.log(ptn / pt)
def dist(mask, arr, m):
    c = np.bincount(arr[mask], minlength=m).astype(float); return c / c.sum() if c.sum() > 0 else None
def l1(a, b): return float(np.abs(a - b).sum())
res['M2'] = {'monde': 'SYNTHETIQUE+REEL_PREMIERS (polynome synthetique lu aux rencontres reelles)', 'cas': []}
res['M3'] = {'monde': 'REEL_PREMIERS (transitions) + SYNTHETIQUE (selection par le polynome)', 'cas': []}
res['M3']['repartition_toutes_rencontres'] = {'monde': 'REEL_PREMIERS', 'blocs': []}
for b in range(NB):
    m = BLK2 == b
    res['M3']['repartition_toutes_rencontres']['blocs'].append({'bloc': b, 'n': int(m.sum()), 'transitions_1_1_1_5_5_1_5_5': dist(m, TR, 4).tolist(), 'classes_0_2_4': dist(m, CLS, 3).tolist(),
                                                                'mediane_log_p_suivant_sur_p': float(np.median(lg[m]))})
prng = np.random.default_rng(SEED + 1)
for (ka, kb) in PAIRS:
    Ts = (TS[ka][0], TS[kb][0])
    for dl in DELTAS:
        cs = np.array([cj(T, dl) for T in Ts]); mx = float(np.sum(np.abs(cs))); sq = float(np.sum(np.abs(cs) ** 2)); mn = float(abs(abs(cs[0]) - abs(cs[1])))
        Pv = np.abs(Pfun(Ts, dl, LX2)); fam = couple(Ts[0], dl, LX2) + couple(Ts[1], dl, LX2); low = couple(Ts[0], dl, LX2)
        ent = {'paire': [ka, kb], 'delta': dl, 'T': list(Ts), 'max_P': mx, 'somme_carres_coeff': sq, 'min_theorique_P': mn, 'min_theorique_sur_max': mn / mx, 'blocs': []}
        cumw = 0.0; cums = 0.0
        for b in range(NB):
            m = BLK2 == b; fr = float(np.mean(Pv[m] >= 0.5 * mx)); w = wl[m]; mw = float(np.sum(w * Pv[m] ** 2) / np.sum(w)); cumw += float(np.sum(w)); cums += float(np.sum(w * Pv[m] ** 2))
            ent['blocs'].append({'bloc': b, 'n': int(m.sum()), 'fraction_P_ge_demi_max': fr, 'moyenne_ponderee_P2': mw, 'rapport_a_somme_carres': mw / sq,
                                 'cumulee_rapport_a_somme_carres': cums / cumw / sq, 'min_P_observe_sur_max': float(Pv[m].min() / mx), 'max_P_observe_sur_max': float(Pv[m].max() / mx)})
        blF = blocks(fam, X2, BLK2); blL = blocks(low, X2, BLK2); sF = slope(blF, 'q90'); sL = slope(blL, 'q90')
        ent['enveloppe_famille'] = {'monde': 'SYNTHETIQUE', 'pente_q90': sF, 'pente_q90_couple_seul_bas': sL, 'ecart': sF - sL, 'meme_pente_regle_0_02': bool(abs(sF - sL) <= 0.02),
                                    'q90_famille_blocs': [bb['q90'] for bb in blF], 'q90_couple_seul_blocs': [bb['q90'] for bb in blL]}
        ent['regle_fraction_ge_0_2_blocs_4_7'] = bool(all(ent['blocs'][b]['fraction_P_ge_demi_max'] >= 0.2 for b in LAST))
        ent['regle_cumulee_dans_15pc'] = bool(abs(ent['blocs'][7]['cumulee_rapport_a_somme_carres'] - 1) <= 0.15)
        ent['loin_de_zero_en_tendance'] = bool(ent['regle_fraction_ge_0_2_blocs_4_7'] and ent['regle_cumulee_dans_15pc'])
        res['M2']['cas'].append(ent)
        # M3
        e3 = {'paire': [ka, kb], 'delta': dl, 'blocs': [], 'periode_battement': 2 * math.pi / abs(Ts[0] - Ts[1])}
        nblind = 0; neval = 0
        for b in range(NB):
            m = BLK2 == b; mb = m & (Pv < 0.25 * mx); nb_ = int(mb.sum()); r = {'bloc': b, 'n_a': int(m.sum()), 'n_b': nb_}
            if nb_ > 0:
                da, db = dist(m, TR, 4), dist(mb, TR, 4); ca, cb = dist(m, CLS, 3), dist(mb, CLS, 3)
                L = (l1(da, db), l1(ca, cb)); ia_ = np.nonzero(m)[0]; sims = []
                for _ in range(100):
                    sub = np.zeros(len(m), bool); sub[prng.choice(ia_, min(nb_, len(ia_)), replace=False)] = True
                    sims.append((l1(da, dist(sub, TR, 4)), l1(ca, dist(sub, CLS, 3))))
                sims = np.array(sims); q95 = (float(np.quantile(sims[:, 0], 0.95)), float(np.quantile(sims[:, 1], 0.95)))
                blind = bool(L[0] < q95[0] and L[1] < q95[1]); r.update({'L1_transitions': L[0], 'L1_classes': L[1], 'q95_transitions': q95[0], 'q95_classes': q95[1], 'sous_q95': blind}); neval += 1; nblind += blind
            else: r.update({'L1_transitions': None, 'L1_classes': None, 'q95_transitions': None, 'q95_classes': None, 'sous_q95': None})
            r['mediane_log_p_suivant_sur_p'] = float(np.median(lg[m])); r['rapport_mediane_a_periode_battement'] = r['mediane_log_p_suivant_sur_p'] / e3['periode_battement']
            e3['blocs'].append(r)
        e3['blocs_evaluables'] = neval; e3['blocs_sous_q95'] = nblind
        e3['verdict'] = 'NON EVALUABLE : ensemble (b) vide dans tous les blocs' if neval == 0 else ('aveugle' if nblind >= 6 else 'correlation apparait, non interpretee')
        res['M3']['cas'].append(e3)
        print('M2 paire', (ka, kb), 'delta', dl, 'max|P|', round(mx, 6), 'min theorique/max', round(mn / mx, 3), 'fractions 4-7', [round(ent['blocs'][b]['fraction_P_ge_demi_max'], 3) for b in LAST],
              'cumulee bloc7', round(ent['blocs'][7]['cumulee_rapport_a_somme_carres'], 4), 'pente famille', round(sF, 4), 'couple bas', round(sL, 4), '| M3', e3['verdict'], flush=True)
res['duree_s'] = round(time.time() - t0, 1)
def clean(o):
    if isinstance(o, dict): return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [clean(v) for v in o]
    if isinstance(o, (np.floating, np.integer, np.bool_)): return o.item()
    return o
json.dump(clean(res), open('e397_results.json', 'w'), indent=1); print('duree', res['duree_s'], 's')
