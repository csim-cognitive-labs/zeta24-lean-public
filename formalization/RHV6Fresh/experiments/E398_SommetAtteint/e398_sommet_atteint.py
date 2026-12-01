# E398 : le sommet atteint ; mecanisme de SummitAttained.lean en monde synthetique ; mesurable en monde reel.
# Specification : E398_PREREG.md. Aucun ajustement de part : chaque zero contribue exactement -2 Re(x^rho/(rho(rho+1))).
import numpy as np, math, mpmath, json, time, sys
from concurrent.futures import ThreadPoolExecutor
t0 = time.time(); X1 = 32_452_843; P0 = 200; NB = 8; LAST = (4, 5, 6, 7); SEED = 398; NTH = 8
Z1 = np.loadtxt('../data/odlyzko_zeros1_first5000.txt'); Z = np.loadtxt('../data/odlyzko_zeros6_2001052.txt')
assert len(Z1) == 5000 and len(Z) == 2001052 and np.all(np.diff(Z) > 0) and np.allclose(Z[:5000], Z1)
NZ = len(Z)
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
Pall = pr[pr >= P0]; pn = Pall[1:].astype(np.float64)
print('crible fait', len(Pall), 'premiers', round(time.time() - t0, 1), 's', flush=True)
edges = np.linspace(math.log(P0), math.log(X1), NB + 1)
blk_all = np.minimum(np.searchsorted(edges, np.log(pn), side='right') - 1, NB - 1)
rng = np.random.default_rng(SEED); sel = []; BLK = []
for b in range(NB):
    ib = np.nonzero(blk_all == b)[0]; n = min(200, len(ib)); d = rng.choice(ib, n, replace=False); sel.append(d); BLK.append(np.full(n, b))
sel = np.concatenate(sel); BLK = np.concatenate(BLK)
X = pn[sel]; LX = np.log(X); SQ = np.sqrt(X); Rlev = Rf(X) / SQ
print('echantillon', [int((BLK == b).sum()) for b in range(NB)], flush=True)
CC = 1 / ((0.5 + 1j * Z) * (1.5 + 1j * Z)); WREAL = float(np.sum(2 * np.abs(CC)))
def on_sum(lx, nth=NTH, ch=500):
    out = np.zeros(len(lx))
    def work(sl):
        l = lx[sl]; acc = np.zeros(len(l))
        for i0 in range(0, NZ, ch):
            i1 = min(i0 + ch, NZ); E = np.exp(1j * np.outer(Z[i0:i1], l)); acc -= 2 * np.real(CC[i0:i1] @ E)
        return sl, acc
    parts = np.array_split(np.arange(len(lx)), nth)
    with ThreadPoolExecutor(nth) as ex:
        for sl, acc in ex.map(work, [pp for pp in parts if len(pp)]): out[sl] = acc
    return out
ON2M = on_sum(LX); RES_REEL = Rlev - ON2M
print('somme ON 2M faite', round(time.time() - t0, 1), 's', flush=True)
def Tstar(k):
    a, b = Z1[k - 1], Z1[k]; T = (a + b) / 2; sp = b - a; d = float(np.min(np.abs(Z - T)))
    if not (a < T < b) or d < 0.25 * sp or T in Z: print('ECHEC T* trop proche d un zero connu', k); sys.exit(1)
    return T, sp, d
def pairlev(T, beta, lx):
    rho = beta + 1j * T; return -2 * np.real(np.exp((beta - 0.5) * lx + 1j * T * lx) / (rho * (rho + 1)))
def wpair(T, beta): rho = beta + 1j * T; return 2 / abs(rho * (rho + 1))
def blocks(a, blk, f):
    return [float(f(a[blk == b])) for b in range(NB)]
def slope(vals, xmed):
    xx = np.log([xmed[b] for b in LAST]); yy = np.log([vals[b] for b in LAST]); return float(np.polyfit(xx, yy, 1)[0])
XMED = blocks(X, BLK, np.median)
KS = (1, 10); KSUB = (200, 300, 400, 500, 600, 700)
TS = {k: Tstar(k) for k in KS + KSUB}
res = {'parametres': {'X1': X1, 'P0': P0, 'NB': NB, 'blocs_pente': list(LAST), 'graine': SEED, 'n_par_bloc': 200,
                      'effectif': [int((BLK == b).sum()) for b in range(NB)], 'x_median_bloc': XMED, 'k_sommet': KS, 'k_sous_sommet': KSUB},
       'T_etoiles': [{'k': k, 'T': TS[k][0], 'espacement': TS[k][1], 'dist_plus_proche': TS[k][2], 'ratio': TS[k][2] / TS[k][1]} for k in sorted(TS)],
       'REEL': {}, 'JUMEAU_M0': {}, 'SYNTHETIQUE': []}
# ---------------- REEL (Q3)
rms = blocks(Rlev, BLK, lambda a: np.sqrt(np.mean(a ** 2)))
res['REEL'] = {'monde': 'REEL', 'somme_poids_ON_2001052': WREAL, 'demande_relative_rms_bloc': rms, 'pente_rms_4_7': slope(rms, XMED),
               'residu_troncature_rms_bloc': blocks(RES_REEL, BLK, lambda a: np.sqrt(np.mean(a ** 2))),
               'position_radiale_mesurable': False, 'note': 'fichier de hauteurs seules ; aucune lecture de position'}
res['REEL']['Q3_sans_croissance'] = bool(abs(res['REEL']['pente_rms_4_7']) < 0.02)
print('REEL Wreal', WREAL, 'rms', [round(v, 5) for v in rms], 'pente', round(res['REEL']['pente_rms_4_7'], 4), flush=True)
# ---------------- M0 jumeaux + SYNTHETIQUE
mpmath.mp.dps = 40
rj = np.random.default_rng(3980); ia = rj.choice(len(X), 20, replace=False)
m0 = {'monde': 'JUMEAU', 'a': [], 'b': [], 'c': [], 'd': []}; ok = True
for dl in (0.05, 0.10):
    b_ = 0.5 + dl; Tsum = [TS[k][0] for k in KS]
    betas = [b_ - dl * 2.0 ** (-j) for j in range(1, 7)]; Tsub = [TS[k][0] for k in KSUB]
    fam = sum(pairlev(T, b_, LX) for T in Tsum)
    mir = sum(pairlev(T, 1 - b_, LX) for T in Tsum)
    sub = sum(pairlev(T, bj, LX) + pairlev(T, 1 - bj, LX) for T, bj in zip(Tsub, betas))
    rest = ON2M + mir + sub + RES_REEL; dem = Rlev + fam + mir + sub
    # rapport r(x) hors de A : ON reels a 1/2, miroirs du sommet a 1-b, suite et ses miroirs
    def ratio(lx):
        return (WREAL * np.exp((0.5 - b_) * lx) + sum(wpair(T, 1 - b_) * np.exp((1 - b_ - b_) * lx) for T in Tsum)
                + sum(wpair(T, bj) * np.exp((bj - b_) * lx) + wpair(T, 1 - bj) * np.exp((1 - bj - b_) * lx) for T, bj in zip(Tsub, betas)))
    r = ratio(LX); rsub = sum(wpair(T, bj) * np.exp((bj - b_) * LX) for T, bj in zip(Tsub, betas))
    # M0 (a) identite du sommet en mpmath
    e_mp = 0.0
    for i in ia:
        xm = mpmath.mpf(int(X[i])); lm = mpmath.log(xm); s_dir = mpmath.mpf(0); s_pol = mpmath.mpc(0)
        for T in Tsum:
            rho = mpmath.mpc(mpmath.mpf('0.5') + mpmath.mpf(str(dl)), mpmath.mpf(T))
            s_dir += -2 * mpmath.re(mpmath.power(xm, rho) / (rho * (rho + 1))); s_pol += (-1 / (rho * (rho + 1))) * mpmath.exp(mpmath.mpc(0, 1) * mpmath.mpf(T) * lm)
        s_pol = xm ** (mpmath.mpf('0.5') + mpmath.mpf(str(dl))) * 2 * mpmath.re(s_pol)
        e_mp = max(e_mp, float(abs(s_dir - s_pol) / (abs(s_dir) + abs(s_pol) + mpmath.mpf(10) ** -30)))
    m0['a'].append({'delta': dl, 'err_rel_mp': e_mp, 'ok': bool(e_mp < 1e-12)}); ok &= e_mp < 1e-12
    # M0 (b) inegalites compilees a chaque rencontre
    v1 = float(np.max((np.abs(rest) - (np.exp((b_ - 0.5) * LX) * r + np.abs(RES_REEL))) / (np.abs(rest) + 1e-300)))
    v2 = float(np.max(((np.abs(fam) - np.abs(rest)) - np.abs(dem)) / (np.abs(fam) + np.abs(rest) + 1e-300)))
    m0['b'].append({'delta': dl, 'viol_rel_max_reste_le_ratio': v1, 'viol_rel_max_demande_ge_fam_moins_reste': v2, 'ok': bool(v1 < 1e-9 and v2 < 1e-9)})
    ok &= v1 < 1e-9 and v2 < 1e-9
    # M0 (c) r strictement decroissante aux medianes de bloc
    rm = [float(ratio(np.array([math.log(x)]))[0]) for x in XMED]; dec = bool(all(rm[i + 1] < rm[i] for i in range(NB - 1)))
    m0['c'].append({'delta': dl, 'r_aux_medianes': rm, 'ok': dec}); ok &= dec
    # M0 (d) domination
    rf = blocks(fam, BLK, lambda a: np.sqrt(np.mean(a ** 2))); rr = blocks(RES_REEL, BLK, lambda a: np.sqrt(np.mean(a ** 2)))
    ratios = [rf[b] / rr[b] for b in LAST]; retenu = bool(min(ratios) >= 3.0)
    m0['d'].append({'delta': dl, 'rapports_4_7': ratios, 'retenu': retenu})
    # ---- mesures SYNTHETIQUE
    rmed = blocks(r, BLK, np.median); rsubmed = blocks(rsub, BLK, np.median)
    q1 = bool(all(rmed[i + 1] < rmed[i] for i in range(NB - 1))); q1s = bool(all(rsubmed[i + 1] < rsubmed[i] for i in range(NB - 1)))
    frac = blocks((np.abs(fam) >= 2 * np.abs(rest)).astype(float), BLK, np.mean)
    env = blocks(np.abs(fam), BLK, np.max); pente_env = slope(env, XMED)
    q2a = bool(all(frac[b] >= frac[b - 1] - 1e-12 for b in LAST[1:]) and frac[7] > frac[0]); q2b = bool(abs(pente_env - dl) <= 0.02)
    res['SYNTHETIQUE'].append({'monde': 'SYNTHETIQUE', 'delta': dl, 'b': b_, 'positions_sous_sommet': betas, 'marges': [b_ - x for x in betas],
                               'poids_sommet': [wpair(T, b_) for T in Tsum], 'poids_sous_sommet': [wpair(T, bj) for T, bj in zip(Tsub, betas)],
                               'Q1_r_mediane_bloc': rmed, 'Q1_r_sous_sommet_mediane_bloc': rsubmed, 'Q1_decroissante': q1, 'Q1_sous_sommet_decroissante': q1s,
                               'Q2_fraction_fam_ge_2reste_bloc': frac, 'Q2_enveloppe_fam_bloc': env, 'Q2_pente_enveloppe_4_7': pente_env,
                               'Q2_fraction_croissante': q2a, 'Q2_pente_egale_delta': q2b, 'retenu_M0d': retenu,
                               'reste_rms_bloc': blocks(np.abs(rest), BLK, lambda a: np.sqrt(np.mean(a ** 2))), 'fam_rms_bloc': rf})
    print('delta', dl, 'M0 a', e_mp, 'b', v1, v2, 'c', dec, 'd', [round(v, 1) for v in ratios], retenu, flush=True)
    print('  Q1 r med', ['%.3e' % v for v in rmed], q1, '| sous-sommet', q1s, flush=True)
    print('  Q2 frac', [round(v, 3) for v in frac], q2a, '| pente env', round(pente_env, 4), q2b, flush=True)
m0['ok'] = bool(ok); res['JUMEAU_M0'] = m0
res['duree_s'] = round(time.time() - t0, 1)
json.dump(res, open('e398_results.json', 'w'), indent=1)
print('M0 ok', ok, '| duree', res['duree_s'], 's', flush=True)
if not ok: sys.exit(2)
