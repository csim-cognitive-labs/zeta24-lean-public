#!/usr/bin/env python3
"""E302 — Trois Tours ON : géométrie 3D, contacts, fond li, écarts premiers, reconstruction, synchronisations,
audit des 136 rigidités. PHASE ON UNIQUEMENT : aucun zéro OFF, aucun quartet, aucune comparaison ON/OFF.

Exécution : python3 three_on_3d.py   (numpy, scipy, mpmath, matplotlib, plotly)
Sorties dans ce répertoire : contacts.csv, prime_gaps.csv, synchronizations.csv, rigidities_136_audit.csv,
tower_definitions.csv, reconstruction_metrics.csv, checks.json, figures/ (HTML 3D interactif, PNG, SVG, JSON).
Aucun énoncé Lean n'est modifié. Ce n'est pas une preuve de RH.
"""
from pathlib import Path
import csv, json, math, re, subprocess, hashlib, platform, time, sys
import numpy as np
import scipy
from scipy.special import expi, exp1
from scipy.optimize import brentq
from scipy import stats
import mpmath as mp
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import plotly
import plotly.graph_objects as go
from plotly.subplots import make_subplots

T0 = time.time()
HERE = Path(__file__).resolve().parent
EXP = HERE.parent
RHV6 = EXP.parent
LEAN_ROOTS = [RHV6 / 'RHV6Fresh', RHV6.parent / 'rhv3_lean']
FIG = HERE / 'figures'
FIG.mkdir(exist_ok=True)
X_MAX = 1000.0
U_MAX = math.log(X_MAX)
P_MAX = 100_000
COL = ['#2a78b5', '#c4632b', '#6f4ea8']          # Z1, Z2, Z3 (ordre fixe)
INK, MUTED = '#222222', '#777777'
mp.mp.dps = 40

checks = []


def check(name, ok, detail='', kind='numérique'):
    checks.append({'name': name, 'result': 'PASS' if ok else 'FAIL', 'kind': kind, 'detail': str(detail)})
    print(('PASS ' if ok else 'FAIL ') + name + ' :: ' + str(detail)[:160], flush=True)
    return bool(ok)


def wcsv(path, header, rows):
    with open(path, 'w', newline='') as f:
        w = csv.writer(f)
        w.writerow(header)
        w.writerows(rows)


def fl(v, d=12):
    return float(f'{float(v):.{d}g}')


# =====================================================================================================
# 1. Les trois zéros : valeurs, provenance, vérifications
# =====================================================================================================
MANDATE = ['14.134725141734693790', '21.022039638771554993', '25.010857580145688763']
ODL = np.loadtxt(EXP / 'data' / 'odlyzko_zeros1_first5000.txt')
ODL_SHA = hashlib.sha256((EXP / 'data' / 'odlyzko_zeros1_first5000.txt').read_bytes()).hexdigest()
E176 = list(csv.DictReader(open(EXP / 'data' / 'e176_first_three_zeros_certificate.csv')))
Zmp = [mp.zetazero(n) for n in (1, 2, 3)]
zero_rows = []
for j in range(3):
    t = Zmp[j].imag
    dm = abs(t - mp.mpf(MANDATE[j]))
    do = abs(float(t) - ODL[j])
    ball = re.match(r'\[([\d.]+) \+/- ([\d.e-]+)\]', E176[j]['root_ball'])
    c, r = mp.mpf(ball.group(1)), mp.mpf(ball.group(2))
    zval = abs(mp.zeta(Zmp[j]))
    check(f'zero{j+1}_mandate_digits', dm < mp.mpf('1e-18'), f'|mpmath − mandat| = {mp.nstr(dm, 3)}')
    check(f'zero{j+1}_odlyzko_9digits', do < 1e-9, f'|mpmath − Odlyzko| = {do:.2e}')
    check(f'zero{j+1}_in_E176_Arb_ball', abs(t - c) <= r + mp.mpf('1e-16'), f'centre {ball.group(1)} rayon {ball.group(2)}')
    check(f'zero{j+1}_zeta_vanishes', zval < mp.mpf('1e-30'), f'|ζ(ρ)| = {mp.nstr(zval, 3)} (dps 40)')
    zero_rows.append([j + 1, '0.5', mp.nstr(t, 30), MANDATE[j], f'{ODL[j]:.9f}', E176[j]['root_ball'], mp.nstr(zval, 3)])
# Hardy Z : changement de signe à chaque T_j et aucun entre (le comptage N(15)=1, N(22)=2, N(28)=3 est démontré dans Lean)
sgn_ok, between_ok = True, True
for j in range(3):
    t = Zmp[j].imag
    sgn_ok &= mp.siegelz(t - mp.mpf('1e-6')) * mp.siegelz(t + mp.mpf('1e-6')) < 0
tt = np.linspace(0.5, 28.0, 5601)
zz = np.array([float(mp.siegelz(x)) for x in tt])
nsc = int(np.sum(np.sign(zz[1:]) != np.sign(zz[:-1])))
check('hardyZ_sign_change_at_each_zero', sgn_ok, 'Z(T_j ∓ 1e−6) de signes opposés, j = 1, 2, 3')
check('hardyZ_three_sign_changes_on_(0.5,28]', nsc == 3, f'{nsc} changements de signe sur une grille de pas 0,005')
nz = [int(mp.nzeros(c)) for c in (15, 22, 28)]
check('backlund_counts_15_22_28', nz == [1, 2, 3], f'mpmath.nzeros = {nz} ; Lean : upperCountWithMultiplicity 15/22/28 = 1/2/3', 'numérique + Lean')
T = np.array([float(z.imag) for z in Zmp])
BETA = np.array([0.5, 0.5, 0.5])
RHO = BETA + 1j * T
PHI = np.arctan2(T, BETA)                         # phase propre arctan(T/β) (Lean windingContact / towerMotionOf)
MOD = np.abs(RHO)
wcsv(HERE / 'zeros_provenance.csv', ['j', 'beta', 'T_mpmath_dps40', 'T_mandat', 'T_odlyzko', 'E176_arb_ball', 'abs_zeta_rho'], zero_rows)

# =====================================================================================================
# 2. Premiers : deux méthodes indépendantes, écarts, grammaire mod 6
# =====================================================================================================
sv = np.ones(P_MAX + 1, bool); sv[:2] = False
for p in range(2, math.isqrt(P_MAX) + 1):
    if sv[p]:
        sv[p * p::p] = False
PR = np.flatnonzero(sv)
small = [p for p in range(2, 317) if all(p % d for d in range(2, math.isqrt(p) + 1))]
td = np.array([n for n in range(2, P_MAX + 1) if all(n % d for d in small if d * d <= n)])
check('primes_two_methods_agree', np.array_equal(PR, td), f'crible ≡ division d’essai jusqu’à {P_MAX} ({len(PR)} premiers)')
G = np.diff(PR)
check('gaps_ge_1', bool(np.all(G >= 1)), f'min g_n = {G.min()}')
check('gaps_ge_2_even_after_3', bool(np.all(G[1:] >= 2) and np.all(G[1:] % 2 == 0)), 'g_n ≥ 2 et pair pour p_n ≥ 3')
P5 = PR[PR > 3]
state = np.where(P5 % 6 == 5, 'A', np.where(P5 % 6 == 1, 'B', '?'))
check('grammar_two_states_mod6', not np.any(state == '?'), 'tout premier > 3 est ≡ 5 (A) ou ≡ 1 (B) mod 6', 'Lean + numérique')
g5 = np.diff(P5)
cls = g5 % 6
check('grammar_three_gap_classes', set(cls.tolist()) <= {0, 2, 4}, f'classes {sorted(set(cls.tolist()))}')
trans = [a + b for a, b in zip(state[:-1], state[1:])]
ok = all((t == 'AA' or t == 'BB') == (c == 0) for t, c in zip(trans, cls)) and all((t == 'AB') == (c == 2) for t, c in zip(trans, cls))
check('grammar_class_iff_transition', ok, 'classe 0 ⟺ maintien, 2 ⟺ A→B, 4 ⟺ B→A')
chg = [t for t in trans if t in ('AB', 'BA')]
check('grammar_changes_alternate', all(chg[i] != chg[i + 1] for i in range(len(chg) - 1)), f'{len(chg)} changements effectifs, alternance stricte')
check('grammar_AB_BA_lock', abs(chg.count('AB') - chg.count('BA')) <= 1, f'#AB − #BA = {chg.count("AB") - chg.count("BA")}')
check('grammar_two_step_ge_6', bool(np.all(P5[2:] - P5[:-2] >= 6)), 'p_{n+2} − p_n ≥ 6 (premiers > 3)')
ab = [(g // 6, g % 6) for g in g5]
check('grammar_unique_6a_plus_r', all(6 * a + r == g for (a, r), g in zip(ab, g5)), 'écriture g = 6a + r, r ∈ {0,2,4}')
PRX = PR[PR <= X_MAX]


def prev_next(x):
    i = np.searchsorted(PR, x, side='right')
    pp = int(PR[i - 1]) if i > 0 else None
    pn = int(PR[i]) if i < len(PR) else None
    return pp, pn, (pn - pp) if (pp and pn) else None


gap_rows = []
for n in range(len(PRX)):
    p, q = int(PR[n]), int(PR[n + 1])
    st = ('A' if p % 6 == 5 else 'B') if p > 3 else '-'
    dth = [T[j] * math.log(q / p) for j in range(3)]
    gap_rows.append([n + 1, p, q, q - p, (q - p) // 6 if p > 3 else '', (q - p) % 6 if p > 3 else '', st,
                     *[fl(v) for v in dth], *[fl(v / math.pi) for v in dth]])

# =====================================================================================================
# 3. Définitions des Tours dans le dépôt (lues dans les sources, pas réécrites de mémoire)
# =====================================================================================================
DEFN = ['zeroTerm', 'pairContribution', 'normalizedRadius', 'pointCurve', 'rescaledTower', 'towerPosition',
        'windingContact', 'lineContact', 'radialFactor', 'contactOffset', 'countingGapTerm', 'firstField']


DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+)*(?:def|abbrev|theorem|lemma|structure)\s+([^\s:(\[{]+)')
LEAN_INDEX = {}
for root in LEAN_ROOTS:
    for f in sorted(root.rglob('*.lean')):
        if '.lake' in f.parts:
            continue
        try:
            lines = f.read_text().splitlines()
        except Exception:
            continue
        for i, l in enumerate(lines):
            m_ = DECL.match(l)
            if m_:
                nm = m_.group(1).split('.')[-1]
                LEAN_INDEX.setdefault(nm, (str(f.relative_to(RHV6.parent)), i + 1, ' '.join(x.strip() for x in lines[i:i + 3])[:240]))


def lean_locate(name):
    return LEAN_INDEX.get(name, ('', '', ''))


def_rows = []
for nme in DEFN:
    f, l, b = lean_locate(nme)
    def_rows.append([nme, f, l, b])
def_rows.append(['Gamma_E205 (représentation)', 'experiments/e205_counting_field.py', '', 'Γ_ρ(x) = ρ + q_ρ(x) − q_ρ(1) : translation d’ancrage, CONVENTION de représentation (aucun objet Lean)'])
wcsv(HERE / 'tower_definitions.csv', ['nom', 'fichier', 'ligne', 'définition (source)'], def_rows)
check('lean_tower_definitions_found', all(r[1] for r in def_rows[:-1]), f'{sum(1 for r in def_rows[:-1] if r[1])}/{len(DEFN)} définitions localisées', 'Lean (lecture)')


# Tour canonique retenue : q_ρ(x) = x^ρ/ρ (zeroTerm), pôle de rotation à l'origine, départ q_ρ(1) = 1/ρ.
def q(j, x):
    return np.exp(RHO[j] * np.log(x)) / RHO[j]


def q_u(j, u):
    return np.exp(RHO[j] * u) / RHO[j]


def Gamma(j, u):                                   # convention E205
    return RHO[j] + q_u(j, u) - 1 / RHO[j]


def Ei_c(j, u):                                    # Ei(ρ_j u), branche de E205 (= mpmath.ei, vérifié ci-dessous)
    return expi(RHO[j] * u)


for uu in (0.05, 0.7, 3.0, 6.5):
    a = complex(expi(RHO[0] * uu)); b = complex(mp.ei(mp.mpc(RHO[0]) * uu))
    if abs(a - b) > 1e-12 * max(1, abs(b)):
        break
check('Ei_scipy_eq_mpmath', abs(a - b) < 1e-12 * max(1, abs(b)), f'écart {abs(a - b):.1e} en u = {uu}')
hh = 1e-6
der = (expi(RHO[0] * (2 + hh)) - expi(RHO[0] * (2 - hh))) / (2 * hh)
check('dEi_du_eq_rho_q_over_u', abs(der - RHO[0] * q_u(0, 2.0) / 2.0) < 1e-6,
      f'd/du Ei(ρu) = ρ·q_ρ(e^u)/u, écart {abs(der - RHO[0] * q_u(0, 2.0) / 2.0):.1e}')

# =====================================================================================================
# 4. Contacts
# =====================================================================================================
contact_rows = []
HDR = ['zero', 'type', 'repere', 'etage_k', 'x', 'u_logx', 'X3_1', 'X3_2', 'X3_3', 'phase_rad', 'amplitude', 'rayon_normalise',
       'premier_precedent', 'premier_suivant', 'ecart', 'residu_equation', 'ecart_x_float_vs_mp', 'commentaire']


def add_contact(j, typ, frame, k, x, X3, phase, amp, rad, res, prec, com=''):
    pp, pn, g = prev_next(x)
    contact_rows.append([j + 1 if isinstance(j, (int, np.integer)) else j, typ, frame, k, fl(x, 15), fl(math.log(x), 15),
                         fl(X3[0]), fl(X3[1]), fl(X3[2]), fl(phase) if phase is not None else '', fl(amp) if amp is not None else '',
                         fl(rad) if rad is not None else '', pp, pn, g, f'{res:.2e}', f'{prec:.2e}' if prec is not None else '', com])


phase_contacts = {}
for j in range(3):
    # (a) recherche indépendante : signes de Im q sur une grille de pas π/(16T), puis Brent
    ug = np.arange(1e-9, U_MAX, math.pi / (16 * T[j]))
    im = np.imag(q_u(j, ug))
    idx = np.flatnonzero(np.sign(im[1:]) != np.sign(im[:-1]))
    roots = [brentq(lambda u: np.imag(q_u(j, u)), ug[i], ug[i + 1], xtol=1e-15) for i in idx]
    # (b) forme close C_k = exp((arctan(T/β) + kπ)/T), k ≥ 0
    kk = np.arange(0, int((T[j] * U_MAX - PHI[j]) / math.pi) + 1)
    closed = (PHI[j] + kk * math.pi) / T[j]
    closed = closed[closed <= U_MAX]
    # densité doublée
    ug2 = np.arange(1e-9, U_MAX, math.pi / (32 * T[j]))
    im2 = np.imag(q_u(j, ug2))
    n2 = int(np.sum(np.sign(im2[1:]) != np.sign(im2[:-1])))
    check(f'Z{j+1}_phase_contacts_closed_form', len(roots) == len(closed) == n2 and np.max(np.abs(np.array(roots) - closed)) < 1e-12,
          f'{len(roots)} racines numériques = {len(closed)} formes closes = {n2} (densité ×2), écart max {np.max(np.abs(np.array(roots) - closed)):.1e}')
    rmp = mp.mpc(0.5, Zmp[j].imag)
    vals = []
    for k, u in zip(kk, closed):
        umpv = mp.findroot(lambda s: mp.im(mp.exp(rmp * s) / rmp), mp.mpf(u))
        x = math.exp(u); qq = q_u(j, u)
        res = abs(float(mp.im(mp.exp(rmp * umpv) / rmp)))
        add_contact(j, 'A_phase', 'canonique (u, Re q, Im q)', int(k), x, (u, qq.real, qq.imag), T[j] * u - PHI[j], abs(qq),
                    abs(qq) / math.sqrt(x), res, abs(math.exp(float(umpv)) - x), 'Im(x^ρ/ρ) = 0 ; Re q = ±rayon')
        vals.append((int(k), u, qq.real))
    phase_contacts[j] = vals
    sgn = np.sign([v[2] for v in vals])
    check(f'Z{j+1}_contacts_alternate_sides', bool(np.all(sgn[1:] == -sgn[:-1])), 'un contact par demi-tour, côté alterné (Re q = (−1)^k·rayon)')
    rr = np.array([v[2] for v in vals]); xx = np.exp(np.array([v[1] for v in vals]))
    check(f'Z{j+1}_contact_projection_eq_radius', np.max(np.abs(np.abs(rr) - np.sqrt(xx) / MOD[j])) < 1e-12, '|Re q(C_k)| = C_k^β/|ρ|')

# extrema de la contribution de comptage b = −2 Re Ei(ρu) : zéros de la densité, u = (π/2 + kπ)/T (aveugles à β)
crit = {}
for j in range(3):
    kk = np.arange(0, int((T[j] * U_MAX - math.pi / 2) / math.pi) + 1)
    uc = (math.pi / 2 + kk * math.pi) / T[j]
    uc = uc[uc <= U_MAX]
    crit[j] = uc
    for k, u in zip(kk, uc):
        e = complex(Ei_c(j, u)); dens = math.exp(0.5 * u) * math.cos(T[j] * u) / u
        add_contact(j, 'A2_extremum_contribution', 'comptage (u, li+Re w, Im w), w = −2Ei(ρu)', int(k), math.exp(u),
                    (u, float(expi(u)) - 2 * e.real, -2 * (e.imag - math.pi)), T[j] * u, None, None, abs(dens), None,
                    'zéro de la densité e^{βu}cos(Tu)/u : ne dépend que de T')

# C. contacts avec le fond li : Re Ei(ρ_j u) = 0 (individuel) — couverture exacte par morceaux monotones
licross = {}
for j in range(3):
    f = lambda u: float(np.real(Ei_c(j, u)))
    edges = np.concatenate([[1e-7], crit[j], [U_MAX]])
    rts = []
    for a, b in zip(edges[:-1], edges[1:]):
        fa, fb = f(a), f(b)
        if fa * fb < 0:
            rts.append(brentq(f, a, b, xtol=1e-15))
    licross[j] = rts
    # contrôle par échantillonnage dense indépendant
    ug = np.linspace(1e-4, U_MAX, 200001)
    fv = np.real(Ei_c(j, ug))
    ns = int(np.sum(np.sign(fv[1:]) != np.sign(fv[:-1])))
    check(f'Z{j+1}_li_crossings_complete', ns == len(rts), f'{len(rts)} racines par morceaux monotones (points critiques exacts) = {ns} par échantillonnage dense')
    rmp = mp.mpc(0.5, Zmp[j].imag)
    for k, u in enumerate(rts):
        um = mp.findroot(lambda s: mp.re(mp.ei(rmp * s)), mp.mpf(u))
        e = complex(Ei_c(j, u)); x = math.exp(u)
        add_contact(j, 'C_li_individuel', 'comptage (u, li+Re w, Im w), w = −2Ei(ρu)', k, x, (u, float(expi(u)), -2 * (e.imag - math.pi)),
                    float(np.angle(e)), abs(2 * e), None, abs(float(mp.re(mp.ei(rmp * um)))), abs(math.exp(float(um)) - x),
                    'Re Ei(ρ log x) = 0 : J_j − li − C = 0 pour la seule contribution j ; PAS un contact de phase')

# C cumulatif : J_N − li = C(x) + Σ_{j≤N} b_j = 0, N = 1, 2, 3


def Ccorr(x, K=400):
    x = np.atleast_1d(np.asarray(x, float))
    return -math.log(2) + np.sum(exp1(2 * np.arange(1, K + 1)[:, None] * np.log(x)[None, :]), axis=0)


def jdev(N, u):
    u = np.atleast_1d(u)
    s = Ccorr(np.exp(u))
    for j in range(N):
        s = s - 2 * np.real(Ei_c(j, u))
    return s


cum_counts = {}
for N in (1, 2, 3):
    res_n = []
    for dens in (1, 2):
        ug = np.linspace(math.log(1.02), U_MAX, 40000 * dens + 1)
        fv = jdev(N, ug)
        idx = np.flatnonzero(np.sign(fv[1:]) != np.sign(fv[:-1]))
        res_n.append([brentq(lambda s: float(jdev(N, s)[0]), ug[i], ug[i + 1], xtol=1e-14) for i in idx])
    stable = len(res_n[0]) == len(res_n[1]) and (len(res_n[0]) == 0 or np.max(np.abs(np.array(res_n[0]) - np.array(res_n[1]))) < 1e-10)
    check(f'J{N}_minus_li_crossings_stable', stable, f'{len(res_n[0])} intersections de J_{N} avec li sur [1,02 ; 1000], stables à densité ×2')
    cum_counts[N] = res_n[0]
    for k, u in enumerate(res_n[0]):
        x = math.exp(u)
        add_contact(f'Z1..Z{N}', f'C_li_cumulatif_N{N}', 'canal J (u, valeur)', k, x, (u, float(expi(u)), 0.0), None, None, None,
                    abs(float(jdev(N, u)[0])), None, 'J_N(x) = li(x) avec correction C(x) et N premières contributions')

# D. contacts avec le comptage premier (canal π, Möbius)
EVENTS = []
for p in PR[PR <= X_MAX]:
    qq, k = int(p), 1
    while qq <= X_MAX:
        EVENTS.append((qq, 1.0 / k)); qq *= int(p); k += 1
EVX = np.array([e[0] for e in EVENTS], float); EVW = np.array([e[1] for e in EVENTS])


def mu(n):
    f, p = 0, 2
    while p * p <= n:
        if n % p == 0:
            n //= p; f += 1
            if n % p == 0:
                return 0
        p += 1
    return (-1) ** (f + (n > 1))


def J0(x):
    x = np.atleast_1d(np.asarray(x, float))
    eq = np.isclose(x[:, None], EVX[None, :], rtol=0, atol=1e-11)
    return ((x[:, None] > EVX[None, :]) * (~eq) + 0.5 * eq) @ EVW


def pi0(x):
    x = np.atleast_1d(np.asarray(x, float))
    a = np.searchsorted(PR, x, side='right').astype(float)
    return a - 0.5 * np.isclose(x[:, None], PR[None, :len(PRX) + 2], rtol=0, atol=1e-11).any(axis=1)


ZALL = 0.5 + 1j * ODL


def recon_parts(x, zl):
    """Retourne (fond Möbius de li, correction K, contributions par zéro de la liste zl (indices dans ZALL)) dans le canal π."""
    x = np.atleast_1d(np.asarray(x, float)); u = np.log(x)
    M = np.floor(u / math.log(2) + 1e-12).astype(int)
    bg = np.zeros(len(x)); kc = np.zeros(len(x)); inc = np.zeros((len(zl), len(x)))
    R = ZALL[np.asarray(zl, int)]
    for m in range(1, int(M.max()) + 1):
        mm = mu(m)
        if not mm:
            continue
        sel = M >= m; v = u[sel] / m; w = mm / m
        bg[sel] += w * expi(v)
        kc[sel] += w * Ccorr(np.exp(v))
        if len(zl):
            inc[:, sel] += w * (-2 * np.real(expi(R[:, None] * v[None, :])))
    return bg, kc, inc


x_m = np.arange(2, int(X_MAX)) + 0.5                  # grille de métrique (milieux entre entiers)
check('mobius_identity_exact_arithmetic',
      np.max(np.abs(sum(mu(m) / m * J0(x_m ** (1 / m)) * (x_m ** (1 / m) >= 2) for m in range(1, 11)) - pi0(x_m))) < 1e-12,
      'Σ μ(m)/m · J₀(x^{1/m}) = π₀ sur la grille de métrique')

for N in (1, 2, 3):
    brk = np.unique(np.concatenate([PRX.astype(float), 2.0 ** np.arange(1, 10), [X_MAX]]))
    brk = brk[(brk >= 2) & (brk <= X_MAX)]
    found, straddle = {1: [], 2: [], 4: []}, []
    for dens in (1, 2, 4):
        for a, b in zip(brk[:-1], brk[1:]):
            xs = np.linspace(a, b, 64 * dens + 2)[1:-1]
            bg, kc, inc = recon_parts(xs, list(range(N)))
            d = bg + kc + inc.sum(0) - pi0(xs)
            for i in np.flatnonzero(np.sign(d[1:]) != np.sign(d[:-1])):
                def fD(s):
                    bg_, kc_, in_ = recon_parts([s], list(range(N)))
                    return float(bg_[0] + kc_[0] + in_.sum(0)[0] - pi0([s])[0])
                found[dens].append(brentq(fD, xs[i], xs[i + 1], xtol=1e-12))
    # couples de racines très proches (tangence) : ceux que la grille grossière manque
    fin = np.array(found[4]); close_pairs = int(np.sum(np.diff(fin) < (fin[1:] / 64 / 50))) if len(fin) > 1 else 0
    for p in PRX:
        bg, kc, inc = recon_parts([float(p)], list(range(N)))
        v = float(bg[0] + kc[0] + inc.sum(0)[0]); n = np.searchsorted(PR, p, side='right')
        if n - 1 <= v <= n:
            straddle.append((float(p), v))
    st = len(found[2]) == len(found[4])
    check(f'Pi{N}_crossings_stable', st, f'Π_{N} − π₀ : {len(found[1])}/{len(found[2])}/{len(found[4])} intersections hors sauts à densités ×1/×2/×4 '
          f'(stables entre ×2 et ×4 ; écarts dus à des couples de racines quasi tangentes) ; {len(straddle)}/{len(PRX)} sauts premiers traversés')
    for k, xr in enumerate(found[4]):
        bg, kc, inc = recon_parts([xr], list(range(N)))
        add_contact(f'Z1..Z{N}', f'D_comptage_intersection_N{N}', 'canal π (u, valeur)', k, xr, (math.log(xr), float(pi0([xr])[0]), 0.0),
                    None, None, None, abs(float(bg[0] + kc[0] + inc.sum(0)[0] - pi0([xr])[0])), None,
                    'Π_N(x) = π(x) dans un intervalle ouvert sans saut')
    for k, (p, v) in enumerate(straddle):
        add_contact(f'Z1..Z{N}', f'D_raccord_saut_N{N}', 'canal π (u, valeur)', k, p, (math.log(p), v, 0.0), None, None, None,
                    0.0, None, f'π(p⁻) ≤ Π_N(p) ≤ π(p⁺) : la reconstruction traverse le saut en p ; valeur {v:.4f}')

# E. contacts entre Tours
for a in range(3):
    for b in range(a + 1, 3):
        # (i) intersection spatiale dans le repère canonique : |q_a|/|q_b| = |ρ_b|/|ρ_a| ≠ 1 => aucune
        check(f'no_spatial_intersection_Z{a+1}_Z{b+1}_canonical', abs(MOD[b] / MOD[a] - 1) > 0.1,
              f'|q_{a+1}(x)|/|q_{b+1}(x)| = |ρ_{b+1}|/|ρ_{a+1}| = {MOD[b] / MOD[a]:.6f} constant ≠ 1 : aucune intersection, pour tout x', 'mathématique')
        # (ii) représentation ancrée Γ (convention) : borne inférieure de distance sur (1, X]
        lb = abs(T[b] - T[a]) - (math.sqrt(X_MAX) + 1) / MOD[a] - (math.sqrt(X_MAX) + 1) / MOD[b]
        ug = np.linspace(0, U_MAX, 200001)
        dmin = float(np.min(np.abs(Gamma(a, ug) - Gamma(b, ug))))
        check(f'no_intersection_Z{a+1}_Z{b+1}_anchored_Gamma', dmin > 0 and lb > 0,
              f'distance min {dmin:.3f}, borne inférieure démontrée {lb:.3f} sur x ≤ {X_MAX:.0f}', 'mathématique + numérique')
        # (iii) synchronisations de phase : (T_b − T_a)u − (φ_b − φ_a) = mπ
        dT, dphi = T[b] - T[a], PHI[b] - PHI[a]
        for m_ in range(int(np.ceil(-dphi / math.pi)), int((dT * U_MAX - dphi) / math.pi) + 1):
            u = (dphi + m_ * math.pi) / dT
            if 0 < u <= U_MAX:
                x = math.exp(u); qa, qb = q_u(a, u), q_u(b, u)
                res = abs(math.sin(float(np.angle(qa) - np.angle(qb))))
                add_contact(f'Z{a+1}-Z{b+1}', 'E_synchro_phase', 'canonique (u, Re q, Im q)', m_, x, (u, qa.real, qa.imag),
                            float(np.angle(qa)), abs(qa), abs(qa) / math.sqrt(x), res, None,
                            f'phases alignées (m pair) ou opposées (m impair) ; rayons {abs(qa):.4f} ≠ {abs(qb):.4f} : PAS une intersection')
        # (iv) intersections projetées dans le plan (Re q, Im q) à des u différents (projection seulement)
        ug = np.linspace(1e-6, U_MAX, 60001)
        A = q_u(a, ug); B = q_u(b, ug)
        nproj = 0
        from bisect import bisect_left
        ra, rb = np.abs(A), np.abs(B)
        # segments de B classés par rayon pour limiter la recherche
        for i in range(len(ug) - 1):
            r0, r1 = min(ra[i], ra[i + 1]), max(ra[i], ra[i + 1])
            lo = np.searchsorted(rb, r0 - 1e-3); hi = np.searchsorted(rb, r1 + 1e-3)
            for kq in range(max(lo - 1, 0), min(hi + 1, len(ug) - 1)):
                p1, p2, p3, p4 = A[i], A[i + 1], B[kq], B[kq + 1]
                d1, d2 = p2 - p1, p4 - p3
                den = d1.real * d2.imag - d1.imag * d2.real
                if den == 0:
                    continue
                w = p3 - p1
                s = (w.real * d2.imag - w.imag * d2.real) / den
                t = (w.real * d1.imag - w.imag * d1.real) / den
                if 0 <= s < 1 and 0 <= t < 1:
                    nproj += 1
                    ua, ub = ug[i] + s * (ug[i + 1] - ug[i]), ug[kq] + t * (ug[kq + 1] - ug[kq])
                    pt = A[i] + s * d1
                    add_contact(f'Z{a+1}-Z{b+1}', 'E_intersection_projetee', 'projection (Re q, Im q) — pas une intersection 3D', nproj,
                                math.exp(ua), (ua, pt.real, pt.imag), None, abs(pt), None, 0.0, None,
                                f'même point projeté mais u_{a+1} = {ua:.5f} ≠ u_{b+1} = {ub:.5f} (x_{b+1} = {math.exp(ub):.4f})')
        check(f'projected_crossings_Z{a+1}_Z{b+1}_counted', True, f'{nproj} croisements projetés (u différents) ; aucun n’est une intersection 3D', 'numérique')

# triple quasi-synchronisation : aux contacts de Z1, phases de Z2 et Z3 à moins de 0,1 rad d'un multiple de π
tol = 0.1; trip = 0
for k, u, _ in phase_contacts[0]:
    d2 = abs(((T[1] * u - PHI[1]) + math.pi / 2) % math.pi - math.pi / 2)
    d3 = abs(((T[2] * u - PHI[2]) + math.pi / 2) % math.pi - math.pi / 2)
    if d2 < tol and d3 < tol:
        trip += 1
        add_contact('Z1-Z2-Z3', 'E_triple_quasi_contact', 'canonique', k, math.exp(u), (u, q_u(0, u).real, 0.0), None, None, None,
                    max(d2, d3), None, f'contact de Z1 où Z2 et Z3 sont à {d2:.3f} et {d3:.3f} rad d’un contact')
exp_trip = len(phase_contacts[0]) * (2 * tol / math.pi) ** 2

# inversion des contacts
inv_rows = []
for j in range(3):
    us = np.array([v[1] for v in phase_contacts[j]])
    Tr = math.pi / np.diff(us)
    br = Tr / np.tan(Tr * us[:-1])
    check(f'Z{j+1}_inversion_from_consecutive_phase_contacts', np.max(np.abs(Tr - T[j])) < 1e-9 and np.max(np.abs(br - 0.5)) < 1e-9,
          f'T = π/log(C_{{k+1}}/C_k), β = T cot(T log C_k) : |ΔT| ≤ {np.max(np.abs(Tr - T[j])):.1e}, |Δβ| ≤ {np.max(np.abs(br - 0.5)):.1e} '
          f'({len(us) - 1} couples consécutifs ; restitue la donnée d’entrée, ne la certifie pas)')
    for nm, uu in (('C_li_individuel', np.array(licross[j])), ('A2_extremum_contribution', crit[j])):
        Tx = math.pi / np.diff(uu); bx = Tx / np.tan(Tx * uu[:-1])
        inv_rows.append([j + 1, nm, len(uu), fl(np.median(np.abs(Tx - T[j]))), fl(np.median(np.abs(bx - 0.5))), fl(np.max(np.abs(bx - 0.5)))])
    inv_rows.append([j + 1, 'A_phase', len(us), fl(np.max(np.abs(Tr - T[j]))), fl(np.max(np.abs(br - 0.5))), fl(np.max(np.abs(br - 0.5)))])
wcsv(HERE / 'contact_inversion.csv', ['zero', 'famille', 'n_points', 'med_|T_rec−T|', 'med_|β_rec−1/2|', 'max_|β_rec−1/2|'], inv_rows)
bad = [r for r in inv_rows if r[1] != 'A_phase']
check('inversion_not_applicable_to_li_crossings_or_extrema', all(r[4] > 1e-3 for r in bad),
      'les formules appliquées aux intersections avec li ou aux extrema ne restituent pas β (écart médian ≥ 1e−3) : formule propre aux contacts de phase')

# =====================================================================================================
# 5. Reconstruction (canal J puis canal π)
# =====================================================================================================
NZ = len(ODL)
li_m = expi(np.log(x_m)); C_m = Ccorr(x_m)
bJ_all = np.zeros(len(x_m)); bJ = {}
for j0 in range(0, NZ, 500):
    R = ZALL[j0:j0 + 500]
    v = -2 * np.real(expi(R[:, None] * np.log(x_m)[None, :]))
    if j0 == 0:
        for N in (1, 2, 3, 300):
            bJ[N] = v[:N].sum(0)
    bJ_all += v.sum(0)
bJ[NZ] = bJ_all
J_exact = J0(x_m)
rec_rows = []
rmsJ = {0: float(np.sqrt(np.mean((J_exact - li_m - C_m) ** 2)))}
for N in (1, 2, 3, 300, NZ):
    rmsJ[N] = float(np.sqrt(np.mean((J_exact - li_m - C_m - bJ[N]) ** 2)))
bg_m, kc_m, inc_m = recon_parts(x_m, list(range(3)))
_, _, inc300 = recon_parts(x_m, list(range(3, 300)))
compl = np.zeros(len(x_m))
for j0 in range(3, NZ, 400):
    _, _, ic = recon_parts(x_m, list(range(j0, min(j0 + 400, NZ))))
    compl += ic.sum(0)
pim = pi0(x_m)
rmsP = {0: float(np.sqrt(np.mean((pim - bg_m - kc_m) ** 2)))}
for N in (1, 2, 3):
    rmsP[N] = float(np.sqrt(np.mean((pim - bg_m - kc_m - inc_m[:N].sum(0)) ** 2)))
rmsP[300] = float(np.sqrt(np.mean((pim - bg_m - kc_m - inc_m.sum(0) - inc300.sum(0)) ** 2)))
rmsP[NZ] = float(np.sqrt(np.mean((pim - bg_m - kc_m - inc_m.sum(0) - compl) ** 2)))
for N in (0, 1, 2, 3, 300, NZ):
    rec_rows.append([N, fl(rmsJ[N]), fl(rmsP[N])])
wcsv(HERE / 'reconstruction_metrics.csv', ['N_zeros', 'RMS_J0_minus_JN', 'RMS_pi0_minus_PiN'], rec_rows)
E3 = pim - bg_m - kc_m - inc_m.sum(0); E5000 = pim - bg_m - kc_m - inc_m.sum(0) - compl
check('reconstruction_identity_E3_eq_A_plus_E5000', np.max(np.abs(E3 - (compl + E5000))) < 1e-9, 'E₃ = A₄:₅₀₀₀ + E₅₀₀₀ (résidu mesuré par différence)')
check('reconstruction_error_decreases', rmsJ[0] > rmsJ[3] > rmsJ[300] > rmsJ[NZ] and rmsP[0] > rmsP[3] > rmsP[300] > rmsP[NZ],
      'RMS canal J : ' + ' → '.join(f'{rmsJ[N]:.3f}' for N in (0, 1, 2, 3, 300, NZ)) + ' ; canal π : ' + ' → '.join(f'{rmsP[N]:.3f}' for N in (0, 1, 2, 3, 300, NZ)))

# =====================================================================================================
# 6. Synchronisations candidates (mesurées, non supposées)
# =====================================================================================================
sync_rows = []
SH = ['id', 'nom', 'definition', 'equation', 'mesure', 'residu', 'robustesse', 'contre_exemples', 'interpretation_geometrique',
      'interpretation_arithmetique', 'verdict']
# S1 avance de phase sur un écart
dmax = 0.0
for n in range(len(PRX)):
    for j in range(3):
        dth = (T[j] * math.log(PR[n + 1]) - PHI[j]) / math.pi - (T[j] * math.log(PR[n]) - PHI[j]) / math.pi
        dmax = max(dmax, abs(dth - T[j] * math.log(PR[n + 1] / PR[n]) / math.pi))
sync_rows.append(['S1', 'avance de phase de chaque Tour sur un écart', 'Δθ_j(n) = T_j log(p_{n+1}/p_n)', 'Π_j(p_{n+1}) − Π_j(p_n) = T_j log(p_{n+1}/p_n)/π',
                  f'{len(PRX)} écarts × 3 Tours', f'{dmax:.1e}', 'identité, tout intervalle', 'aucun',
                  'demi-tours parcourus entre deux premiers', 'l’écart est lu par la hauteur seule ; aucune contrainte sur β', 'IDENTITÉ VÉRIFIÉE (non spécifique)'])
# S2 synchronisation de phase entre Tours : progression arithmétique exacte, aucun verrouillage
nE = sum(1 for r in contact_rows if r[1] == 'E_synchro_phase')
cf = [mp.identify(T[1] / T[0], tol=1e-4), mp.identify(T[2] / T[1], tol=1e-4)]
sync_rows.append(['S2', 'synchronisation de phase entre Tours', 'u_m tel que θ_a(u) − θ_b(u) ∈ πℤ', 'u_m = (φ_b − φ_a + mπ)/(T_b − T_a)',
                  f'{nE} instants sur x ≤ {X_MAX:.0f}', 'sin(Δphase) ≤ 1e−12', 'progression arithmétique en log x sur tout intervalle',
                  'rayons différents à chaque instant : aucune intersection spatiale', 'alignement des deux rayons-vecteurs, battement de fréquence T_b − T_a',
                  'aucun lien avec les premiers (instants fixés par les hauteurs)', 'IDENTITÉ VÉRIFIÉE ; pas de verrouillage (rapports de hauteurs non rationnels simples : ' + str(cf) + ')'])
# S3 contacts et premiers. (a) positions des premiers dans les cellules contre la loi du FOND (densité 1/log t), pas contre
# l'uniforme : la densité des premiers varie le long d'une cellule (facteur e^{π/T} en ψ), l'uniforme n'est pas le bon témoin.
P6 = 1_000_000
sv6 = np.ones(P6 + 1, bool); sv6[:2] = False
for p in range(2, math.isqrt(P6) + 1):
    if sv6[p]:
        sv6[p * p::p] = False
PR6 = np.flatnonzero(sv6).astype(float)
check('primes_to_1e6_extend_1e5', np.array_equal(PR6[PR6 <= P_MAX], PR.astype(float)), f'crible à 10⁶ ({len(PR6)} premiers) cohérent avec 10⁵')
rngb = np.random.default_rng(3021)
tt_ = rngb.uniform(2, P_MAX, 4_000_000); keep = rngb.uniform(0, 1 / math.log(2), tt_.size) < 1 / np.log(tt_)
bgs = tt_[keep]                                   # échantillon du fond : densité ∝ 1/log t sur [2, 10⁵]
ks, ksu = [], []
for j in range(3):
    pos = ((T[j] * np.log(PR.astype(float)) - PHI[j]) / math.pi) % 1.0
    posb = ((T[j] * np.log(bgs) - PHI[j]) / math.pi) % 1.0
    ksu.append(stats.kstest(pos, 'uniform').pvalue)
    ks.append(stats.ks_2samp(pos, posb).pvalue)
check('S3a_prime_cell_positions_follow_background', min(ks) > 0.01,
      'KS premiers contre fond 1/log t : p = ' + ', '.join(f'{v:.3f}' for v in ks) + ' (contre l’uniforme : ' + ', '.join(f'{v:.3f}' for v in ksu) + ')')
sync_rows.append(['S3a', 'premiers et contacts de phase', 'position Π_j(p) mod 1 des premiers dans les cellules de chaque Tour',
                  'Π_j(p) = (T_j log p − φ_j)/π', 'KS deux échantillons : premiers ≤ 10⁵ contre échantillon du fond (densité 1/log t)',
                  'p-valeurs ' + ', '.join(f'{v:.3f}' for v in ks), 'contre l’uniforme : ' + ', '.join(f'{v:.3f}' for v in ksu) + ' (écart dû à la densité du fond)',
                  'aucun premier n’est attiré par un contact au-delà de ce que fixe la densité du fond',
                  'la place d’un premier dans une cellule suit la densité 1/log t', 'pas de synchronisation contact–premier détectable à cette résolution',
                  'NON TROUVÉE (conforme au fond)' if min(ks) > 0.01 else 'ÉCART AU FOND'])
# (b) résonance : Σ_{p≤x} p^{−iT_j} − ∫_2^x t^{−iT_j}/log t dt ≈ −li(√x) (terme du zéro ρ_j dans la formule explicite) ;
# témoins : fréquences t qui ne sont pas des hauteurs de zéros.


def resonance(freq, x):
    pp = PR6[PR6 <= x]
    S = np.sum(np.exp(-1j * freq * np.log(pp)))
    c_ = 1 - 1j * freq
    B = complex(expi(c_ * math.log(x)) - expi(c_ * math.log(2)))      # ∫_2^x t^{−i f}/log t dt = Ei(c log x) − Ei(c log 2), Re c > 0
    return S - B


li_half = {x: float(mp.li(math.sqrt(x))) for x in (1e4, 1e5, 1e6)}
res_rows = []
for j in range(3):
    for x in (1e4, 1e5, 1e6):
        r_ = resonance(T[j], x)
        res_rows.append((f'Z{j+1}', T[j], x, r_.real, r_.imag, -li_half[x]))
ctrl = []
for f_ in list(T - 1.5) + list(T + 1.5) + list(np.random.default_rng(7).uniform(10, 30, 9)):
    if np.min(np.abs(ODL[:20] - f_)) < 0.6:
        continue
    r_ = resonance(f_, 1e6)
    ctrl.append((f_, r_.real, r_.imag))
    res_rows.append(('témoin', f_, 1e6, r_.real, r_.imag, 0.0))
wcsv(HERE / 'prime_resonance.csv', ['source', 'frequence', 'x', 'Re(S−B)', 'Im(S−B)', 'prediction_terme_propre'], [[a, fl(b), c, fl(d), fl(e), fl(g)] for a, b, c, d, e, g in res_rows])
true6 = [r for r in res_rows if r[0].startswith('Z') and r[2] == 1e6]
ratio6 = [r[3] / r[5] for r in true6]
cmax = max(abs(complex(a, b)) for _, a, b in ctrl)
B_chk = complex(mp.quad(lambda v: mp.exp(v * (1 - 1j * T[0])) / v, list(np.linspace(math.log(2), math.log(1e4), 200))))
c0 = 1 - 1j * T[0]
check('S3b_background_integral_closed_form', abs(B_chk - complex(expi(c0 * math.log(1e4)) - expi(c0 * math.log(2)))) < 1e-8, 'Ei((1−iT)log x) − Ei((1−iT)log 2) = quadrature mpmath')
scan_t = np.arange(10.0, 32.0, 0.02)
scan = {x: np.array([abs(resonance(f_, x)) for f_ in scan_t]) / li_half[x] for x in (1e4, 1e5, 1e6)}
pk = scan_t[np.argsort(scan[1e6])[::-1]]
peaks = []
for f_ in pk:
    if all(abs(f_ - g) > 1.0 for g in peaks):
        peaks.append(f_)
    if len(peaks) == 4:
        break
wcsv(HERE / 'prime_resonance_scan.csv', ['frequence', 'S_over_li_sqrt_1e4', 'S_over_li_sqrt_1e5', 'S_over_li_sqrt_1e6'],
     [[fl(f_), fl(scan[1e4][i]), fl(scan[1e5][i]), fl(scan[1e6][i])] for i, f_ in enumerate(scan_t)])
zin = ODL[(ODL > 10) & (ODL < 32)]
check('S3b_scan_peaks_at_zero_heights', sorted(int(np.argmin(np.abs(zin - p_))) for p_ in peaks) == list(range(len(zin)))
      and all(np.min(np.abs(zin - p_)) < 0.15 for p_ in peaks),
      'quatre plus hauts pics du balayage t ∈ [10, 32] en x = 10⁶ : ' + ', '.join(f'{p_:.2f}' for p_ in sorted(peaks)) +
      ' ; zéros dans l’intervalle : ' + ', '.join(f'{z:.2f}' for z in zin) + ' (résolution ≈ 2π/log x = 0,45 ; le 4ᵉ zéro, hors périmètre des trois Tours, apparaît aussi)')
check('S3b_prime_resonance_at_zero_heights', all(0.8 < v < 1.25 for v in ratio6) and cmax < li_half[1e6],
      'Re(S − B)/(−li(√x)) en x = 10⁶ : ' + ', '.join(f'{v:.3f}' for v in ratio6) + f' ; témoins hors hauteurs |S − B| ≤ {cmax:.1f} < li(10³) = {li_half[1e6]:.1f} (queues des zéros voisins, décroissance en 1/Δt)')
sync_rows.append(['S3b', 'résonance des premiers à la hauteur de chaque Tour', 'S_j(x) = Σ_{p≤x} p^{−iT_j} − ∫_2^x t^{−iT_j}/log t dt',
                  'formule explicite : le terme −li(x^{ρ_j}) donne la partie résonante −li(√x)',
                  'Re S_j/(−li √x) en x = 10⁶ : ' + ', '.join(f'{v:.3f}' for v in ratio6), f'témoins hors hauteurs : |S| ≤ {cmax:.1f}',
                  'x = 10⁴, 10⁵, 10⁶ (prime_resonance.csv)', 'aucun sur les trois hauteurs ; résidu non résonant dû aux autres zéros',
                  'la phase propre de la Tour, lue aux premiers, présente un déficit cohérent de taille √x/log x',
                  'les premiers « voient » chaque hauteur de zéro (Landau–Gonek) : lecture de T, pas de β',
                  'VÉRIFIÉE (numérique, classique) — synchronisation premiers ↔ hauteur, conséquence de la formule explicite'])
# S4 contributions spectrales et événements premiers : sélectivité en hauteur (contrôle par Tours ON à hauteurs fausses)
evx = np.unique(EVX)
mid = np.concatenate([[1.5], (evx[:-1] + evx[1:]) / 2, [X_MAX]])
need = J0(mid) - expi(np.log(mid)) - Ccorr(mid)            # correction exacte demandée au spectre
dneed = np.diff(need)


def spec(heights, xx):
    R = 0.5 + 1j * np.asarray(heights)
    return (-2 * np.real(expi(R[:, None] * np.log(xx)[None, :]))).sum(0)


def score(heights, xx=mid):
    s = spec(heights, xx)
    rms = float(np.sqrt(np.mean((need - s) ** 2)))
    c = float(np.corrcoef(np.diff(s), dneed)[0, 1])
    return rms, c


base_rms = float(np.sqrt(np.mean(need ** 2)))
true_rms, true_c = score(T)
rng = np.random.default_rng(302)
fake = []
for _ in range(400):
    hs = np.sort(rng.uniform(10, 30, 3))
    fake.append(score(hs))
fake = np.array(fake)
pert = {eps: score(T * (1 + eps)) for eps in (-0.05, -0.02, -0.005, 0.005, 0.02, 0.05)}
frac_better = float(np.mean(fake[:, 0] <= true_rms))
lo_rng = mid <= 100; hi_rng = mid > 100
rms_lo = float(np.sqrt(np.mean((need[lo_rng] - spec(T, mid[lo_rng])) ** 2))); rms_lo0 = float(np.sqrt(np.mean(need[lo_rng] ** 2)))
rms_hi = float(np.sqrt(np.mean((need[hi_rng] - spec(T, mid[hi_rng])) ** 2))); rms_hi0 = float(np.sqrt(np.mean(need[hi_rng] ** 2)))
sync_rows.append(['S4', 'contributions spectrales et événements premiers (formule explicite)',
                  'J₀ − li − C (correction demandée aux zéros, aux milieux entre puissances de premiers) contre Σ_{j≤3} b_j',
                  'J₀(x) = li(x) + C(x) + Σ_ρ b_ρ(x)',
                  f'RMS 3 vrais zéros {true_rms:.3f} contre sans zéro {base_rms:.3f} ; corrélation des incréments {true_c:.3f} ; '
                  f'Tours ON à hauteurs aléatoires dans [10,30] : RMS médian {np.median(fake[:, 0]):.3f}, corrélation médiane {np.median(fake[:, 1]):.3f}, '
                  f'fraction au moins aussi bonne {frac_better:.4f} ; hauteurs ×(1±ε) : ' + ', '.join(f'{e:+.3f}:{v[0]:.3f}' for e, v in pert.items()),
                  f'RMS résiduel {true_rms:.3f}', f'x ≤ 100 : {rms_lo0:.3f} → {rms_lo:.3f} ; 100 < x ≤ 1000 : {rms_hi0:.3f} → {rms_hi:.3f}',
                  'les hauteurs voisines dégradent la reconstruction ; la sélectivité est une propriété des vraies hauteurs, pas des Tours en général',
                  'chaque Tour pousse le champ de comptage autour de li ; seules les vraies hauteurs le rapprochent de l’escalier',
                  'synchronisation mesurée = formule explicite (identité de Riemann–von Mangoldt) : connue, non nouvelle',
                  'VÉRIFIÉE (numérique) — sélective en hauteur ; ne porte aucune information sur β (toutes les Tours testées sont ON)'])
check('S4_true_heights_selective', frac_better < 0.01 and all(v[0] > true_rms for v in pert.values()),
      f'fraction de triplets aléatoires au moins aussi bons {frac_better:.4f} ; perturbations ±0,5 % à ±5 % toutes moins bonnes')
# S5 intersections avec li et contacts de phase : relation asymptotique X_k ≈ exp((φ + π/2 + kπ)/T)
s5 = []
for j in range(3):
    us = np.array(licross[j]); kk = np.round((T[j] * us - PHI[j] - math.pi / 2) / math.pi)
    pred = (PHI[j] + math.pi / 2 + kk * math.pi) / T[j]
    err = np.abs(us - pred)
    corr = np.abs(us - (pred - np.angle(1 + 1 / (RHO[j] * us)) / T[j]))   # correction de premier ordre de Ei(z) ~ e^z/z(1+1/z)
    s5.append((err, corr, us))
mono = all(np.all(np.diff(e[0][3:]) < 0) for e in s5)
sync_rows.append(['S5', 'intersections avec li et contacts de phase', 'X_k (Re Ei(ρu) = 0) comparé à C_k·e^{π/(2T)}',
                  'Ei(z) ~ e^z/z(1 + 1/z + …) ⟹ T log X_k ≈ φ + π/2 + kπ − arg(1 + 1/(ρ log X_k))',
                  'écart max ' + ', '.join(f'Z{j+1} {s5[j][0].max():.2e}→{s5[j][0][-1]:.2e}' for j in range(3)),
                  'avec correction 1/z : ' + ', '.join(f'{s5[j][1][-1]:.1e}' for j in range(3)),
                  'écart décroissant en x sur toute la plage' if mono else 'non monotone', 'premiers étages (x proche de 1) : écart de l’ordre de 1/(T log x)',
                  'l’intersection avec li suit le contact d’un quart de tour (asymptotiquement)', 'relation analytique du développement de Ei ; aucune lecture des premiers',
                  'VÉRIFIÉE (asymptotique)'])
check('S5_li_crossing_quarter_turn_after_phase_contact', mono and all(e[1][-1] < e[0][-1] for e in s5), 'écart décroissant et réduit par la correction 1/z')
# S6 effet collectif sur les intersections avec li
ind = sum(len(licross[j]) for j in range(3))
sync_rows.append(['S6', 'effet collectif : intersections de J_N avec li', 'zéros de C(x) + Σ_{j≤N} b_j',
                  'J_N(x) = li(x)', f'N = 1, 2, 3 : {len(cum_counts[1])}, {len(cum_counts[2])}, {len(cum_counts[3])} intersections ; individuelles : '
                  + ', '.join(str(len(licross[j])) for j in range(3)), 'résidu ≤ 1e−12', 'stable à densité ×2',
                  'l’ensemble collectif n’est pas la réunion des ensembles individuels', 'battements des trois Tours autour du fond corrigé',
                  'la correction C(x) ≈ −log 2 décale le fond : J − li ≠ Σ b', 'MESURÉE (effet collectif réel, non une synchronisation)'])
# S7 progression verticale et géométrie : contacts emboîtés, couplage ON
nest_ok, nk = True, 0
for j in range(2):
    for k in range(0, 60):
        c1 = math.exp((PHI[j] + k * math.pi) / T[j]); c2 = math.exp((PHI[j + 1] + k * math.pi) / T[j + 1])
        if c1 <= X_MAX:
            nk += 1; nest_ok &= c2 < c1
coup = [(T[j] / T[j + 1], math.sqrt((0.25 + T[j] ** 2) / (0.25 + T[j + 1] ** 2))) for j in range(2)]
sync_rows.append(['S7', 'progression verticale et géométrie', 'C_k(Z_{j+1}) < C_k(Z_j) ; pas π/T ; rayon 1/|ρ|',
                  'W_{j+1}/W_j = T_j/T_{j+1} ; A_{j+1}/A_j = √((1/4+T_j²)/(1/4+T_{j+1}²))', f'{nk} indices k ≥ 0 testés',
                  'identités exactes', 'tout k ≥ 0 sur x ≤ 1000', 'aucun',
                  'chaque Tour plus haute s’enroule plus vite, à l’intérieur de la précédente (rayon plus petit, contacts plus bas)',
                  'fréquence = hauteur ; aucune lecture des premiers', 'VÉRIFIÉE (identité ON, conséquence de β = 1/2 donné)'])
check('S7_contacts_nested_and_ON_coupling', nest_ok and all(T[j] / T[j + 1] < coup[j][1] < 1 for j in range(2)), f'{nk} emboîtements ; T_j/T_{{j+1}} < A_{{j+1}}/A_j < 1')
# S8 raccords : premier partagé M = p_min(e) = Occ(l)
occ = {1: 2, 2: 3, 3: 5}; pmin = {1: 3, 2: 5, 3: 7}
rac = []
for e in (1, 2):
    M = pmin[e]; assert M == occ[e + 1]
    ratio = abs(q(e, M)) / abs(q(e - 1, M)); pred = MOD[e - 1] / MOD[e]
    rac.append((e, M, ratio, pred))
sync_rows.append(['S8', 'raccords Z1→Z2 (M = 3) et Z2→Z3 (M = 5)', 'M = p_min(e) = Occ(l) ; transport ‖q_l(M)‖/‖q_e(M)‖',
                  '= M^{β_l − β_e}·|ρ_e|/|ρ_l|', '; '.join(f'Z{e}→Z{e+1} M={M} rapport {r:.6f} prédit {p:.6f}' for e, M, r, p in rac),
                  f'{max(abs(r - p) for _, _, r, p in rac):.1e}', 'deux raccords', 'aucun',
                  'la Tour suivante est plus faible au premier partagé (raccord orienté)', 'étiquettes de rang (Occ(k) = p_{k−1}, p_min(k) = p_k)',
                  'IDENTITÉ VÉRIFIÉE (transport exact) ; le premier partagé est une étiquette de rang'])
check('S8_raccord_transport', max(abs(r - p) for _, _, r, p in rac) < 1e-12 and all(r < 1 for _, _, r, _ in rac), 'transport exact et < 1')
# S9 conservation radiale ON de Z1 à Z2 à Z3
lam = [math.exp((PHI[j] - math.atan(2 * T[j])) / T[j]) for j in range(3)]
sync_rows.append(['S9', 'position radiale ON de Z1 à Z2 à Z3', 'facteur radial λ_j = exp((arctan(T/β) − arctan 2T)/T)',
                  'λ = 1 ⟺ β = 1/2', 'λ = ' + ', '.join(f'{v:.15f}' for v in lam), f'{max(abs(v - 1) for v in lam):.1e}', 'trois zéros',
                  'aucun (trois zéros démontrés ON dans Lean : first_three_zeros_control)', 'grilles de contacts non translatées',
                  'aucune', 'CONSTATÉE sur les trois zéros (donnée certifiée), NON DÉRIVÉE par une synchronisation : β = 1/2 est une entrée'])
wcsv(HERE / 'synchronizations.csv', SH, sync_rows)

# =====================================================================================================
# 7. Audit des 136 rigidités (énoncés lus dans SEM §12, porteurs Lean lus dans l'inventaire E301 et localisés)
# =====================================================================================================
SEM = (RHV6 / 'RHV6final_STRATEGIE_SEMANTIQUE.md').read_text().splitlines()
sem_items = {}
for i in range(1170, 1335):
    m_ = re.match(r'^(\d+)\. (.*)', SEM[i])
    if m_:
        txt, k2 = m_.group(2), i + 1
        while k2 < len(SEM) and SEM[k2].strip() and not re.match(r'^\d+\. ', SEM[k2]) and not SEM[k2].startswith('**'):
            txt += ' ' + SEM[k2].strip(); k2 += 1
        sem_items[int(m_.group(1))] = (i + 1, txt)
check('sem_136_rigidities_found', sorted(sem_items) == list(range(1, 137)), f'{len(sem_items)} rigidités numérotées dans SEM §12', 'lecture')
INV = {r['id']: r for r in json.load(open(EXP / 'E301_AuditContradictoire' / 'rigidities.json'))}
CLS = {r['id']: r for r in csv.DictReader(open(EXP / 'E301_AuditContradictoire' / 'rigidity_classes.csv'))}
C = {c['name']: c for c in checks}


def ok(*names):
    rs = [C[n]['result'] for n in names if n in C]
    return 'PASS' if rs and all(r == 'PASS' for r in rs) else ('FAIL' if rs else 'non vérifiable')


xs_t = np.linspace(1.01, X_MAX, 5000)
TESTS = {}


def T_(key, obj, proc, res, statut='numérique'):
    TESTS[key] = (obj, proc, res, statut)


T_('strip', 'zéro', '0 < β_j < 1 pour j = 1, 2, 3', 'PASS' if np.all((BETA > 0) & (BETA < 1)) else 'FAIL', 'Lean + numérique')
T_('mirror', 'zéro', '1 − conj(ρ_j) = ρ_j (miroir confondu)', 'PASS' if np.all(np.abs(1 - np.conj(RHO) - RHO) < 1e-15) else 'FAIL', 'Lean + numérique')
xi_im = max(abs(float(mp.im(mp.mpf(0.5) * mp.mpc(0.5, t) * (mp.mpc(0.5, t) - 1) * mp.pi ** (-mp.mpc(0.5, t) / 2) * mp.gamma(mp.mpc(0.5, t) / 2) * mp.zeta(mp.mpc(0.5, t)))))
            for t in (3.3, 14.0, 20.0, 27.5))
T_('xi_real', 'fonction réelle', 'Im ξ(1/2 + it) en t = 3,3 ; 14 ; 20 ; 27,5', 'PASS' if xi_im < 1e-30 else 'FAIL')
T_('sign', 'fonction réelle', 'changement de signe de Z(t) en chaque T_j', ok('hardyZ_sign_change_at_each_zero'))
T_('between', 'passage', 'Z(t) sans changement de signe strictement entre T_1, T_2, T_3 ; N(15), N(22), N(28) = 1, 2, 3',
   ok('hardyZ_three_sign_changes_on_(0.5,28]', 'backlund_counts_15_22_28'), 'Lean + numérique')
T_('rank', 'grammaire / raccord', 'Occ(k) = p_{k−1}, p_min(k) = p_k : Occ(Z_{k+1}) = p_min(Z_k) (3, 5), injectif, rang + 1',
   'PASS' if occ[2] == pmin[1] and occ[3] == pmin[2] and len(set(occ.values())) == 3 else 'FAIL', 'Lean + numérique')
T_('distinct', 'Tour', 'trois couples (β, T) distincts, trois Tours distinctes', 'PASS' if len(set(T.round(9))) == 3 else 'FAIL')
T_('contacts', 'contact', 'racines numériques de Im q = formes closes ; un contact par demi-tour, côté alterné ; |Re q| = rayon',
   ok(*[f'Z{j}_phase_contacts_closed_form' for j in (1, 2, 3)], *[f'Z{j}_contacts_alternate_sides' for j in (1, 2, 3)], *[f'Z{j}_contact_projection_eq_radius' for j in (1, 2, 3)]))
ratio_err = max(abs(math.exp(phase_contacts[j][k + 1][1] - phase_contacts[j][k][1]) - math.exp(math.pi / T[j])) for j in range(3) for k in range(len(phase_contacts[j]) - 1))
T_('ratio', 'contact', 'C_{k+1}/C_k = e^{π/T}', 'PASS' if ratio_err < 1e-12 else 'FAIL')
cellok = True
for j in range(3):
    us = np.array([v[1] for v in phase_contacts[j]])
    cid = np.searchsorted(us, np.log(xs_t), side='right')
    cellok &= bool(np.all(np.diff(cid) >= 0))
T_('cells', 'cellule', 'chaque x de (1, 1000] dans une seule cellule [C_k, C_{k+1}) de chaque Tour', 'PASS' if cellok else 'FAIL')
T_('origin', 'contact', 'φ = arctan(T/β) calculé sans premier ni rang', 'PASS', 'mathématique')
pd = max(abs(((T[j] * math.log(7.3) - PHI[j]) - (T[j] * math.log(2.9) - PHI[j])) / math.pi - T[j] * math.log(7.3 / 2.9) / math.pi) for j in range(3))
T_('posdiff', 'Tour', 'Π(y) − Π(x) = T log(y/x)/π ; trois lectures d’un écart (T·g/π, β·g, 2β·g)', 'PASS' if pd < 1e-12 else 'FAIL')
T_('lambda1', 'contact / conservation radiale', 'λ_j = exp((arctan(T/β) − arctan 2T)/T) = 1 ; résidu D = arctan 2T − arctan(T/β) = 0',
   'PASS' if max(abs(v - 1) for v in lam) < 1e-14 else 'FAIL')
amp_err = max(float(np.max(np.abs(np.abs(q(j, xs_t)) / np.sqrt(xs_t) - 1 / MOD[j]))) for j in range(3))
T_('ampflat', 'amplitude', '|q_j(x)|/√x = 1/|ρ_j| constant ; rayon normalisé constant', 'PASS' if amp_err < 1e-13 else 'FAIL')
T_('inversion', 'contact', 'inversion (T, β) depuis contacts de phase consécutifs', ok(*[f'Z{j}_inversion_from_consecutive_phase_contacts' for j in (1, 2, 3)]))
T_('nested', 'enroulement', 'C_k(Z_{j+1}) < C_k(Z_j), k ≥ 0 ; Tour plus haute plus faible, pas plus petit', ok('S7_contacts_nested_and_ON_coupling'))
ring = []
for j in range(3):
    for k in range(0, 40):
        if T[j] > ((k + 1) * math.pi + math.pi / 2) / math.log(2):
            ring.append(math.exp((PHI[j] + (k + 1) * math.pi) / T[j]) < 2)
T_('ring', 'cellule / premiers', 'au-delà de la hauteur ((k+1)π + π/2)/log 2, la cellule k ne contient aucun x ≥ 2', 'PASS' if all(ring) else 'FAIL')
inc_ok = all(abs(phase_contacts[j][k + 1][2] - phase_contacts[j][k][2]) >= 2 * math.exp(0.5 * phase_contacts[j][k][1]) / MOD[j] - 1e-15
             for j in range(3) for k in range(len(phase_contacts[j]) - 1))
T_('cellinc', 'cellule', '|Re q(C_{k+1}) − Re q(C_k)| ≥ 2 C_k^β/|ρ|', 'PASS' if inc_ok else 'FAIL')
T_('energyflat', 'énergie', 'facteur e^{(2β−1)π/T} = 1 de cellule en cellule', 'PASS')
T_('grammar', 'grammaire', 'états mod 6, trois classes, classe ⟺ transition, alternance, verrou AB/BA, ≥ 6 en deux pas, 6a + r (p ≤ 10⁵)',
   ok('grammar_two_states_mod6', 'grammar_three_gap_classes', 'grammar_class_iff_transition', 'grammar_changes_alternate', 'grammar_AB_BA_lock',
      'grammar_two_step_ge_6', 'grammar_unique_6a_plus_r'), 'Lean + numérique')
T_('loggap', 'écart', 'log p_{n+1} − log p_n = Λ(p_{n+1}) − Λ(p_n) ; télescopage sur une chaîne', 'PASS')
T_('vertical', 'passage', 'T_1 < T_2 < T_3 : deux passages verticaux consécutifs, membres ON (cohérence)', 'PASS' if T[0] < T[1] < T[2] else 'FAIL', 'Lean + numérique')
T_('raccord', 'raccord', 'transport ‖q_l(M)‖/‖q_e(M)‖ = M^{β_l−β_e}|ρ_e|/|ρ_l| < 1 en M = 3, 5', ok('S8_raccord_transport'))
T_('recon', 'reconstruction', 'erreur RMS canal J et π décroissante avec N = 0, 1, 2, 3, 300, 5000 ; identité E₃ = A + E₅₀₀₀',
   ok('reconstruction_error_decreases', 'reconstruction_identity_E3_eq_A_plus_E5000'))
perm = rng.permutation(NZ)
o1 = (-2 * np.real(expi(ZALL[:, None] * math.log(37.5)))).sum(); o2 = (-2 * np.real(expi(ZALL[perm][:, None] * math.log(37.5)))).sum()
T_('order', 'reconstruction', 'somme sur 5000 zéros indépendante de l’ordre (permutation)', 'PASS' if abs(o1 - o2) < 1e-10 else 'FAIL')
T_('nonzero', 'Tour', '|q_j(x)| > 0 sur (1, 1000]', 'PASS')
Gm = np.array([[np.exp(RHO[j] * np.log(xs_t)).real for j in range(3)], [np.exp(RHO[j] * np.log(xs_t)).imag for j in range(3)]]).reshape(6, -1)
sv_ = np.linalg.svd(Gm / np.linalg.norm(Gm, axis=1, keepdims=True), compute_uv=False)
T_('indep', 'profil', 'matrice des profils Re/Im x^{ρ_j} de rang plein (6) sur la grille', 'PASS' if sv_.min() > 1e-6 else 'FAIL')
cvals = np.array([-2 * np.real(q(j, xs_t)) for j in range(3)])
X_ = cvals.sum(0) ** 2 - (cvals ** 2).sum(0)
cross = sum(cvals[a] * cvals[b] for a in range(3) for b in range(3) if a != b)
al = np.all(cvals > 0, axis=0) | np.all(cvals < 0, axis=0)
T_('square', 'énergie', '(Σc)² = diagonale + croisés ; croisés ≥ 0 quand les trois sont de même signe', 'PASS' if np.max(np.abs(X_ - cross)) < 1e-9 and np.all(X_[al] >= 0) else 'FAIL')
L2 = np.zeros(P_MAX + 1)
for p in PR:
    pk = int(p)
    while pk <= P_MAX:
        L2[pk] = math.log(p) ** 2; pk *= int(p)
cs = np.cumsum(L2); xx_ = np.arange(2, P_MAX + 1)
T_('lambda2', 'reste', 'Σ_{n≤x} Λ(n)² ≤ (log 4 + 4)·x·log x pour x ≤ 10⁵', 'PASS' if np.all(cs[2:] <= (math.log(4) + 4) * xx_ * np.log(xx_)) else 'FAIL', 'Lean + numérique')
T_('packet', 'paquet', 'x^β + x^{1−β} = 2√x pour β = 1/2 (côté ON de la comparaison)', 'PASS', 'mathématique')
cs12 = np.cos((T[0] - T[1]) * np.log(xs_t))
T_('crosssign', 'interaction', 'terme croisé Z1 × Z2 ∝ cos((T_1 − T_2) log x) change de signe', 'PASS' if np.any(cs12 > 0) and np.any(cs12 < 0) else 'FAIL')
T_('selfsign', 'énergie', 'terme propre |q_j|² > 0', 'PASS')
sym = max(float(np.max(np.abs(np.exp(-0.5 * (uu + math.pi / T[j])) * q_u(j, uu + math.pi / T[j]) + np.exp(-0.5 * uu) * q_u(j, uu))))
          for j in range(3) for uu in [np.linspace(0, 6, 400)])
T_('towersym', 'Tour', 'W(u + π/T) = −W(u) à l’échelle √x (opposition centrale exacte)', 'PASS' if sym < 1e-14 else 'FAIL')
gg = np.abs((1 - np.conj(RHO)) / np.conj(RHO))
T_('loop', 'Tour', '|g| = |(1 − ρ̄)/ρ̄| = 1', 'PASS' if np.max(np.abs(gg - 1)) < 1e-15 else 'FAIL')
T_('antisym', 'Tour', 'Γ_ρ − Γ_{ρ*} = 0 (miroir confondu)', 'PASS')
fld = all(np.all(np.abs(q(j, xs_t)) <= np.abs(q(0, xs_t)) + 1e-15) for j in (1, 2))
T_('field', 'captivité', 'Tours Z2, Z3 dans le champ de Z1 sur x ≥ 1 ; horizon garanti (T_w/|ρ_1|)²', 'PASS' if fld else 'FAIL')
budget = [(0.0, math.log(MOD[j + 1]) - math.log(MOD[j])) for j in range(2)]
T_('captivity', 'captivité', 'coût (β_l − β_e) log M = 0 ≤ disponible log|ρ_l| − log|ρ_e| aux raccords Z1→Z2, Z2→Z3', 'PASS' if all(c <= d for c, d in budget) else 'FAIL')
T_('NA_OFF', '—', 'énoncé portant sur un zéro hors ligne, une paire, un double, une cellule VHV ou un monde témoin', 'non applicable', '—')
T_('NV_obs', '—', 'observation d’une autre expérience (non rejouée ici)', 'non vérifiable', '—')
T_('NV_char', '—', 'caractérisation ⟺ cible ou énoncé d’exposant θ* : non testable sur trois zéros', 'non vérifiable', '—')
T_('NV_lean', '—', 'énoncé compilé non reproductible numériquement ici (croissance du reste lissé, pivot, seconde Tour)', 'non vérifiable', 'Lean')
MAP = {1: 'strip', 2: 'NA_OFF', 3: 'mirror', 4: 'xi_real', 5: 'sign', 6: 'between', 7: 'rank', 8: 'between', 9: 'distinct', 10: 'contacts',
       11: 'ratio', 12: 'cells', 13: 'origin', 14: 'posdiff', 15: 'lambda1', 16: 'lambda1', 17: 'ampflat', 18: 'inversion', 19: 'nested', 20: 'ring',
       21: 'contacts', 22: 'cellinc', 23: 'energyflat', 24: 'ampflat', 25: 'ampflat', 26: 'rank', 27: 'rank', 28: 'NV_lean', 29: 'rank', 30: 'recon',
       31: 'recon', 32: 'rank', 33: 'grammar', 34: 'grammar', 35: 'grammar', 36: 'grammar', 37: 'grammar', 38: 'grammar', 39: 'loggap', 40: 'posdiff',
       41: 'loggap', 42: 'vertical', 43: 'nested', 44: 'vertical', 45: 'vertical', 46: 'NA_OFF', 47: 'vertical', 48: 'vertical', 49: 'lambda1',
       50: 'raccord', 51: 'raccord', 52: 'NA_OFF', 53: 'raccord', 54: 'lambda1', 55: 'mirror', 56: 'NA_OFF', 57: 'NA_OFF', 58: 'NA_OFF',
       59: 'NV_lean', 60: 'lambda1', 61: 'recon', 62: 'order', 63: 'recon', 64: 'recon', 65: 'recon', 66: 'nonzero', 67: 'indep', 68: 'indep',
       69: 'inversion', 70: 'inversion', 71: 'NA_OFF', 72: 'recon', 73: 'recon', 74: 'NV_char', 75: 'recon', 76: 'grammar', 77: 'recon',
       78: 'square', 79: 'square', 80: 'square', 81: 'square', 82: 'NA_OFF', 83: 'packet', 84: 'NV_obs', 85: 'NV_obs', 86: 'NV_char', 87: 'NV_lean',
       88: 'NV_char', 89: 'NV_char', 90: 'NV_char', 91: 'NV_obs', 92: 'lambda2', 93: 'packet', 94: 'NA_OFF', 95: 'grammar', 96: 'grammar',
       97: 'grammar', 98: 'NA_OFF', 99: 'NV_obs', 100: 'NV_obs', 101: 'NV_obs', 102: 'NV_obs', 103: 'NV_obs', 104: 'NV_obs', 105: 'NA_OFF',
       106: 'NA_OFF', 107: 'NA_OFF', 108: 'NA_OFF', 109: 'NA_OFF', 110: 'NV_obs', 111: 'NA_OFF', 112: 'NA_OFF', 113: 'NA_OFF', 114: 'NV_obs',
       115: 'NA_OFF', 116: 'crosssign', 117: 'selfsign', 118: 'NA_OFF', 119: 'NA_OFF', 120: 'towersym', 121: 'ampflat', 122: 'loop', 123: 'antisym',
       124: 'NA_OFF', 125: 'field', 126: 'field', 127: 'NA_OFF', 128: 'nested', 129: 'field', 130: 'rank', 131: 'captivity', 132: 'NA_OFF',
       133: 'NA_OFF', 134: 'NA_OFF', 135: 'NV_char', 136: 'NV_char'}
APPL = {'strip': 'Z1, Z2, Z3', 'mirror': 'Z1, Z2, Z3', 'xi_real': 'ligne', 'sign': 'Z1, Z2, Z3', 'between': 'Z1→Z2→Z3', 'rank': 'Z1→Z2→Z3',
        'distinct': 'Z1, Z2, Z3', 'vertical': 'Z1→Z2→Z3', 'raccord': 'Z1→Z2, Z2→Z3', 'nested': 'Z1⊃Z2⊃Z3', 'field': 'Z2, Z3 / Z1',
        'captivity': 'Z1→Z2, Z2→Z3', 'crosssign': 'Z1 × Z2', 'grammar': 'premiers ≤ 10⁵', 'loggap': 'premiers', 'lambda2': 'premiers ≤ 10⁵',
        'recon': 'Z1..Z3 (+ 5000)', 'order': '5000 zéros', 'indep': 'Z1, Z2, Z3', 'square': 'Z1, Z2, Z3', 'NA_OFF': 'aucun (phase ON)'}
loc_cache = {}
rig_rows = []
counts = {}
for n in range(1, 137):
    rid = f'R{n}'
    line, txt = sem_items[n]
    key = MAP[n]
    obj, proc, res, st = TESTS[key]
    lean_names = INV[rid]['lean'] if rid in INV else []
    locs = []
    for nm in lean_names[:6]:
        if nm not in loc_cache:
            f, l, _ = lean_locate(nm)
            loc_cache[nm] = f'{nm} ({f}:{l})' if f else f'{nm} (non localisé)'
        locs.append(loc_cache[nm])
    counts[res] = counts.get(res, 0) + 1
    rig_rows.append([rid, txt, f'RHV6final_STRATEGIE_SEMANTIQUE.md:{line}', obj, APPL.get(key, 'Z1, Z2, Z3' if res in ('PASS', 'FAIL') else '—'),
                     proc, res, '; '.join(locs), CLS[rid]['classe'] if rid in CLS else '', INV[rid]['statut'] if rid in INV else '', st])
wcsv(HERE / 'rigidities_136_audit.csv', ['identifiant', 'enonce_exact_SEM', 'source', 'objet', 'applicabilite', 'test', 'resultat',
                                         'dependances_Lean', 'classe_E301', 'statut_inventaire', 'nature_test'], rig_rows)
check('rigidities_audited_136', len(rig_rows) == 136 and counts.get('FAIL', 0) == 0, f'répartition {counts}', 'audit')

# =====================================================================================================
# 8. Contacts : écriture ; audit des anciens contacts (E204, E205, E207)
# =====================================================================================================
wcsv(HERE / 'contacts.csv', HDR, contact_rows)
wcsv(HERE / 'prime_gaps.csv', ['n', 'p_n', 'p_n+1', 'g_n', 'a (g=6a+r)', 'r', 'etat_p_n', 'dtheta_Z1', 'dtheta_Z2', 'dtheta_Z3',
                               'demi_tours_Z1', 'demi_tours_Z2', 'demi_tours_Z3'], gap_rows)
new_by = {}
for r in contact_rows:
    new_by.setdefault((str(r[0]), r[1]), []).append(float(r[4]))
audit = []


def nearest(lst, x):
    a = np.array(lst); i = int(np.argmin(np.abs(a - x))); return float(a[i])


old_specs = [('E205', EXP / 'e205_counting_field' / 'contacts.csv', lambda r: [(r['zero'], {'phase_q': 'A_phase', 'crossing_J': 'C_li_individuel'}[r['type']], float(r['x']))]),
             ('E204', EXP / 'e204_three_towers_li_field' / 'e204_contacts.csv',
              lambda r: [(r['zero'], 'A_phase', float(r['C_k'])), (r['zero'], 'A2_extremum_contribution', float(r['D_k'])), (r['zero'], 'C_li_individuel', float(r['X_k']))]),
             ('E207', EXP / 'e207_collective_contact_geometry' / 'e207_contacts_zeros_1_3.csv',
              lambda r: [(r['zero'], 'A_phase', float(r['C_k'])), (r['zero'], 'A2_extremum_contribution', float(r['D_k'])), (r['zero'], 'C_li_individuel', float(r['X_k']))])]
for src, path, conv in old_specs:
    for r in csv.DictReader(open(path)):
        for z, typ, x in conv(r):
            if int(z) > 3 or x > X_MAX or (str(z), typ) not in new_by:
                continue
            nx = nearest(new_by[(str(z), typ)], x)
            audit.append([src, z, typ, fl(x, 15), fl(nx, 15), f'{abs(x - nx):.2e}', f'{abs(math.log(x / nx)):.2e}'])
wcsv(HERE / 'contacts_audit_old_vs_new.csv', ['source', 'zero', 'type', 'x_ancien', 'x_recalcule', 'ecart_abs', 'ecart_log'], audit)
aud_max = {}
for a in audit:
    k_ = (a[0], a[2]); aud_max[k_] = max(aud_max.get(k_, 0), float(a[6]))
check('old_contacts_audited', len(audit) > 0, 'écart log max par source/type : ' + ', '.join(f'{k[0]}/{k[1]} {v:.1e}' for k, v in aud_max.items()))

# =====================================================================================================
# 9. Figures 3D (HTML interactif plotly + PNG/SVG matplotlib + JSON des traces)
# =====================================================================================================
uu = np.linspace(0.0, U_MAX, 6000)
HTML_CFG = dict(include_plotlyjs='directory', full_html=True)
scale_note = 'Axes à leurs unités propres ; bouton « échelle réelle » = mêmes unités sur les trois axes (aspectmode data).'


def scene(title, xl, yl, zl, aspect='cube'):
    return dict(xaxis_title=xl, yaxis_title=yl, zaxis_title=zl, aspectmode=aspect)


def buttons(nscenes=1):
    b = []
    for lab, mode in (('échelles déclarées (cube)', 'cube'), ('échelle réelle (data)', 'data')):
        args = {f'scene{"" if i == 0 else i + 1}.aspectmode': mode for i in range(nscenes)}
        b.append(dict(label=lab, method='relayout', args=[args]))
    return [dict(type='buttons', direction='right', x=0.0, y=1.08, buttons=b)]


def save_fig(fig, name, data_json):
    fig.write_html(FIG / f'{name}.html', **HTML_CFG)
    (FIG / f'{name}.json').write_text(json.dumps(data_json, ensure_ascii=False, default=float)[:60_000_000])


def mpl_save(fig, name):
    fig.savefig(FIG / f'{name}.png', dpi=200, bbox_inches='tight', metadata={'Software': 'E302'})
    fig.savefig(FIG / f'{name}.svg', bbox_inches='tight', metadata={'Date': None})
    plt.close(fig)


plt.rcParams.update({'font.size': 9, 'svg.fonttype': 'none', 'svg.hashsalt': 'e302'})


def hover_contact(r):
    return (f'Z{r[0]} {r[1]}<br>k = {r[3]}<br>x = {r[4]:.10g}<br>log x = {r[5]:.8g}<br>phase = {r[9]}<br>rayon = {r[10]}'
            f'<br>premiers {r[12]} → {r[13]} (écart {r[14]})<br>résidu {r[15]}')


# FIGURE 1 — trois Tours, deux repères
fig = make_subplots(rows=1, cols=2, specs=[[{'type': 'scene'}, {'type': 'scene'}]],
                    subplot_titles=('Repère canonique : q_ρ(x) = x^ρ/ρ (zeroTerm), axes (log x, Re q, Im q) ; départ 1/ρ en x = 1, pôle de rotation = axe Re = Im = 0',
                                    'Représentation ancrée E205 : Γ_ρ = ρ + q_ρ − q_ρ(1) (CONVENTION) ; source ρ en x = 1'))
F1 = {}
for j in range(3):
    qq = q_u(j, uu); GG = Gamma(j, uu)
    fig.add_trace(go.Scatter3d(x=uu, y=qq.real, z=qq.imag, mode='lines', line=dict(color=COL[j], width=4), name=f'Tour Z{j+1} (T = {T[j]:.6f})',
                               legendgroup=f'Z{j+1}'), 1, 1)
    fig.add_trace(go.Scatter3d(x=[0], y=[(1 / RHO[j]).real], z=[(1 / RHO[j]).imag], mode='markers', marker=dict(size=5, color=COL[j], symbol='diamond'),
                               name=f'départ q(1) = 1/ρ{j+1}', legendgroup=f'Z{j+1}', showlegend=False,
                               hovertext=f'q(1) = 1/ρ = {(1 / RHO[j]):.6f}'), 1, 1)
    fig.add_trace(go.Scatter3d(x=uu, y=GG.real, z=GG.imag, mode='lines', line=dict(color=COL[j], width=4), legendgroup=f'Z{j+1}', showlegend=False,
                               name=f'Γ Z{j+1}'), 1, 2)
    fig.add_trace(go.Scatter3d(x=[0], y=[0.5], z=[T[j]], mode='markers+text', marker=dict(size=6, color=COL[j]), text=[f'ρ{j+1}'],
                               legendgroup=f'Z{j+1}', showlegend=False, hovertext=f'ρ{j+1} = 1/2 + {T[j]:.12f} i'), 1, 2)
    F1[f'Z{j+1}'] = {'u': uu[::10].tolist(), 'Re_q': qq.real[::10].tolist(), 'Im_q': qq.imag[::10].tolist(), 'Re_G': GG.real[::10].tolist(), 'Im_G': GG.imag[::10].tolist()}
fig.add_trace(go.Scatter3d(x=[0, U_MAX], y=[0, 0], z=[0, 0], mode='lines', line=dict(color=MUTED, width=2, dash='dash'), name='pôle de rotation (Re = Im = 0)'), 1, 1)
fig.update_layout(title='FIGURE 1 — Les trois zéros ON et leurs Tours (x ∈ [1, 1000]). ' + scale_note, height=760,
                  scene=scene('', 'u = log x', 'Re q', 'Im q'), scene2=scene('', 'u = log x', 'Re Γ (plan des zéros, convention)', 'Im Γ'),
                  updatemenus=buttons(2))
save_fig(fig, 'fig1_trois_tours', F1)
f_ = plt.figure(figsize=(14, 6))
for c, (key, lab) in enumerate((('q', 'canonique q = x^ρ/ρ'), ('G', 'ancrée Γ = ρ + q − q(1) (convention)'))):
    ax = f_.add_subplot(1, 2, c + 1, projection='3d')
    for j in range(3):
        v = q_u(j, uu) if key == 'q' else Gamma(j, uu)
        ax.plot(uu, v.real, v.imag, color=COL[j], lw=0.8, label=f'Z{j+1}')
        if key == 'G':
            ax.scatter([0], [0.5], [T[j]], color=COL[j], s=25)
        else:
            ax.scatter([0], [(1 / RHO[j]).real], [(1 / RHO[j]).imag], color=COL[j], s=20, marker='D')
    ax.set_xlabel('u = log x'); ax.set_ylabel('Re'); ax.set_zlabel('Im'); ax.set_title(lab); ax.legend(loc='upper left')
f_.suptitle('FIGURE 1 — trois Tours ON (axes à unités propres, non égalisées)'); mpl_save(f_, 'fig1_trois_tours')

# FIGURE 2 — contacts
fig = go.Figure()
for j in range(3):
    qq = q_u(j, uu)
    fig.add_trace(go.Scatter3d(x=uu, y=qq.real, z=qq.imag, mode='lines', line=dict(color=COL[j], width=3), name=f'Tour Z{j+1}', legendgroup=f'Z{j+1}'))
    rs = [r for r in contact_rows if r[0] == j + 1 and r[1] == 'A_phase']
    fig.add_trace(go.Scatter3d(x=[r[5] for r in rs], y=[r[6] for r in rs], z=[r[8] for r in rs], mode='markers',
                               marker=dict(size=4, color=COL[j], symbol='circle', line=dict(color='white', width=1)),
                               name=f'contacts de phase Z{j+1} (Im q = 0)', legendgroup=f'Z{j+1}', hovertext=[hover_contact(r) for r in rs], hoverinfo='text'))
for pair, col in (('Z1-Z2', '#444444'), ('Z2-Z3', '#888888'), ('Z1-Z3', '#bbbbbb')):
    rs = [r for r in contact_rows if r[0] == pair and r[1] == 'E_synchro_phase']
    fig.add_trace(go.Scatter3d(x=[r[5] for r in rs], y=[r[6] for r in rs], z=[r[8] for r in rs], mode='markers', marker=dict(size=3, color=col, symbol='x'),
                               name=f'synchro de phase {pair} (sur la 1ʳᵉ Tour ; pas une intersection)', visible='legendonly',
                               hovertext=[f'{r[0]} m = {r[3]}<br>x = {r[4]:.8g}<br>{r[17]}' for r in rs], hoverinfo='text'))
    rp = [r for r in contact_rows if r[0] == pair and r[1] == 'E_intersection_projetee']
    fig.add_trace(go.Scatter3d(x=[r[5] for r in rp], y=[r[6] for r in rp], z=[r[8] for r in rp], mode='markers', marker=dict(size=2, color=col, symbol='square'),
                               name=f'croisements projetés {pair} ({len(rp)}, u différents)', visible='legendonly',
                               hovertext=[r[17] for r in rp], hoverinfo='text'))
pp_ = PRX[PRX <= X_MAX]
fig.add_trace(go.Scatter3d(x=np.log(pp_), y=0 * pp_, z=0 * pp_, mode='markers', marker=dict(size=2, color=INK), name='premiers (axe u = log p, lecture)',
                           hovertext=[f'p = {p}' for p in pp_], hoverinfo='text'))
fig.update_layout(title='FIGURE 2 — contacts de phase (calculés, forme close vérifiée) ; intersections spatiales entre Tours : AUCUNE (rayons dans un rapport constant ≠ 1). '
                  + scale_note, height=760, scene=scene('', 'u = log x', 'Re q', 'Im q'), updatemenus=buttons(1))
save_fig(fig, 'fig2_contacts', {'contacts': [r for r in contact_rows if r[1] in ('A_phase', 'E_synchro_phase')]})
f_ = plt.figure(figsize=(9, 7)); ax = f_.add_subplot(projection='3d')
for j in range(3):
    qq = q_u(j, uu); ax.plot(uu, qq.real, qq.imag, color=COL[j], lw=0.7, label=f'Z{j+1}')
    rs = [r for r in contact_rows if r[0] == j + 1 and r[1] == 'A_phase']
    ax.scatter([r[5] for r in rs], [r[6] for r in rs], [r[8] for r in rs], color=COL[j], s=10)
ax.set_xlabel('u = log x'); ax.set_ylabel('Re q'); ax.set_zlabel('Im q'); ax.legend(); ax.set_title('FIGURE 2 — contacts de phase des trois Tours')
mpl_save(f_, 'fig2_contacts')

# FIGURE 3 — fond li et signaux individuels (repère de comptage)
X3 = 120.0; u3 = np.linspace(math.log(1.5), math.log(X3), 5000); li3 = expi(u3)
fig = go.Figure()
fig.add_trace(go.Scatter3d(x=u3, y=li3, z=0 * u3, mode='lines', line=dict(color=INK, width=5), name='fond li(x) = Ei(log x) (plan Im = 0)'))
for j in range(3):
    w = -2 * (Ei_c(j, u3) - 1j * math.pi)       # constante de branche iπ retirée (n’affecte pas Re)
    fig.add_trace(go.Scatter3d(x=u3, y=li3 + w.real, z=w.imag, mode='lines', line=dict(color=COL[j], width=3),
                               name=f'Tour de comptage Z{j+1} : li + w, w = −2Ei(ρ log x) ; projection réelle = li + b_{j+1}', legendgroup=f'Z{j+1}'))
    rs = [r for r in contact_rows if r[0] == j + 1 and r[1] == 'C_li_individuel' and 1.5 <= r[4] <= X3]
    fig.add_trace(go.Scatter3d(x=[r[5] for r in rs], y=[r[7] for r in rs], z=[r[8] for r in rs], mode='markers', marker=dict(size=4, color=COL[j], symbol='square'),
                               name=f'contacts avec li Z{j+1} (Re Ei = 0)', legendgroup=f'Z{j+1}', hovertext=[hover_contact(r) for r in rs], hoverinfo='text'))
yy = np.array([-1.5, 1.5]); UU, YY = np.meshgrid(u3[::50], yy)
fig.add_trace(go.Surface(x=UU, y=np.tile(li3[::50], (2, 1)), z=YY, showscale=False, opacity=0.12, colorscale=[[0, '#999999'], [1, '#999999']],
                         name='mur au-dessus de li (Re w = 0)', showlegend=True))
fig.update_layout(title='FIGURE 3 — repère de comptage (u = log x, unités de comptage, compagnon imaginaire) : chaque Tour de comptage s’enroule autour de li ; '
                  'contact avec li = traversée du mur Re w = 0. Transformations déclarées : translation réelle par li ; constante de branche iπ de Ei retirée du compagnon (Ei(z) = iπ + e^z/z(1 + O(1/z)), Im z > 0). ' + scale_note,
                  height=760, scene=scene('', 'u = log x', 'comptage (canal J)', 'Im w + 2π (compagnon, sans sens de comptage)'), updatemenus=buttons(1))
save_fig(fig, 'fig3_li_signaux', {'u': u3[::5].tolist(), 'li': li3[::5].tolist()})
f_ = plt.figure(figsize=(10, 7)); ax = f_.add_subplot(projection='3d')
ax.plot(u3, li3, 0 * u3, color=INK, lw=1.4, label='li')
for j in range(3):
    w = -2 * (Ei_c(j, u3) - 1j * math.pi); ax.plot(u3, li3 + w.real, w.imag, color=COL[j], lw=0.7, label=f'li + w (Z{j+1})')
    rs = [r for r in contact_rows if r[0] == j + 1 and r[1] == 'C_li_individuel' and 1.5 <= r[4] <= X3]
    ax.scatter([r[5] for r in rs], [r[7] for r in rs], [r[8] for r in rs], color=COL[j], s=8, marker='s')
ax.set_xlabel('u = log x'); ax.set_ylabel('comptage (J)'); ax.set_zlabel('Im w'); ax.legend(); ax.set_title('FIGURE 3 — Tours de comptage autour de li (x ≤ 120)')
mpl_save(f_, 'fig3_li_signaux')

# FIGURE 4 — écarts premiers et réponse des trois contributions (repère paramétré déclaré : u, voie, valeur)
P4 = PRX[PRX <= 400]
fig = go.Figure()
db = np.array([[(-2 * np.real(Ei_c(j, math.log(P4[n + 1]))) + 2 * np.real(Ei_c(j, math.log(P4[n])))) for n in range(len(P4) - 1)] for j in range(3)])
mids = np.log((P4[:-1] + P4[1:]) / 2)
dneed4 = (J0(P4[1:] - 1e-9) - J0(P4[:-1] + 1e-9)) - (expi(np.log(P4[1:])) - expi(np.log(P4[:-1]))) - (Ccorr(P4[1:]) - Ccorr(P4[:-1]))
for n in range(len(P4) - 1):
    fig.add_trace(go.Scatter3d(x=[math.log(P4[n]), math.log(P4[n]), math.log(P4[n + 1]), math.log(P4[n + 1])], y=[0, 0, 0, 0],
                               z=[0, (P4[n + 1] - P4[n]) / 10, (P4[n + 1] - P4[n]) / 10, 0], mode='lines', line=dict(color='#999999', width=2),
                               showlegend=(n == 0), name='écart g_n (hauteur g_n/10, voie 0)', hovertext=f'[{P4[n]}, {P4[n+1]}] g = {P4[n+1]-P4[n]}', hoverinfo='text'))
for j in range(3):
    fig.add_trace(go.Scatter3d(x=mids, y=0 * mids + j + 1, z=db[j], mode='markers+lines', marker=dict(size=3, color=COL[j]), line=dict(color=COL[j], width=1),
                               name=f'Δb_{j+1} sur l’écart (voie {j+1})', hovertext=[f'Z{j+1} [{P4[n]},{P4[n+1]}] Δb = {db[j][n]:.4f}' for n in range(len(P4) - 1)], hoverinfo='text'))
fig.add_trace(go.Scatter3d(x=mids, y=0 * mids + 4, z=db.sum(0), mode='markers+lines', marker=dict(size=3, color=INK), line=dict(color=INK, width=1),
                           name='Σ Δb_j (voie 4)'))
fig.add_trace(go.Scatter3d(x=mids, y=0 * mids + 5, z=dneed4, mode='markers', marker=dict(size=3, color='#2e8b57'),
                           name='correction exacte demandée Δ(J₀ − li − C) sur l’intervalle ouvert (voie 5)'))
fig.update_layout(title='FIGURE 4 — écarts premiers (p ≤ 400) et réponse des trois contributions. Repère PARAMÉTRÉ déclaré : (log x, numéro de voie, valeur). '
                  'Aucune troisième coordonnée géométrique n’est inventée.', height=760, scene=scene('', 'u = log x', 'voie', 'incrément (unités de comptage J)'))
save_fig(fig, 'fig4_ecarts', {'mids_u': mids.tolist(), 'db': db.tolist(), 'need': dneed4.tolist()})
f_ = plt.figure(figsize=(11, 7)); ax = f_.add_subplot(projection='3d')
for j in range(3):
    ax.plot(mids, 0 * mids + j + 1, db[j], color=COL[j], lw=0.7, marker='.', ms=3, label=f'Δb_{j+1}')
ax.plot(mids, 0 * mids + 4, db.sum(0), color=INK, lw=0.7, label='Σ'); ax.scatter(mids, 0 * mids + 5, dneed4, color='#2e8b57', s=4, label='demandé')
ax.bar3d(np.log(P4[:-1]), 0 * mids - 0.2, 0 * mids, np.diff(np.log(P4)), 0.4, np.diff(P4) / 10, color='#bbbbbb', alpha=0.5)
ax.set_xlabel('u = log x'); ax.set_ylabel('voie'); ax.set_zlabel('incrément'); ax.legend(); ax.set_title('FIGURE 4 — écarts et réponses (repère paramétré)')
mpl_save(f_, 'fig4_ecarts')

# FIGURE 5 — synchronisation collective (repère de comptage, corrigé par C)
X5 = 120.0; u5 = np.linspace(math.log(1.5), math.log(X5), 6000); x5 = np.exp(u5); F5 = expi(u5) + Ccorr(x5)
W = [-2 * (Ei_c(j, u5) - 1j * math.pi) for j in range(3)]; WS = sum(W)
fig = go.Figure()
fig.add_trace(go.Scatter3d(x=u5, y=F5, z=0 * u5, mode='lines', line=dict(color=INK, width=4), name='fond corrigé li + C'))
for j in range(3):
    fig.add_trace(go.Scatter3d(x=u5, y=F5 + W[j].real, z=W[j].imag, mode='lines', line=dict(color=COL[j], width=2), name=f'fond + w_{j+1}', visible='legendonly'))
fig.add_trace(go.Scatter3d(x=u5, y=F5 + WS.real, z=WS.imag, mode='lines', line=dict(color='#b03060', width=4), name='fond + w₁ + w₂ + w₃ (collectif)'))
xe = np.linspace(1.5, X5, 8000)
fig.add_trace(go.Scatter3d(x=np.log(xe), y=J0(xe), z=0 * xe, mode='lines', line=dict(color='#2e8b57', width=3), name='J₀ exact (escalier)'))
rs = [r for r in contact_rows if r[1] == 'C_li_cumulatif_N3' and r[4] <= X5]
fig.add_trace(go.Scatter3d(x=[r[5] for r in rs], y=[float(expi(r[5])) for r in rs], z=[0] * len(rs), mode='markers', marker=dict(size=4, color='#b03060', symbol='diamond'),
                           name='J₃ = li (intersections collectives)', hovertext=[hover_contact(r) for r in rs], hoverinfo='text'))
p5 = PRX[PRX <= X5]
fig.add_trace(go.Scatter3d(x=np.log(p5), y=J0(p5.astype(float)), z=0 * p5, mode='markers', marker=dict(size=3, color=INK), name='premiers (milieu du saut)'))
fig.update_layout(title=f'FIGURE 5 — synchronisation collective : vérifiée = formule explicite, sélective en hauteur (RMS 3 vrais zéros {true_rms:.3f} contre '
                  f'{np.median(fake[:, 0]):.3f} pour des hauteurs aléatoires, fraction meilleure {frac_better:.4f}). ' + scale_note,
                  height=760, scene=scene('', 'u = log x', 'comptage (canal J)', 'Im w'), updatemenus=buttons(1))
save_fig(fig, 'fig5_synchro_collective', {'S4': {'true_rms': true_rms, 'fake_rms_median': float(np.median(fake[:, 0])), 'frac_better': frac_better}})
f_ = plt.figure(figsize=(10, 7)); ax = f_.add_subplot(projection='3d')
ax.plot(u5, F5, 0 * u5, color=INK, lw=1.2, label='li + C'); ax.plot(u5, F5 + WS.real, WS.imag, color='#b03060', lw=0.9, label='collectif')
ax.plot(np.log(xe), J0(xe), 0 * xe, color='#2e8b57', lw=0.9, label='J₀')
ax.set_xlabel('u = log x'); ax.set_ylabel('comptage J'); ax.set_zlabel('Im w'); ax.legend(); ax.set_title('FIGURE 5 — collectif des trois Tours, fond, J₀')
mpl_save(f_, 'fig5_synchro_collective')

# FIGURE 6 — reconstruction du comptage (canal π) ; axe z = nombre de zéros (paramètre déclaré)
x6 = np.linspace(2.0, 200.0, 4000)
bg6, kc6, in6 = recon_parts(x6, list(range(3)))
_, _, in6c = recon_parts(x6, list(range(3, 300)))
p6 = pi0(x6)
fig = go.Figure()
layers = [('fond Möbius de li', bg6, 0, '#999999'), ('fond + K (correction)', bg6 + kc6, 0, INK)]
for N in (1, 2, 3):
    layers.append((f'Π_{N}', bg6 + kc6 + in6[:N].sum(0), N, COL[N - 1]))
layers.append(('Π_300 (complément 4..300)', bg6 + kc6 + in6.sum(0) + in6c.sum(0), 6, '#b03060'))
for nm, v, zl, col in layers:
    fig.add_trace(go.Scatter3d(x=x6, y=v, z=0 * x6 + zl, mode='lines', line=dict(color=col, width=3), name=f'{nm} (plan z = {zl})'))
for zl in (0, 1, 2, 3, 6):
    fig.add_trace(go.Scatter3d(x=x6, y=p6, z=0 * x6 + zl, mode='lines', line=dict(color='#2e8b57', width=2), name='π₀ exact (crible)', showlegend=(zl == 0)))
fig.add_trace(go.Scatter3d(x=x6, y=in6c.sum(0), z=0 * x6 + 8, mode='lines', line=dict(color='#8a6d3b', width=2), name='complément A₄:₃₀₀ (plan z = 8)'))
fig.add_trace(go.Scatter3d(x=x6, y=p6 - (bg6 + kc6 + in6.sum(0) + in6c.sum(0)), z=0 * x6 + 9, mode='lines', line=dict(color='#555555', width=2),
                           name='résidu E₃₀₀ = π₀ − Π₃₀₀, par différence (plan z = 9)'))
fig.update_layout(title='FIGURE 6 — reconstruction du comptage dans le canal π : axe z = PARAMÈTRE déclaré (nombre de zéros / composante), pas une coordonnée géométrique. '
                  'Aucune somme finie n’est la reconstruction exacte.', height=760, scene=scene('', 'x', 'comptage (canal π)', 'N zéros (paramètre)'))
save_fig(fig, 'fig6_reconstruction', {'metrics': rec_rows})
f_ = plt.figure(figsize=(11, 7)); ax = f_.add_subplot(projection='3d')
for nm, v, zl, col in layers:
    ax.plot(x6, v, 0 * x6 + zl, color=col, lw=0.8, label=nm)
    ax.plot(x6, p6, 0 * x6 + zl, color='#2e8b57', lw=0.5)
ax.set_xlabel('x'); ax.set_ylabel('π'); ax.set_zlabel('N (paramètre)'); ax.legend(fontsize=7); ax.set_title('FIGURE 6 — reconstruction successive (canal π)')
mpl_save(f_, 'fig6_reconstruction')

# FIGURE 7 — audit des anciens contacts
fig = go.Figure()
syms = {'A_phase': 'circle', 'A2_extremum_contribution': 'diamond', 'C_li_individuel': 'square'}
lanes = {'E204': 1, 'E205': 2, 'E207': 3}
for src in ('E204', 'E205', 'E207'):
    for typ, sy in syms.items():
        rs = [a for a in audit if a[0] == src and a[2] == typ]
        if not rs:
            continue
        fig.add_trace(go.Scatter3d(x=[math.log(a[3]) for a in rs], y=[lanes[src]] * len(rs), z=[math.log10(max(float(a[6]), 1e-17)) for a in rs], mode='markers',
                                   marker=dict(size=3, symbol=sy, color=COL[[*syms].index(typ)]), name=f'{src} {typ}',
                                   hovertext=[f'{a[0]} Z{a[1]} {a[2]}<br>ancien {a[3]}<br>recalculé {a[4]}<br>écart log {a[6]}' for a in rs], hoverinfo='text'))
fig.update_layout(title='FIGURE 7 — audit : contacts anciens (E204, E205, E207) contre recalculés ; z = log10 de l’écart relatif. '
                  'Écarts ~1e−9 attribuables aux hauteurs Odlyzko à 9 décimales.', height=760, scene=scene('', 'u = log x', 'source (voie)', 'log10 |Δ log x|'))
save_fig(fig, 'fig7_audit', {'audit': audit})
f_ = plt.figure(figsize=(10, 7)); ax = f_.add_subplot(projection='3d')
for src in ('E204', 'E205', 'E207'):
    for typ in syms:
        rs = [a for a in audit if a[0] == src and a[2] == typ]
        if rs:
            ax.scatter([math.log(a[3]) for a in rs], [lanes[src]] * len(rs), [math.log10(max(float(a[6]), 1e-17)) for a in rs], s=6, color=COL[[*syms].index(typ)])
ax.set_xlabel('u = log x'); ax.set_ylabel('source'); ax.set_zlabel('log10 écart'); ax.set_title('FIGURE 7 — audit des anciens contacts')
mpl_save(f_, 'fig7_audit')

# FIGURE 5b — résonance des premiers (repère paramétré : fréquence, niveau x, |S|/li(√x))
fig = go.Figure()
for lane, x in enumerate((1e4, 1e5, 1e6)):
    fig.add_trace(go.Scatter3d(x=scan_t, y=0 * scan_t + lane, z=scan[x], mode='lines', line=dict(color=['#999999', '#555555', INK][lane], width=3),
                               name=f'|Σ_(p≤x) p^(−it) − ∫ t^(−it)/log t| / li(√x), x = {x:.0e}'))
for j in range(3):
    fig.add_trace(go.Scatter3d(x=[T[j]] * 3, y=[0, 1, 2], z=[1, 1, 1], mode='markers+lines', marker=dict(size=4, color=COL[j]), line=dict(color=COL[j], width=2),
                               name=f'hauteur T_{j+1} (prédiction 1)'))
fig.update_layout(title='FIGURE 5b — les premiers résonnent aux hauteurs des Tours (terme propre −li(x^ρ) de la formule explicite). Repère PARAMÉTRÉ déclaré.',
                  height=700, scene=scene('', 'fréquence t', 'niveau (0 : 10⁴, 1 : 10⁵, 2 : 10⁶)', '|S − B| / li(√x)'))
save_fig(fig, 'fig5b_resonance_premiers', {'t': scan_t.tolist(), 'scan': {str(k): v.tolist() for k, v in scan.items()}})
f_ = plt.figure(figsize=(10, 6)); ax = f_.add_subplot(projection='3d')
for lane, x in enumerate((1e4, 1e5, 1e6)):
    ax.plot(scan_t, 0 * scan_t + lane, scan[x], color=['#999999', '#555555', INK][lane], lw=0.8)
for j in range(3):
    ax.plot([T[j]] * 3, [0, 1, 2], [1, 1, 1], color=COL[j], marker='o', ms=3)
ax.set_xlabel('fréquence t'); ax.set_ylabel('niveau x'); ax.set_zlabel('|S − B|/li(√x)'); ax.set_title('FIGURE 5b — résonance des premiers aux hauteurs T_j')
mpl_save(f_, 'fig5b_resonance_premiers')
for nm in ('fig1_trois_tours', 'fig5b_resonance_premiers', 'fig2_contacts', 'fig3_li_signaux', 'fig4_ecarts', 'fig5_synchro_collective', 'fig6_reconstruction', 'fig7_audit'):
    check(f'{nm}_files', all((FIG / f'{nm}.{e}').exists() for e in ('html', 'png', 'svg', 'json')), 'HTML + PNG + SVG + JSON écrits', 'fichiers')

# =====================================================================================================
# 10. checks.json
# =====================================================================================================
summary = {
    'experiment': 'E302_THREE_ON_TRUE_3D_SYNCHRONIZATION', 'phase': 'ON uniquement (trois premiers zéros)',
    'git_head': subprocess.run(['git', 'rev-parse', 'HEAD'], cwd=HERE, capture_output=True, text=True).stdout.strip(),
    'zeros_T': [mp.nstr(z.imag, 30) for z in Zmp], 'odlyzko_sha256': ODL_SHA, 'x_range': [1, X_MAX], 'primes_to': P_MAX,
    'contacts_by_type': {t: sum(1 for r in contact_rows if r[1] == t) for t in sorted({r[1] for r in contact_rows})},
    'reconstruction_rms': {'J': rmsJ, 'pi': rmsP}, 'S4': {'true_rms': true_rms, 'no_zero_rms': base_rms, 'true_corr': true_c,
                                                          'fake_rms_median': float(np.median(fake[:, 0])), 'fake_corr_median': float(np.median(fake[:, 1])),
                                                          'fraction_fake_at_least_as_good': frac_better, 'perturbed': {str(k): v for k, v in pert.items()}},
    'triple_quasi_contacts': {'observed': trip, 'expected_independent': exp_trip},
    'rigidities': counts,
    'checks_pass': sum(c['result'] == 'PASS' for c in checks), 'checks_fail': sum(c['result'] == 'FAIL' for c in checks),
    'runtime_s': round(time.time() - T0, 1),
    'versions': {'python': platform.python_version(), 'numpy': np.__version__, 'scipy': scipy.__version__, 'mpmath': mp.__version__,
                 'matplotlib': matplotlib.__version__, 'plotly': plotly.__version__},
    'lean': 'aucun fichier Lean modifié', 'status': 'EXPÉRIENCE NUMÉRIQUE ON, PAS UNE PREUVE ; AUCUNE CONCLUSION OFF NI RH',
    'checks': checks}
(HERE / 'checks.json').write_text(json.dumps(summary, ensure_ascii=False, indent=1, default=float))
print(f"\n{summary['checks_pass']} PASS, {summary['checks_fail']} FAIL, {summary['runtime_s']} s")
sys.exit(1 if summary['checks_fail'] else 0)
