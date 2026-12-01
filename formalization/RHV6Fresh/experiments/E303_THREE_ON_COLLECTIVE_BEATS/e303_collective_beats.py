#!/usr/bin/env python3
"""E303 — synchronisation des trois premières Tours ON comme SUPERPOSITION de contributions réelles et INTERFÉRENCES de phase,
événements du signal collectif et écarts premiers (2026-10-14 ; version reconstruite après la correction de l'auteur).

Correction de l'auteur (intégrée partout) :
  * Synchronisation = superposition des trois contributions + interférences de phase. Ce n'est PAS l'alignement des contacts
    des trois Tours : c'est la construction d'un signal résultant unique par contributions constructives et destructives.
  * Les zéros conjugués ρ̄_j = 1/2 − iT_j sont les partenaires des ρ_j : la paire donne q_ρ + q_ρ̄ = 2 Re q_ρ (oscillation
    RÉELLE) dans le canal brut, et −li(x^ρ) − li(x^ρ̄) = −2 Re Ei(ρ log x) dans le canal de comptage. Ce ne sont pas des Tours
    supplémentaires ; ils ne sont comptés qu'une fois (contrôle de double comptage E4).
  * L'énergie quadratique du signal réel contient DEUX échelles : différences T_j − T_k (battements lents) et sommes T_j + T_k,
    2T_j (oscillations rapides).
  * Étape suivante : isoler les événements du signal collectif (notamment dans les fenêtres de la première Tour) et établir leur
    relation avec les écarts premiers, sans faire du but `:399` une condition préalable.

Retiré comme contradictoire avec cette correction (version précédente, non publiée) : le canal « contacts Im Q_N = 0 » (propriété de
la seule somme complexe, annulée par les conjugués ; alignement de contacts) et la lecture de |Q_N|² comme « le » signal de
battement (c'est seulement la partie lente de l'énergie du signal réel, contrôle E6).

Objets exacts (u = log x ; coefficient 1/ρ conservé ; aucune normalisation dans les calculs de référence) :
  q_j(x) = x^{ρ_j}/ρ_j ;  S_N(x) = Σ_{j≤N} (q_j + q̄_j) = 2 Σ_{j≤N} Re q_j   (canal brut, signal réel collectif) ;
  C_N(x) = Σ_{j≤N} (−li(x^{ρ_j}) − li(x^{ρ̄_j})) = −2 Σ_{j≤N} Re Ei(ρ_j log x)   (canal de comptage ; li(x^ρ) := Ei(ρ log x)) ;
  J_N = li + C + C_N ;  π_N = Σ_n μ(n)/n J_N(x^{1/n}).

Événements du signal collectif (calculés SANS premiers ; six définitions, jamais mélangées) :
  S_zero     S_N = 0                       S_extrema  dS_N/dx = 0  (≡ extrema du comptage, E9)
  S_seuil    S_N/√x = ±c, c = Σ_{j≤N} 1/|ρ_j| (moitié de l'amplitude maximale, fixée par les zéros seuls)
  E_lent     extrema de la partie lente de S_N²/x (différences de fréquences ; N ≥ 2)
  C_zero     C_N = 0                       C_extrema  dC_N/dx = 0 (mêmes abscisses que S_extrema)
Fenêtres de la première Tour : intervalles entre zéros consécutifs de S_1 (demi-périodes π/T₁ en log x).

Premiers : comparaison seulement. Calibration x ∈ [2, 100], validation ]100, 10⁴]. Témoins : 200 triplets de hauteurs uniformes
dans [10, 30] (graine 303) et deux témoins déterministes (T + 1,5 ; 1,1·T). Aucun zéro hors ligne n'est simulé.
"""
from pathlib import Path
import csv, json, math, time, sys
from multiprocessing import Pool
import numpy as np
from scipy.special import expi, exp1
from scipy.optimize import brentq
import mpmath as mp
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import plotly.graph_objects as go
from plotly.subplots import make_subplots

T0 = time.time()
HERE = Path(__file__).resolve().parent
EXP = HERE.parent
FIG = HERE / 'figures'
FIG.mkdir(exist_ok=True)
X_MAX = 10_000
X_CAL = 100.0
NW = 200
COL = ['#2a78b5', '#c4632b', '#6f4ea8']          # paires Z1, Z2, Z3 (ordre fixe, palette d'E302)
INK, MUTED, PRIMEC = '#222222', '#777777', '#2e8b57'
mp.mp.dps = 30
T_AUTH_STR = ['14.134725141734693790', '21.022039638771554993', '25.010857580145688763']
T_AUTH = np.array([float(s) for s in T_AUTH_STR])
checks, LOG = [], []


def log(*a):
    s = ' '.join(str(v) for v in a)
    print(s, flush=True); LOG.append(s)


def check(name, ok, detail=''):
    checks.append({'name': name, 'result': 'PASS' if ok else 'FAIL', 'detail': str(detail)})
    log(('PASS ' if ok else 'FAIL ') + name + ' :: ' + str(detail)[:260])


# ============================================================ 0. zéros, premiers, objets exacts =========================
ODL = np.loadtxt(EXP / 'data' / 'odlyzko_zeros1_first5000.txt')
for j in range(3):
    z = mp.zeta(mp.mpc('0.5', T_AUTH_STR[j]))
    check(f'K0.{j+1} ρ_{j+1} = 1/2 + i{T_AUTH_STR[j][:8]}… est un zéro de ζ et égale Odlyzko', abs(z) < 1e-18 and abs(ODL[j] - T_AUTH[j]) < 1e-9,
          f'|ζ(ρ)| = {float(abs(z)):.1e}')

sv = np.ones(X_MAX + 400, bool); sv[:2] = False
for p in range(2, math.isqrt(len(sv)) + 1):
    if sv[p]:
        sv[p * p::p] = False
PR = np.flatnonzero(sv)
PRX = PR[PR <= X_MAX]
EV = []
for p in PR:
    qq, k = int(p), 1
    while qq <= X_MAX + 400:
        EV.append((qq, 1.0 / k)); qq *= int(p); k += 1
EVX = np.array([e[0] for e in EV], float); EVW = np.array([e[1] for e in EV])


def mobius(n):
    r, m, p = 1, n, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            r = -r
        p += 1
    return -r if m > 1 else r


MU = {n: mobius(n) for n in range(1, 20)}


def rhos(T, beta=0.5):
    return beta + 1j * np.asarray(T, float)


def q_terms(T, u, N, conj=False):
    """termes exacts e^{ρu}/ρ (ou ρ̄) pour j ≤ N, matrice (len u, N)."""
    r = rhos(T[:N]); r = np.conj(r) if conj else r
    return np.exp(np.outer(np.atleast_1d(u), r)) / r


def S(T, u, N):
    """signal réel collectif S_N = Σ (q_ρ + q_ρ̄) = 2 Σ Re q_ρ (paires conjuguées comptées UNE fois)."""
    return 2 * np.real(q_terms(T, u, N)).sum(1)


def Cpair(T, x, N, beta=0.5):
    """canal de comptage C_N = Σ_{j≤N} −2 Re Ei(ρ_j log x) (= −li(x^ρ) − li(x^ρ̄), branche Ei(ρ log x))."""
    r = rhos(T[:N], beta)
    lx = np.log(np.atleast_1d(np.asarray(x, float)))
    return (-2 * np.real(expi(np.outer(lx, r)))).sum(1)


def J0(x):
    x = np.atleast_1d(np.asarray(x, float))
    return (x[:, None] >= EVX[None, :]) @ EVW


def Cc(x, K=200):
    x = np.atleast_1d(np.asarray(x, float))
    return -math.log(2) + np.sum(exp1(2 * np.arange(1, K + 1)[:, None] * np.log(x)[None, :]), axis=0)


def li(x):
    return expi(np.log(np.atleast_1d(np.asarray(x, float))))


def pi_exact(x):
    return np.searchsorted(PR, np.atleast_1d(x), side='right').astype(float)


def mob_sum(x, g):
    """Σ_n μ(n)/n g(x^{1/n}) sur les y = x^{1/n} ≥ 2."""
    x = np.atleast_1d(np.asarray(x, float)); out = np.zeros_like(x)
    for n in range(1, 15):
        if MU[n] == 0:
            continue
        y = x ** (1.0 / n); m = y >= 2
        if not m.any():
            break
        out[m] += MU[n] / n * g(y[m])
    return out


def pi_base(x):
    return mob_sum(x, lambda y: li(y) + Cc(y))


def pi_zero_part(T, x, N):
    return mob_sum(x, lambda y: Cpair(T, y, N)) if N > 0 else np.zeros(len(np.atleast_1d(x)))


def JN(T, y, N):
    y = np.atleast_1d(np.asarray(y, float)); out = np.zeros_like(y); m = y >= 2
    out[m] = li(y[m]) + Cc(y[m]) + (Cpair(T, y[m], N) if N > 0 else 0)
    return out


def dpiN(T, x, N):
    x = np.atleast_1d(np.asarray(x, float)); out = np.zeros_like(x)
    for n in range(1, 15):
        if MU[n] == 0:
            continue
        y = x ** (1.0 / n); m = y >= 2
        if not m.any():
            break
        yy = y[m]; ly = np.log(yy)
        d = 1 / ly - 1 / (yy * (yy ** 2 - 1) * ly)
        if N > 0:
            d = d - 2 * np.real(np.exp(np.outer(ly, rhos(T[:N]) - 1))).sum(1) / ly
        out[m] += MU[n] / n * d * yy / (n * x[m])
    return out


# ============================================================ 1. paires conjuguées : contrôles E1–E4 ====================
rA = rhos(T_AUTH); th = np.angle(rA); mod = np.abs(rA)
uchk = np.linspace(math.log(2), math.log(X_MAX), 4001)
qp, qm = q_terms(T_AUTH, uchk, 3), q_terms(T_AUTH, uchk, 3, conj=True)
check('E1 conjugués : q_ρ̄ = conj(q_ρ), donc q_ρ + q_ρ̄ = 2 Re q_ρ (oscillation réelle, partie imaginaire nulle)',
      np.max(np.abs(qm - np.conj(qp))) < 1e-9 * np.max(np.abs(qp)) and np.max(np.abs((qp + qm).imag)) < 1e-9 * np.max(np.abs(qp)),
      f'écart relatif {np.max(np.abs(qm - np.conj(qp))) / np.max(np.abs(qp)):.1e}')
form = 2 * np.exp(uchk / 2)[:, None] / np.sqrt(T_AUTH ** 2 + 0.25) * np.cos(np.outer(uchk, T_AUTH) - np.arctan(2 * T_AUTH))
check('E2 sur la ligne : 2 Re q_ρ(x) = 2√x/√(T² + 1/4)·cos(T log x − arctan 2T) (les trois paires)',
      np.max(np.abs(2 * qp.real - form)) < 1e-9 * np.max(np.abs(form)), f'écart relatif {np.max(np.abs(2 * qp.real - form)) / np.max(np.abs(form)):.1e}')
li_br, li_naive = [], []
for xv in (10.0, 50.0, 1000.0):
    for j in range(3):
        r = mp.mpc(0.5, T_AUTH_STR[j]); lx = mp.log(xv)
        pair = -mp.ei(r * lx) - mp.ei(mp.conj(r) * lx)
        li_br.append(float(abs(pair - Cpair(T_AUTH[j:j + 1], xv, 1)[0])))
        li_naive.append(float(abs(-mp.li(mp.mpf(xv) ** r) - mp.li(mp.mpf(xv) ** mp.conj(r)) - Cpair(T_AUTH[j:j + 1], xv, 1)[0])))
check('E3 canal de comptage : −li(x^ρ) − li(x^ρ̄) = −2 Re Ei(ρ log x) avec li(x^ρ) := Ei(ρ log x) (mpmath) ; la branche naïve '
      'li(puissance principale) donne un autre nombre : la branche est imposée', max(li_br) < 1e-10 and min(li_naive) > 1e-3,
      f'écart branche Ei {max(li_br):.1e} ; écart branche naïve ≥ {min(li_naive):.2f}')
S3c = S(T_AUTH, uchk, 3)
check('E4 double comptage : S₃ = Σ_j (q_ρj + q_ρ̄j) contient chaque paire une seule fois ; ajouter encore les conjugués la doublerait',
      np.max(np.abs(S3c - np.real(qp + qm).sum(1))) < 1e-9 * np.max(np.abs(qp))
      and np.max(np.abs((S3c + np.real(qm).sum(1) * 2) - 2 * S3c)) < 1e-9 * np.max(np.abs(qp)), 'S₃ + 2Σ Re q_ρ̄ = 2S₃')

# ============================================================ 2. énergie : deux échelles d'interférence (E5–E8) =======
a = 1 / mod
s3n = S3c / np.exp(uchk / 2)


def slow_part(u, N, T=T_AUTH):
    r = rhos(T[:N]); aa = 1 / np.abs(r); tt = np.angle(r)
    out = 2 * (aa ** 2).sum() + 0 * u
    for j in range(N):
        for k in range(j + 1, N):
            out = out + 4 * aa[j] * aa[k] * np.cos((T[j] - T[k]) * u - (tt[j] - tt[k]))
    return out


def fast_part(u, N, T=T_AUTH):
    r = rhos(T[:N]); aa = 1 / np.abs(r); tt = np.angle(r)
    out = 0 * u
    for j in range(N):
        out = out + 2 * aa[j] ** 2 * np.cos(2 * T[j] * u - 2 * tt[j])
        for k in range(j + 1, N):
            out = out + 4 * aa[j] * aa[k] * np.cos((T[j] + T[k]) * u - (tt[j] + tt[k]))
    return out


check('E5 énergie du signal réel : S₃²/x = partie lente (différences T_j − T_k) + partie rapide (sommes T_j + T_k et 2T_j)',
      np.max(np.abs(s3n ** 2 - slow_part(uchk, 3) - fast_part(uchk, 3))) < 1e-12, 'cos·cos = ½cos(différence) + ½cos(somme)')
check('E6 partie lente = 2|Q₃|²/x (Q₃ = q₁ + q₂ + q₃ sans conjugués) : le battement de la somme complexe n\'est que la partie lente',
      np.max(np.abs(slow_part(uchk, 3) - 2 * np.abs(q_terms(T_AUTH, uchk, 3).sum(1)) ** 2 / np.exp(uchk))) < 1e-12, '')
u_e = np.linspace(math.log(2), math.log(X_MAX), 400001)
sl, fs = slow_part(u_e, 3), fast_part(u_e, 3)
VAR_SLOW = 16 * sum((a[j] * a[k]) ** 2 / 2 for j in range(3) for k in range(j + 1, 3))
VAR_FAST = sum(4 * a[j] ** 4 / 2 for j in range(3)) + 16 * sum((a[j] * a[k]) ** 2 / 2 for j in range(3) for k in range(j + 1, 3))
check('E7 moyenne de S₃²/x = 2Σ1/|ρ|² ; variance lente = Σ_{j<k} 8a_j²a_k² ; variance rapide = Σ_j 2a_j⁴ + Σ_{j<k} 8a_j²a_k² (a = 1/|ρ|)',
      abs((sl + fs).mean() - 2 * (a ** 2).sum()) / (2 * (a ** 2).sum()) < 0.02 and abs(sl.var() - VAR_SLOW) / VAR_SLOW < 0.05
      and abs(fs.var() - VAR_FAST) / VAR_FAST < 0.05, f'lente {sl.var():.3e}/{VAR_SLOW:.3e}, rapide {fs.var():.3e}/{VAR_FAST:.3e}')
beat_tab = []
for (j, k) in ((0, 1), (1, 2), (0, 2)):
    for kind, fr, ph in (('difference', T_AUTH[k] - T_AUTH[j], th[k] - th[j]), ('somme', T_AUTH[j] + T_AUTH[k], th[j] + th[k])):
        P = 2 * math.pi / fr
        beat_tab.append({'paire': f'Z{j+1}-Z{k+1}', 'echelle': kind, 'frequence_en_logx': fr, 'periode_en_logx': P,
                         'facteur_en_x_par_periode': math.exp(P), 'amplitude_dans_S2_sur_x': 4 * a[j] * a[k], 'phase': ph})
for j in range(3):
    fr = 2 * T_AUTH[j]
    beat_tab.append({'paire': f'Z{j+1}-Z{j+1}', 'echelle': 'somme (2T)', 'frequence_en_logx': fr, 'periode_en_logx': 2 * math.pi / fr,
                     'facteur_en_x_par_periode': math.exp(2 * math.pi / fr), 'amplitude_dans_S2_sur_x': 2 * a[j] ** 2, 'phase': 2 * th[j]})
P12 = 2 * math.pi / (T_AUTH[1] - T_AUTH[0])
c0 = np.cos((T_AUTH[1] - T_AUTH[0]) * uchk - (th[1] - th[0])); c1 = np.cos((T_AUTH[1] - T_AUTH[0]) * (uchk + P12) - (th[1] - th[0]))
check('E8 battement lent Z1–Z2 de période exacte 2π/(T₂ − T₁) en log x ; en x, une période multiplie x par e^P (espacement variable)',
      np.max(np.abs(c0 - c1)) < 1e-12, f'P = {P12:.5f}, e^P = {math.exp(P12):.4f}')
cons = []
ulo, uhi = math.log(2), math.log(X_MAX)
for b in beat_tab:
    if b['echelle'] == 'somme (2T)':
        continue
    fr, ph = b['frequence_en_logx'], b['phase']
    for typ, off in (('constructif', 0.0), ('destructif', math.pi)):
        for m in range(math.ceil((fr * ulo - ph - off) / (2 * math.pi)), math.floor((fr * uhi - ph - off) / (2 * math.pi)) + 1):
            uu = (ph + off + 2 * math.pi * m) / fr
            cons.append({'paire': b['paire'], 'echelle': b['echelle'], 'type': typ, 'm': m, 'u_logx': uu, 'x': math.exp(uu)})
with open(HERE / 'interference_scales.csv', 'w', newline='') as fh:
    w = csv.DictWriter(fh, fieldnames=list(beat_tab[0].keys())); w.writeheader(); w.writerows(beat_tab)
with open(HERE / 'interference_points.csv', 'w', newline='') as fh:
    w = csv.DictWriter(fh, fieldnames=list(cons[0].keys())); w.writeheader(); w.writerows(cons)

# ============================================================ 3. événements du signal collectif =======================
UG = np.arange(math.log(1.5), math.log(X_MAX * 1.05), 1.5e-4)
CHANNELS = ['S_zero', 'S_extrema', 'S_seuil', 'E_lent', 'C_zero', 'C_extrema']
CH_FR = {'S_zero': 'S_N = 0', 'S_extrema': 'extrema de S_N', 'S_seuil': 'S_N/√x = ±c', 'E_lent': 'extrema de l\'énergie lente',
         'C_zero': 'C_N = 0 (comptage)', 'C_extrema': 'extrema de C_N (comptage)'}


def channel_funcs(T, N, ch):
    r = rhos(T[:N]); cthr = (1 / np.abs(r)).sum()
    if ch == 'S_zero':
        return [lambda u: 2 * np.real(np.exp(np.outer(np.atleast_1d(u), r - 0.5)) / r).sum(1)]
    if ch in ('S_extrema', 'C_extrema'):
        sg = 1.0 if ch == 'S_extrema' else -1.0       # dS/dx = 2x^{-1/2} Σ cos(Tu) ; dC/dx = −(1/log x)·dS/dx
        return [lambda u: sg * 2 * np.real(np.exp(np.outer(np.atleast_1d(u), r - 0.5))).sum(1)]
    if ch == 'S_seuil':
        g = lambda u: 2 * np.real(np.exp(np.outer(np.atleast_1d(u), r - 0.5)) / r).sum(1)
        return [lambda u: g(u) - cthr, lambda u: g(u) + cthr]
    if ch == 'E_lent':
        if N < 2:
            return []
        aa = 1 / np.abs(r); tt = np.angle(r)
        return [lambda u: sum(-4 * aa[j] * aa[k] * (T[j] - T[k]) * np.sin((T[j] - T[k]) * np.atleast_1d(u) - (tt[j] - tt[k]))
                              for j in range(N) for k in range(j + 1, N))]
    if ch == 'C_zero':
        return [lambda u: Cpair(T, np.exp(np.atleast_1d(u)), N)]
    raise ValueError(ch)


def events(T, N, ch, ug=UG, refine=True):
    out = []
    for fi, f in enumerate(channel_funcs(T, N, ch)):
        v = f(ug); s = np.sign(v)
        for i in np.flatnonzero(s[:-1] * s[1:] < 0):
            uu = brentq(lambda t: f(np.array([t]))[0], ug[i], ug[i + 1], xtol=1e-13) if refine else \
                ug[i] - v[i] * (ug[i + 1] - ug[i]) / (v[i + 1] - v[i])
            if ch == 'S_seuil':
                kind = '+c' if fi == 0 else '-c'
            elif ch in ('S_extrema', 'E_lent', 'C_extrema'):
                kind = 'max' if v[i] > 0 else 'min'
            else:
                kind = 'montant' if v[i] < 0 else 'descendant'
            out.append((uu, kind))
    out.sort()
    if not out:
        return np.array([]), []
    u = np.array([o[0] for o in out]); kinds = [o[1] for o in out]
    m = (u >= ulo) & (u <= uhi)
    return u[m], [k for k, mm in zip(kinds, m) if mm]


EVT = {}
for ch in CHANNELS:
    for N in (1, 2, 3):
        EVT[(ch, N)] = events(T_AUTH, N, ch)
        log(f'événements {ch:10s} N={N} : {len(EVT[(ch, N)][0])}')
check('E9 extrema de S_N ≡ extrema de C_N (dC_N/dx = −(1/log x)·dS_N/dx, N = 1, 2, 3) : mêmes abscisses',
      all(len(EVT[('S_extrema', N)][0]) == len(EVT[('C_extrema', N)][0]) and np.allclose(EVT[('S_extrema', N)][0], EVT[('C_extrema', N)][0], atol=1e-10) for N in (1, 2, 3)),
      [len(EVT[('S_extrema', N)][0]) for N in (1, 2, 3)])
xs_ = np.exp(uchk[200:210]); h = 1e-6
dC = (Cpair(T_AUTH, xs_ * (1 + h), 3) - Cpair(T_AUTH, xs_ * (1 - h), 3)) / (2 * h * xs_)
dS = (S(T_AUTH, np.log(xs_ * (1 + h)), 3) - S(T_AUTH, np.log(xs_ * (1 - h)), 3)) / (2 * h * xs_)
check('E10 dC₃/dx = −(dS₃/dx)/log x (numérique)', np.max(np.abs(dC + dS / np.log(xs_)) / np.abs(dC).max()) < 1e-5, '')
check('E11 N = 1 : zéros de S₁ en T₁u − arctan 2T₁ = π/2 + kπ (fenêtres de la première Tour, longueur π/T₁ en log x) ; '
      'extrema en T₁u = π/2 + kπ (aveugles à β)',
      np.max(np.abs(np.cos(T_AUTH[0] * EVT[('S_zero', 1)][0] - th[0]))) < 1e-8 and np.max(np.abs(np.cos(T_AUTH[0] * EVT[('S_extrema', 1)][0]))) < 1e-8
      and np.max(np.abs(np.diff(EVT[('S_zero', 1)][0]) - math.pi / T_AUTH[0])) < 1e-9, f"{len(EVT[('S_zero', 1)][0])} zéros")
with open(HERE / 'collective_events.csv', 'w', newline='') as fh:
    w = csv.writer(fh)
    w.writerow(['canal', 'definition', 'N', 'k', 'u_logx', 'x', 'type', 'intervalle_suivant_logx', 'intervalle_suivant_x',
                'S_N_exact', 'S_N_sur_sqrtx', 'C_N_exact', 'part_Z1', 'part_Z2', 'part_Z3'])
    for (ch, N), (u, kinds) in EVT.items():
        if not len(u):
            continue
        Sv = S(T_AUTH, u, N); Cv = Cpair(T_AUTH, np.exp(u), N); parts = 2 * np.real(q_terms(T_AUTH, u, 3))
        for i in range(len(u)):
            nxt = (u[i + 1] - u[i], math.exp(u[i + 1]) - math.exp(u[i])) if i + 1 < len(u) else ('', '')
            w.writerow([ch, CH_FR[ch], N, i, f'{u[i]:.12f}', f'{math.exp(u[i]):.9f}', kinds[i], *nxt, f'{Sv[i]:.10e}',
                        f'{Sv[i] / math.exp(u[i] / 2):.10e}', f'{Cv[i]:.10e}',
                        *[f'{parts[i, j]:.6e}' if j < N else '' for j in range(3)]])

# ============================================================ 4. hiérarchie S1 → S2 → S3 =============================
hier_rows, hier_sum = [], []
for ch in CHANNELS:
    for N in (2, 3):
        ua, _ = EVT[(ch, N - 1)]; ub, _ = EVT[(ch, N)]
        if len(ub) == 0:
            continue
        if len(ua) == 0:
            hier_sum.append({'canal': ch, 'niveau': f'{N-1}->{N}', 'deplaces': 0, 'crees': len(ub), 'supprimes': 0,
                             'deplacement_median_logx': '', 'deplacement_median_relatif': ''})
            for v in ub:
                hier_rows.append({'canal': ch, 'niveau': f'{N-1}->{N}', 'statut': 'cree', 'u_avant': '', 'u_apres': v,
                                  'deplacement_logx': '', 'deplacement_x': '', 'deplacement_relatif': ''})
            continue
        nb = np.array([np.argmin(np.abs(ua - v)) for v in ub]); na = np.array([np.argmin(np.abs(ub - v)) for v in ua])
        sp = np.median(np.diff(ua)) if len(ua) > 1 else 1.0
        moved = []
        for i, v in enumerate(ub):
            aa_ = nb[i]
            if na[aa_] == i and abs(v - ua[aa_]) < 0.5 * sp:
                moved.append(i)
                hier_rows.append({'canal': ch, 'niveau': f'{N-1}->{N}', 'statut': 'deplace', 'u_avant': ua[aa_], 'u_apres': v,
                                  'deplacement_logx': v - ua[aa_], 'deplacement_x': math.exp(v) - math.exp(ua[aa_]),
                                  'deplacement_relatif': (v - ua[aa_]) / sp})
            else:
                hier_rows.append({'canal': ch, 'niveau': f'{N-1}->{N}', 'statut': 'cree', 'u_avant': '', 'u_apres': v,
                                  'deplacement_logx': '', 'deplacement_x': '', 'deplacement_relatif': ''})
        matched = {nb[i] for i in moved}
        for aa_ in range(len(ua)):
            if aa_ not in matched:
                hier_rows.append({'canal': ch, 'niveau': f'{N-1}->{N}', 'statut': 'supprime', 'u_avant': ua[aa_], 'u_apres': '',
                                  'deplacement_logx': '', 'deplacement_x': '', 'deplacement_relatif': ''})
        dm = [abs(ub[i] - ua[nb[i]]) for i in moved]
        hier_sum.append({'canal': ch, 'niveau': f'{N-1}->{N}', 'deplaces': len(moved), 'crees': len(ub) - len(moved),
                         'supprimes': len(ua) - len(matched), 'deplacement_median_logx': float(np.median(dm)) if dm else '',
                         'deplacement_median_relatif': float(np.median(dm) / sp) if dm else ''})
for fn, rows_ in (('hierarchy_events.csv', hier_rows), ('hierarchy_summary.csv', hier_sum)):
    with open(HERE / fn, 'w', newline='') as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows_[0].keys())); w.writeheader(); w.writerows(rows_)
for hs in hier_sum:
    log('hiérarchie', hs)

# ============================================================ 5. obstruction de comptage (démontrée, Jensen) ===========
# f(u) = Σ a_j cos(ω_j u − φ_j) (+ constante) se prolonge en fonction entière, |F(z)| ≤ Σ|a| e^{ω_max |Im z|}. Jensen sur le
# disque centré au point u₀ où |f| est maximal dans la moitié centrale d'une fenêtre de longueur L, rayon r = 3L/4, R = e·r :
#   nombre de zéros dans la fenêtre ≤ e·ω_max·r + log(Σ|a| / |f(u₀)|).
jens = []
for ch in ['S_zero', 'S_extrema', 'S_seuil', 'E_lent']:
    for N in (1, 2, 3):
        fs_ = channel_funcs(T_AUTH, N, ch)
        if not fs_:
            continue
        r = rhos(T_AUTH[:N]); aa = 1 / np.abs(r)
        if ch == 'S_zero':
            asum, wmax = 2 * aa.sum(), T_AUTH[N - 1]
        elif ch == 'S_extrema':
            asum, wmax = 2.0 * N, T_AUTH[N - 1]
        elif ch == 'S_seuil':
            asum, wmax = 3 * aa.sum(), T_AUTH[N - 1]
        else:
            asum, wmax = sum(4 * aa[j] * aa[k] * (T_AUTH[k] - T_AUTH[j]) for j in range(N) for k in range(j + 1, N)), T_AUTH[N - 1] - T_AUTH[0]
        bound, a0 = 0.0, ulo
        while a0 < uhi:
            LL = min(1.0, uhi - a0)
            ww = np.linspace(a0 + LL / 4, a0 + 3 * LL / 4, 4001)
            for f in fs_:
                bound += math.e * wmax * 0.75 * LL + math.log(asum / np.max(np.abs(f(ww))))
            a0 += 1.0
        jens.append({'canal': ch, 'N': N, 'evenements_2_1e4': len(EVT[(ch, N)][0]), 'borne_Jensen_2_1e4': bound,
                     'premiers_2_1e4': len(PRX), 'evenements_par_unite_logx': len(EVT[(ch, N)][0]) / (uhi - ulo),
                     'frequence_max_sur_pi': wmax / math.pi})
with open(HERE / 'counting_obstruction.csv', 'w', newline='') as fh:
    w = csv.DictWriter(fh, fieldnames=list(jens[0].keys())); w.writeheader(); w.writerows(jens)
check('E12 obstruction (Jensen) : sur [2, 10⁴] chaque canal du signal brut a ≤ c·log X événements, borne < π(10⁴) = 1229',
      all(j_['evenements_2_1e4'] <= j_['borne_Jensen_2_1e4'] < len(PRX) for j_ in jens),
      '; '.join(f"{j_['canal']}/N=3 : {j_['evenements_2_1e4']} ≤ {j_['borne_Jensen_2_1e4']:.0f}" for j_ in jens if j_['N'] == 3))
check('E13 canal de comptage (non trigonométrique) : nombre MESURÉ d\'annulations de C₃ ≪ π(10⁴) (mesure, aucune borne démontrée)',
      len(EVT[('C_zero', 3)][0]) < len(PRX) / 5, f"{len(EVT[('C_zero', 3)][0])} contre 1229")

# ============================================================ 6. fenêtres de la première Tour ==========================
wz = EVT[('S_zero', 1)][0]
wins = []
need = lambda x: J0(x) - li(x) - Cc(x)
for k in range(len(wz) - 1):
    ua_, ub_ = wz[k], wz[k + 1]; xa, xb = math.exp(ua_), math.exp(ub_)
    d = need(np.array([xb]))[0] - need(np.array([xa]))[0]
    dCj = [Cpair(T_AUTH[j:j + 1], np.array([xb]), 1)[0] - Cpair(T_AUTH[j:j + 1], np.array([xa]), 1)[0] for j in range(3)]
    tot = sum(dCj)
    pr_in = PR[(PR > xa) & (PR <= xb)]
    row = {'fenetre': k, 'x_debut': xa, 'x_fin': xb, 'longueur_logx': ub_ - ua_, 'premiers_dans_fenetre': len(pr_in),
           'premiers': ';'.join(map(str, pr_in[:40])) + (';…' if len(pr_in) > 40 else ''), 'demande_Delta(J0-li-C)': d,
           'Delta_C_Z1': dCj[0], 'Delta_C_Z2': dCj[1], 'Delta_C_Z3': dCj[2], 'superposition_3_paires': tot, 'residu': d - tot,
           'signe_suivi': bool(np.sign(tot) == np.sign(d))}
    for j in range(3):
        row[f'role_Z{j+1}'] = 'constructif' if dCj[j] * (tot - dCj[j]) > 0 else 'destructif'
    for ch in ('S_zero', 'S_extrema', 'E_lent', 'C_zero'):
        uu = EVT[(ch, 3)][0]; inside = uu[(uu > ua_) & (uu <= ub_)]
        row[f'nb_{ch}_N3'] = len(inside); row[f'pos_{ch}_N3'] = ';'.join(f'{math.exp(v):.3f}' for v in inside)
    wins.append(row)
with open(HERE / 'first_tower_windows.csv', 'w', newline='') as fh:
    w = csv.DictWriter(fh, fieldnames=list(wins[0].keys())); w.writeheader(); w.writerows(wins)
dem = np.array([w_['demande_Delta(J0-li-C)'] for w_ in wins]); tot3 = np.array([w_['superposition_3_paires'] for w_ in wins])
WIN_SIGN = float(np.mean(np.sign(dem) == np.sign(tot3))); WIN_CORR = float(np.corrcoef(dem, tot3)[0, 1])
WIN_CONSTR = {f'Z{j+1}': float(np.mean([w_[f'role_Z{j+1}'] == 'constructif' for w_ in wins])) for j in range(3)}
log('fenêtres de la première Tour :', len(wins), 'signe suivi', round(WIN_SIGN, 3), 'corrélation', round(WIN_CORR, 3), 'constructif', WIN_CONSTR)


def window_sync(T):
    """mêmes fenêtres (celles de la Tour authentique Z1) ; superposition de trois paires de hauteurs T."""
    xa = np.exp(wz[:-1]); xb = np.exp(wz[1:])
    tt = Cpair(T, xb, 3) - Cpair(T, xa, 3)
    return float(np.mean(np.sign(tt) == np.sign(dem))), float(np.corrcoef(dem, tt)[0, 1])


# ============================================================ 7. comparaison aux écarts premiers ======================
gaps = [(int(PR[n]), int(PR[n + 1])) for n in range(len(PRX))]
gp = np.array([g[0] for g in gaps], float); gq = np.array([g[1] for g in gaps], float); gg = gq - gp; gm = (gp + gq) / 2


def local_interval(u, xpt):
    if len(u) < 2:
        return np.full(len(xpt), np.nan), np.zeros(len(xpt), int)
    ex = np.exp(u); i = np.searchsorted(ex, xpt); ok = (i > 0) & (i < len(ex))
    iv = np.where(ok, ex[np.clip(i, 0, len(ex) - 1)] - ex[np.clip(i - 1, 0, len(ex) - 1)], np.nan)
    near = np.abs(ex[None, :] - xpt[:, None]).argmin(1)
    return iv, near


rows = []
for ch in CHANNELS:
    lev = {N: (EVT[(ch, N)][0], *local_interval(EVT[(ch, N)][0], gm)) for N in (1, 2, 3)}
    for n in range(len(gaps)):
        row = {'n': n + 1, 'p_n': int(gp[n]), 'p_n1': int(gq[n]), 'g_n': int(gg[n]), 'ecart_log': math.log(gq[n] / gp[n]),
               'canal': ch, 'definition': CH_FR[ch]}
        for j in range(3):
            row[f'avance_phase_T{j+1}_sur_pi'] = T_AUTH[j] * math.log(gq[n] / gp[n]) / math.pi
        e = {}
        for N in (1, 2, 3):
            u, iv, near = lev[N]
            inside = [math.exp(v) for v in u if gp[n] <= math.exp(v) < gq[n]]
            row[f'S{N}_nb_evenements_dans_ecart'] = len(inside)
            row[f'S{N}_positions'] = ';'.join(f'{v:.4f}' for v in inside)
            row[f'S{N}_intervalle_local_x'] = iv[n]
            e[N] = math.exp(u[near[n]]) if len(u) else float('nan')
        row['correction_S2_deplacement_signe_x'] = e[2] - e[1]
        row['correction_S3_deplacement_signe_x'] = e[3] - e[2]
        row['evenement_final_x'] = e[3]
        row['ecart_predit_S3_x'] = row['S3_intervalle_local_x']
        row['erreur_predit_moins_reel'] = row['S3_intervalle_local_x'] - gg[n]
        u3 = lev[3][0]; k = np.searchsorted(u3, math.log(gm[n])) if len(u3) else 0
        row['ecart_log_predit_S3'] = u3[k] - u3[k - 1] if len(u3) > 1 and 0 < k < len(u3) else float('nan')
        row['erreur_ecart_log'] = row['ecart_log_predit_S3'] - row['ecart_log']
        row['plage'] = 'calibration' if gq[n] <= X_CAL else 'validation'
        rows.append(row)
with open(HERE / 'prime_gaps_vs_events.csv', 'w', newline='') as fh:
    w = csv.DictWriter(fh, fieldnames=list(rows[0].keys())); w.writeheader(); w.writerows(rows)


def event_metrics(T):
    res = {}
    for ch in CHANNELS:
        u, _ = events(T, 3, ch, refine=False); ex = np.exp(u)
        iv, _ = local_interval(u, gm)
        for rg, lo, hi in (('calibration', 2, X_CAL), ('validation', X_CAL, X_MAX)):
            m = (ex >= lo) & (ex < hi); mg = (gp >= lo) & (gq <= hi)
            if m.sum() == 0:
                res[(ch, rg)] = (np.nan, np.nan, np.nan, 0); continue
            dd = np.abs(ex[m][:, None] - PR[None, :]).min(1) / np.log(ex[m])
            R = np.nanmedian(np.abs(iv[mg] - gg[mg]) / gg[mg])
            cnt = np.histogram(ex, bins=np.concatenate([gp[mg], [gq[mg][-1]]]))[0]
            res[(ch, rg)] = (float(dd.mean()), float(R), float(np.mean(cnt == 1)), int(m.sum()))
    return res


rng = np.random.default_rng(303)
WIT = []
while len(WIT) < NW:
    t = np.sort(rng.uniform(10, 30, 3))
    if np.min(np.abs(t[:, None] - ODL[None, :20])) > 0.5 and np.min(np.diff(t)) > 0.5:
        WIT.append(t)
WIT_DET = {'decale_+1.5': T_AUTH + 1.5, 'dilate_x1.1': T_AUTH * 1.1}

# ============================================================ 8. canal de comptage : contributions et prédiction =======
DEL = lambda p, q: 0.25 if q - p == 1 else 0.5
A_ = np.array([p + DEL(p, q) for p, q in gaps]); B_ = np.array([q - DEL(p, q) for p, q in gaps])
JL = np.array([p - (0.25 if p <= 3 else 0.5) for p in gp]); JR = np.array([p + (0.25 if p <= 3 else 0.5) for p in gp])
bj = {j: (Cpair(T_AUTH[j:j + 1], B_, 1) - Cpair(T_AUTH[j:j + 1], A_, 1), Cpair(T_AUTH[j:j + 1], JR, 1) - Cpair(T_AUTH[j:j + 1], JL, 1)) for j in range(3)}
demand_in = need(B_) - need(A_); demand_jp = need(JR) - need(JL)
crow = []
for n in range(len(gaps)):
    r_ = {'n': n + 1, 'p_n': int(gp[n]), 'p_n1': int(gq[n]), 'g_n': int(gg[n]), 'demande_interieure': demand_in[n], 'demande_saut_en_p_n': demand_jp[n]}
    tot = sum(bj[j][0][n] for j in range(3))
    for j in range(3):
        r_[f'Delta_C_Z{j+1}_interieur'] = bj[j][0][n]
    r_['superposition_interieur'] = tot; r_['residu_interieur'] = demand_in[n] - tot
    for j in range(3):
        v = bj[j][0][n]
        r_[f'role_Z{j+1}'] = ('meme_signe_que_demande' if v * demand_in[n] > 0 else 'signe_oppose') + \
            ('_constructif' if v * (tot - v) > 0 else '_destructif')
    for j in range(3):
        r_[f'Delta_C_Z{j+1}_saut'] = bj[j][1][n]
    r_['superposition_saut'] = sum(bj[j][1][n] for j in range(3))
    r_['plage'] = 'calibration' if gq[n] <= X_CAL else 'validation'
    crow.append(r_)
with open(HERE / 'counting_contributions.csv', 'w', newline='') as fh:
    w = csv.DictWriter(fh, fieldnames=list(crow[0].keys())); w.writeheader(); w.writerows(crow)
tot_in = np.array([c['superposition_interieur'] for c in crow])
GAP_SIGN = float(np.mean(np.sign(tot_in) == np.sign(demand_in)))
GAP_CONSTR = {f'Z{j+1}': float(np.mean([c[f'role_Z{j+1}'].endswith('constructif') for c in crow])) for j in range(3)}
check('E14 chaque paire conjuguée contribue (non nulle) sur chacun des 1229 écarts de [2, 10⁴] ; rôles constructif/destructif mesurés',
      all(abs(bj[j][0][n]) > 0 for j in range(3) for n in range(len(gaps))), f'part constructive {GAP_CONSTR}')
jr = np.array([c['superposition_saut'] for c in crow])
log('réponse lisse des trois paires au saut en p (±1/2) : médiane', round(float(np.median(np.abs(jr))), 4), 'max', round(float(np.max(np.abs(jr))), 3),
    '(demande ≈ 1) ; signe suivi à l\'intérieur des écarts', round(GAP_SIGN, 3))

XG = np.concatenate([np.arange(1.6, 1000, 0.02), np.arange(1000, X_MAX + 300, 0.1)])
PBASE = pi_base(XG)
INTS = np.arange(3, X_MAX + 1); ODD = INTS % 2 == 1
PRIME_ODD = sv[INTS[ODD]]


def counting_predictions(T, Nset=(0, 1, 2, 3)):
    out = {}
    nmax = len(PRX)
    prevg = np.concatenate([[1], np.diff(PRX)]); nextg = np.diff(PR)[:nmax]
    for N in Nset:
        P = PBASE + pi_zero_part(T, XG, N)
        runmax = np.maximum.accumulate(P)
        idx = np.searchsorted(runmax, np.arange(1, nmax + 1) - 0.5)
        ph = np.where(idx < len(XG), XG[np.clip(idx, 0, len(XG) - 1)], np.nan)
        ident = (ph > PRX - prevg / 2) & (ph < PRX + nextg / 2)
        Pi = np.interp(gp, XG, P); gh = np.full(len(gp), np.nan)
        for n in range(len(gp)):
            i0 = np.searchsorted(XG, gp[n]); rm = np.maximum.accumulate(P[i0:i0 + 20000])
            k = np.searchsorted(rm, Pi[n] + 1.0)
            if k < len(rm):
                gh[n] = XG[i0 + k] - gp[n]
        d = dpiN(T, INTS[ODD].astype(float), N)
        res = {}
        for rg, lo, hi in (('calibration', 2, X_CAL), ('validation', X_CAL, X_MAX)):
            mp_ = (PRX >= lo) & (PRX < hi); mg = (gq <= hi) & (gp >= lo); mi = (INTS[ODD] >= lo) & (INTS[ODD] < hi)
            dd, pp = d[mi], PRIME_ODD[mi]
            rk = np.argsort(np.argsort(dd)) + 1
            auc = (rk[pp].sum() - pp.sum() * (pp.sum() + 1) / 2) / (pp.sum() * (~pp).sum())
            res[rg] = {'identification_p_hat': float(np.mean(ident[mp_])), 'erreur_abs_moy_p_hat': float(np.nanmean(np.abs(ph[mp_] - PRX[mp_]))),
                       'erreur_abs_moy_g_hat': float(np.nanmean(np.abs(gh[mg] - gg[mg]))), 'AUC_densite_premiers_impairs': float(auc)}
        out[N] = (res, ph, gh)
    return out


def witness_job(t):
    t = np.asarray(t)
    return event_metrics(t), counting_predictions(t, Nset=(3,))[3][0], window_sync(t)


auth_m = event_metrics(T_AUTH)
CP = counting_predictions(T_AUTH)
for N in (0, 1, 2, 3):
    log(f'comptage N={N}', CP[N][0])
with Pool(8) as pool:
    WJ = pool.map(witness_job, WIT)
det = {k: witness_job(v) for k, v in WIT_DET.items()}
wit_m = [w_[0] for w_ in WJ]; wit_c = [w_[1] for w_ in WJ]; wit_s = [w_[2] for w_ in WJ]

wit_rows = []
for (ch, rg), (M, R, F, ne) in auth_m.items():
    Ms = np.array([wm[(ch, rg)][0] for wm in wit_m]); Rs = np.array([wm[(ch, rg)][1] for wm in wit_m]); Fs = np.array([wm[(ch, rg)][2] for wm in wit_m])
    row = {'canal': ch, 'plage': rg, 'nb_evenements': ne, 'M_distance_premier_sur_logx': M, 'M_temoins_moy': float(np.nanmean(Ms)),
           'M_rang': float(np.mean(Ms <= M)), 'R_mediane_erreur_relative_intervalle': R, 'R_temoins_moy': float(np.nanmean(Rs)),
           'R_rang': float(np.mean(Rs <= R)), 'F_ecarts_a_un_evenement': F, 'F_temoins_moy': float(np.nanmean(Fs)), 'F_rang': float(np.mean(Fs >= F))}
    for k, v in det.items():
        row[f'M_{k}'] = v[0][(ch, rg)][0]
    wit_rows.append(row)
with open(HERE / 'witness_events.csv', 'w', newline='') as fh:
    w = csv.DictWriter(fh, fieldnames=list(wit_rows[0].keys())); w.writeheader(); w.writerows(wit_rows)
for r_ in wit_rows:
    log('témoins événements', r_['canal'], r_['plage'], 'M', round(r_['M_distance_premier_sur_logx'], 4), 'rang', r_['M_rang'],
        'R', round(r_['R_mediane_erreur_relative_intervalle'], 3), 'rang', r_['R_rang'])
NTESTS = len(wit_rows)
sig_raw = [r_ for r_ in wit_rows if r_['M_rang'] < 0.05]
sig_bonf = [r_ for r_ in wit_rows if r_['M_rang'] < 0.05 / NTESTS]
ccrow = []
for rg in ('calibration', 'validation'):
    for met in ('identification_p_hat', 'erreur_abs_moy_p_hat', 'erreur_abs_moy_g_hat', 'AUC_densite_premiers_impairs'):
        ws = np.array([wc[rg][met] for wc in wit_c]); a3 = CP[3][0][rg][met]
        better = (ws <= a3) if met.startswith('erreur') else (ws >= a3)
        ccrow.append({'plage': rg, 'mesure': met, 'N0_R_de_Riemann': CP[0][0][rg][met], 'N1': CP[1][0][rg][met], 'N2': CP[2][0][rg][met],
                      'N3_authentique': a3, 'temoins_moy': float(ws.mean()), 'temoins_sd': float(ws.std()),
                      'fraction_temoins_aussi_bons': float(np.mean(better)), **{f'temoin_{k}': v[1][rg][met] for k, v in det.items()}})
with open(HERE / 'counting_predictions.csv', 'w', newline='') as fh:
    w = csv.DictWriter(fh, fieldnames=list(ccrow[0].keys())); w.writeheader(); w.writerows(ccrow)
for c in ccrow:
    log('comptage contre témoins', {k: (round(v, 4) if isinstance(v, float) else v) for k, v in c.items()})
with open(HERE / 'counting_predictions_per_prime.csv', 'w', newline='') as fh:
    w = csv.writer(fh)
    w.writerow(['n', 'p_n', 'p_hat_N0', 'p_hat_N1', 'p_hat_N2', 'p_hat_N3', 'g_n', 'g_hat_N0', 'g_hat_N3', 'plage'])
    for n in range(len(PRX)):
        w.writerow([n + 1, int(PRX[n])] + [CP[N][1][n] for N in (0, 1, 2, 3)] + [int(gg[n]), CP[0][2][n], CP[3][2][n]] +
                   ['calibration' if PRX[n] <= X_CAL else 'validation'])
ws_sign = np.array([s_[0] for s_ in wit_s]); ws_corr = np.array([s_[1] for s_ in wit_s])
WIN_RANK_SIGN = float(np.mean(ws_sign >= WIN_SIGN)); WIN_RANK_CORR = float(np.mean(ws_corr >= WIN_CORR))
log('fenêtres Z1 : signe suivi', WIN_SIGN, 'rang', WIN_RANK_SIGN, '; corrélation', WIN_CORR, 'rang', WIN_RANK_CORR,
    '; témoins moyens', float(ws_sign.mean()), float(ws_corr.mean()))
cal_c = next(c for c in ccrow if c['plage'] == 'calibration' and c['mesure'] == 'erreur_abs_moy_p_hat')
val_c = next(c for c in ccrow if c['plage'] == 'validation' and c['mesure'] == 'erreur_abs_moy_p_hat')
check('E15 canal de comptage (D) : avec les trois paires authentiques, erreur moyenne |p̂_n − p_n| inférieure à celle de R seul (N = 0) '
      'et à au moins 95 % des témoins, en calibration ET en validation (mesure)',
      cal_c['N3_authentique'] < cal_c['N0_R_de_Riemann'] and val_c['N3_authentique'] < val_c['N0_R_de_Riemann']
      and cal_c['fraction_temoins_aussi_bons'] < 0.05 and val_c['fraction_temoins_aussi_bons'] < 0.05,
      f"cal {cal_c['N0_R_de_Riemann']:.3f} → {cal_c['N3_authentique']:.3f} (témoins {cal_c['temoins_moy']:.3f}) ; "
      f"val {val_c['N0_R_de_Riemann']:.2f} → {val_c['N3_authentique']:.2f} (témoins {val_c['temoins_moy']:.2f})")

# ============================================================ 9. audit de β (dérivées, aucune simulation OFF) ===========
audit = []
for j in range(3):
    T = T_AUTH[j]; r2 = 0.25 + T ** 2
    audit += [
        {'paire': f'Z{j+1}', 'operation': 'amplitude de 2 Re q : 2x^β/|ρ|', 'derivee_en_beta_a_1/2': 'log x − β/|ρ|²', 'valeur_x=100': math.log(100) - 0.5 / r2, 'beta': 'conservé (amplitude)'},
        {'paire': f'Z{j+1}', 'operation': 'phase de 2 Re q : Tu − arctan(T/β)', 'derivee_en_beta_a_1/2': 'T/|ρ|²', 'valeur_x=100': T / r2, 'beta': 'conservé (déphasage)'},
        {'paire': f'Z{j+1}', 'operation': 'zéros et seuils de S_N (abscisses)', 'derivee_en_beta_a_1/2': 'via arctan(T/β) et x^β', 'valeur_x=100': 1 / r2, 'beta': 'conservé'},
        {'paire': f'Z{j+1}', 'operation': 'extrema de S_N et de C_N', 'derivee_en_beta_a_1/2': '0 pour N = 1 ; via les poids x^{β_j} pour N ≥ 2', 'valeur_x=100': 0.0, 'beta': 'EFFACÉ pour N = 1 ; poids relatifs seulement pour N ≥ 2'},
        {'paire': f'Z{j+1}', 'operation': 'normalisation S_N/√x (visualisation)', 'derivee_en_beta_a_1/2': 'facteur x^{β−1/2}', 'valeur_x=100': math.log(100), 'beta': 'conservé ; effacé seulement par une division par x^β'},
        {'paire': f'Z{j+1}', 'operation': 'énergie lente 4x^{β_j+β_k}cos(différence)/(|ρ_j||ρ_k|)', 'derivee_en_beta_a_1/2': 'log x par membre', 'valeur_x=100': math.log(100), 'beta': 'conservé (facteur e^{(β_j+β_k)P} par période, Lean)'},
        {'paire': f'Z{j+1}', 'operation': 'comptage −2 Re Ei(ρ log x)', 'derivee_en_beta_a_1/2': 'non nulle (dérivée en x : facteur x^{β−1})', 'valeur_x=100': float(mp.diff(lambda bb: -2 * mp.re(mp.ei(mp.mpc(bb, T) * mp.log(100))), 0.5)), 'beta': 'conservé'},
    ]
with open(HERE / 'normalization_audit.csv', 'w', newline='') as fh:
    w = csv.DictWriter(fh, fieldnames=list(audit[0].keys())); w.writeheader(); w.writerows(audit)
dbeta = mp.diff(lambda bb: 2 * mp.re(mp.mpf(100) ** mp.mpc(bb, T_AUTH[0]) / mp.mpc(bb, T_AUTH[0])), 0.5)
check('E16 audit β : ∂_β [2 Re q₁(100)] (mpmath) non nulle ; abscisses d\'extrema de S₁ indépendantes de β (E11) ; aucune configuration hors ligne',
      abs(float(dbeta)) > 1e-6, f'∂_β 2Re q₁(100) = {float(dbeta):.6f}')

# ============================================================ 10. figures =============================================
uf = np.linspace(0, math.log(200), 6000); xf = np.exp(uf)
qf = q_terms(T_AUTH, uf, 3); qfc = q_terms(T_AUTH, uf, 3, conj=True)
fig = go.Figure()
for j in range(3):
    fig.add_trace(go.Scatter3d(x=uf, y=qf[:, j].real, z=qf[:, j].imag, mode='lines', line=dict(color=COL[j], width=3), name=f'q(ρ{j+1})'))
    fig.add_trace(go.Scatter3d(x=uf, y=qfc[:, j].real, z=qfc[:, j].imag, mode='lines', line=dict(color=COL[j], width=2, dash='dash'), name=f'q(ρ̄{j+1}) conjugué'))
    fig.add_trace(go.Scatter3d(x=uf, y=2 * qf[:, j].real, z=0 * uf, mode='lines', line=dict(color=COL[j], width=5), name=f'q(ρ{j+1}) + q(ρ̄{j+1}) = 2 Re q'))
fig.add_trace(go.Scatter3d(x=uf, y=S(T_AUTH, uf, 3), z=0 * uf, mode='lines', line=dict(color=INK, width=6), name='S₃ = superposition des trois paires'))
fig.update_layout(title='E303 — trois paires conjuguées ON : rotations opposées, somme réelle, superposition S₃ (x ≤ 200)',
                  scene=dict(xaxis_title='log x', yaxis_title='Re', zaxis_title='Im'), template='simple_white')
fig.write_html(FIG / 'fig1_paires_conjuguees_et_superposition.html', include_plotlyjs='directory')
f_, ax = plt.subplots(1, 2, figsize=(14, 5))
for j in range(3):
    ax[0].plot(uf, 2 * qf[:, j].real, color=COL[j], lw=1, label=f'2 Re q(ρ{j+1}) (paire ρ{j+1}, ρ̄{j+1})')
    ax[1].plot(uf, 2 * qf[:, j].real / np.sqrt(xf), color=COL[j], lw=1, label=f'2 Re q(ρ{j+1})/√x')
ax[0].plot(uf, S(T_AUTH, uf, 3), color=INK, lw=1.5, label='S₃ (superposition)'); ax[1].plot(uf, S(T_AUTH, uf, 3) / np.sqrt(xf), color=INK, lw=1.5, label='S₃/√x')
ax[0].set_title('signal exact : trois contributions réelles et leur superposition'); ax[1].set_title('même signal ramené à √x (visualisation)')
for a_ in ax:
    a_.set_xlabel('log x'); a_.legend(fontsize=7, frameon=False); a_.grid(alpha=0.2)
f_.tight_layout(); f_.savefig(FIG / 'fig1_paires_conjuguees_et_superposition.png', dpi=130); f_.savefig(FIG / 'fig1_paires_conjuguees_et_superposition.svg'); plt.close(f_)

ub = np.linspace(ulo, math.log(300), 30000)
f_, ax = plt.subplots(2, 1, figsize=(14, 7), sharex=True)
ax[0].plot(ub, S(T_AUTH, ub, 3) ** 2 / np.exp(ub), color=INK, lw=0.6, label='S₃²/x (énergie)')
ax[0].plot(ub, slow_part(ub, 3), color=COL[0], lw=1.6, label='partie lente (différences T_k − T_j : battements)')
ax[0].axhline(2 * (a ** 2).sum(), color=MUTED, ls='--', lw=0.8, label='moyenne 2Σ1/|ρ|²')
ax[1].plot(ub, fast_part(ub, 3), color=COL[1], lw=0.6, label='partie rapide (sommes T_j + T_k, 2T_j)')
for c_ in cons:
    if c_['paire'] == 'Z1-Z2' and c_['echelle'] == 'difference' and c_['u_logx'] <= math.log(300):
        ax[0].axvline(c_['u_logx'], color=PRIMEC if c_['type'] == 'constructif' else '#b03030', lw=0.6, alpha=0.6)
ax[0].set_title('deux échelles d\'interférence (verticales : Z1–Z2 constructif vert, destructif rouge)'); ax[1].set_xlabel('log x')
for a_ in ax:
    a_.legend(fontsize=7, frameon=False); a_.grid(alpha=0.2)
f_.tight_layout(); f_.savefig(FIG / 'fig2_interferences_deux_echelles.png', dpi=130); f_.savefig(FIG / 'fig2_interferences_deux_echelles.svg'); plt.close(f_)
fig = make_subplots(rows=2, cols=1, shared_xaxes=True)
fig.add_trace(go.Scatter(x=ub, y=S(T_AUTH, ub, 3) ** 2 / np.exp(ub), name='S₃²/x', line=dict(color=INK, width=0.8)), 1, 1)
fig.add_trace(go.Scatter(x=ub, y=slow_part(ub, 3), name='lente (différences)', line=dict(color=COL[0])), 1, 1)
fig.add_trace(go.Scatter(x=ub, y=fast_part(ub, 3), name='rapide (sommes)', line=dict(color=COL[1], width=0.8)), 2, 1)
fig.update_layout(title='E303 — énergie du signal réel : battements lents et oscillations rapides', template='simple_white', hovermode='x unified')
fig.write_html(FIG / 'fig2_interferences_deux_echelles.html', include_plotlyjs='directory')

u3 = np.linspace(math.log(2), math.log(200), 8000)
f_, ax = plt.subplots(3, 1, figsize=(14, 9), sharex=True)
for i, N in enumerate((1, 2, 3)):
    ax[i].plot(u3, S(T_AUTH, u3, N) / np.exp(u3 / 2), color=INK, lw=1, label=f'S{N}/√x')
    for j in range(N):
        ax[i].plot(u3, 2 * q_terms(T_AUTH, u3, 3)[:, j].real / np.exp(u3 / 2), color=COL[j], lw=0.6, alpha=0.6)
    for w0 in wz[wz <= math.log(200)]:
        ax[i].axvline(w0, color=COL[0], lw=0.4, ls=':')
    for ch, mk, c in (('S_zero', 'x', COL[1]), ('S_extrema', 'o', COL[2]), ('E_lent', 'D', '#b03030'), ('C_zero', 's', INK)):
        uu = EVT[(ch, N)][0]; uu = uu[uu <= math.log(200)]
        ax[i].scatter(uu, 0 * uu - 0.36 - 0.04 * ['S_zero', 'S_extrema', 'E_lent', 'C_zero'].index(ch), marker=mk, color=c, s=16, label=CH_FR[ch])
    ax[i].vlines(np.log(PR[PR <= 200]), -0.3, 0.3, color=PRIMEC, lw=0.5, alpha=0.6)
    ax[i].set_title(f'niveau {N} : superposition de {N} paire(s) ; pointillés : fenêtres de Z1 ; traits verts : premiers (comparaison)', fontsize=9); ax[i].grid(alpha=0.2)
ax[0].legend(fontsize=7, frameon=False, ncol=6); ax[-1].set_xlabel('log x')
f_.tight_layout(); f_.savefig(FIG / 'fig3_evenements_signal_collectif.png', dpi=130); f_.savefig(FIG / 'fig3_evenements_signal_collectif.svg'); plt.close(f_)
fig = go.Figure()
for N in (1, 2, 3):
    for ch in CHANNELS:
        uu = EVT[(ch, N)][0]
        fig.add_trace(go.Scatter3d(x=uu, y=[CHANNELS.index(ch)] * len(uu), z=[N] * len(uu), mode='markers', marker=dict(size=2.5), name=f'N={N} {CH_FR[ch]}'))
fig.add_trace(go.Scatter3d(x=np.log(PRX), y=[-1] * len(PRX), z=[0] * len(PRX), mode='markers', marker=dict(size=2, color=PRIMEC), name='premiers'))
fig.update_layout(title='E303 — événements du signal collectif : log x × canal × niveau', template='simple_white',
                  scene=dict(xaxis_title='log x', yaxis_title='canal', zaxis_title='N'))
fig.write_html(FIG / 'fig3_evenements_signal_collectif.html', include_plotlyjs='directory')

f_, ax = plt.subplots(len(CHANNELS), 1, figsize=(14, 12), sharex=True)
for i, ch in enumerate(CHANNELS):
    for N in (1, 2, 3):
        uu = EVT[(ch, N)][0]; uu = uu[uu <= math.log(300)]
        ax[i].scatter(uu, [N] * len(uu), s=10, color=[COL[0], COL[1], INK][N - 1])
    for hr in hier_rows:
        if hr['canal'] == ch and hr['statut'] == 'deplace' and hr['u_apres'] <= math.log(300):
            n2 = int(hr['niveau'][-1]); ax[i].plot([hr['u_avant'], hr['u_apres']], [n2 - 1, n2], color=MUTED, lw=0.6)
    ax[i].vlines(np.log(PR[PR <= 300]), 0.5, 3.5, color=PRIMEC, lw=0.4, alpha=0.4)
    ax[i].set_ylabel(CH_FR[ch], fontsize=7); ax[i].set_yticks([1, 2, 3]); ax[i].set_ylim(0.5, 3.5)
ax[-1].set_xlabel('log x (gris : déplacement S_{N−1} → S_N ; vert : premiers ≤ 300)')
f_.suptitle('construction hiérarchique : une paire (S1), deux (S2), trois (S3)'); f_.tight_layout()
f_.savefig(FIG / 'fig4_hierarchie.png', dpi=130); f_.savefig(FIG / 'fig4_hierarchie.svg'); plt.close(f_)
fig = go.Figure()
for ch in CHANNELS:
    for N in (1, 2, 3):
        uu = EVT[(ch, N)][0]
        fig.add_trace(go.Scatter(x=np.exp(uu), y=[f'{ch} N={N}'] * len(uu), mode='markers', marker=dict(size=5), name=f'{ch} N={N}'))
fig.add_trace(go.Scatter(x=PRX, y=['premiers'] * len(PRX), mode='markers', marker=dict(size=3, color=PRIMEC), name='premiers'))
fig.update_layout(title='E303 — hiérarchie des événements (axe x, échelle log)', template='simple_white', xaxis_type='log')
fig.write_html(FIG / 'fig4_hierarchie.html', include_plotlyjs='directory')

f_, ax = plt.subplots(1, 2, figsize=(14, 5.5))
ax[0].scatter(gp, gg, s=3, color=PRIMEC, label='écart premier g_n')
ax[1].scatter(gp, np.log(gq / gp), s=3, color=PRIMEC, label='écart logarithmique')
for ch, c in (('S_zero', COL[0]), ('S_extrema', COL[1]), ('E_lent', COL[2]), ('C_zero', INK)):
    ax[0].plot(gp, [r_['S3_intervalle_local_x'] for r_ in rows if r_['canal'] == ch], color=c, lw=0.9, label=CH_FR[ch])
    ax[1].plot(gp, [r_['ecart_log_predit_S3'] for r_ in rows if r_['canal'] == ch], color=c, lw=0.9, label=CH_FR[ch])
ax[0].plot(gp, np.log(gp), color=MUTED, ls='--', lw=0.8, label='log p')
for a_, t_ in zip(ax, ('écarts ordinaires', 'écarts logarithmiques')):
    a_.set_xscale('log'); a_.set_yscale('log'); a_.set_xlabel('p_n'); a_.set_title(t_ + ' contre intervalles de S₃'); a_.legend(fontsize=7, frameon=False); a_.grid(alpha=0.2)
f_.tight_layout(); f_.savefig(FIG / 'fig5_ecarts_vs_intervalles.png', dpi=130); f_.savefig(FIG / 'fig5_ecarts_vs_intervalles.svg'); plt.close(f_)
fig = go.Figure()
fig.add_trace(go.Scatter(x=gp, y=gg, mode='markers', marker=dict(size=3, color=PRIMEC), name='g_n'))
for ch in CHANNELS:
    fig.add_trace(go.Scatter(x=gp, y=[r_['S3_intervalle_local_x'] for r_ in rows if r_['canal'] == ch], name=CH_FR[ch]))
fig.update_layout(title='E303 — écarts premiers et intervalles du signal collectif', xaxis_type='log', yaxis_type='log', template='simple_white')
fig.write_html(FIG / 'fig5_ecarts_vs_intervalles.html', include_plotlyjs='directory')

m200 = gq <= 200; xs6 = np.arange(m200.sum()); wdt = 0.25
f_, ax = plt.subplots(figsize=(14, 5))
for j in range(3):
    ax.bar(xs6 + (j - 1) * wdt, bj[j][0][m200], width=wdt, color=COL[j], label=f'ΔC paire Z{j+1} (ρ, ρ̄)')
ax.plot(xs6, demand_in[m200], 'k_', ms=10, label='demande Δ(J₀ − li − C)')
ax.plot(xs6, tot_in[m200], 'o', color=INK, ms=3, label='superposition des 3 paires')
ax.set_xticks(xs6); ax.set_xticklabels([f'{int(p)}–{int(q)}' for p, q in zip(gp[m200], gq[m200])], rotation=90, fontsize=6)
ax.axhline(0, color=MUTED, lw=0.6); ax.legend(fontsize=7, frameon=False); ax.set_title('canal de comptage : contributions signées des paires par écart premier, x ≤ 200')
f_.tight_layout(); f_.savefig(FIG / 'fig6_contributions_par_ecart.png', dpi=130); f_.savefig(FIG / 'fig6_contributions_par_ecart.svg'); plt.close(f_)
fig = go.Figure()
for j in range(3):
    fig.add_trace(go.Scatter3d(x=np.log(gp), y=[j + 1] * len(gp), z=bj[j][0], mode='markers', marker=dict(size=2, color=COL[j]), name=f'paire Z{j+1}'))
fig.add_trace(go.Scatter3d(x=np.log(gp), y=[0] * len(gp), z=demand_in, mode='markers', marker=dict(size=2, color=INK), name='demande'))
fig.update_layout(title='E303 — contributions signées des paires par écart', template='simple_white',
                  scene=dict(xaxis_title='log p_n', yaxis_title='paire', zaxis_title='Δ intérieur'))
fig.write_html(FIG / 'fig6_contributions_par_ecart.html', include_plotlyjs='directory')

x7 = np.linspace(2, 120, 6000)
f_, ax = plt.subplots(1, 2, figsize=(14, 5.5))
ax[0].plot(x7, li(x7), color=MUTED, ls='--', lw=1, label='li(x)')
ax[1].plot(x7, pi_base(x7), color=MUTED, ls='--', lw=1, label='π₀ (R de Riemann)')
for N, c in zip((1, 2, 3), COL):
    ax[0].plot(x7, JN(T_AUTH, x7, N), color=c, lw=1, label=f'J_{N} = li + C + {N} paire(s)')
    ax[1].plot(x7, pi_base(x7) + pi_zero_part(T_AUTH, x7, N), color=c, lw=1, label=f'π_{N}')
ax[0].step(x7, J0(x7), color=INK, lw=1, where='post', label='J₀ exact'); ax[1].step(x7, pi_exact(x7), color=INK, lw=1, where='post', label='π exact')
ax[1].vlines(PR[PR <= 120], 0, 31, color=PRIMEC, lw=0.4, alpha=0.4)
for a_ in ax:
    a_.set_xlabel('x'); a_.legend(fontsize=7, frameon=False); a_.grid(alpha=0.2)
ax[0].set_title('canal J : li et ajouts successifs des paires conjuguées'); ax[1].set_title('canal π (Möbius) ; verticales : premiers')
f_.tight_layout(); f_.savefig(FIG / 'fig7_comptage.png', dpi=130); f_.savefig(FIG / 'fig7_comptage.svg'); plt.close(f_)
fig = go.Figure()
fig.add_trace(go.Scatter(x=x7, y=li(x7), name='li'))
for N in (0, 1, 2, 3):
    fig.add_trace(go.Scatter(x=x7, y=pi_base(x7) + pi_zero_part(T_AUTH, x7, N), name=f'π_{N}'))
fig.add_trace(go.Scatter(x=x7, y=pi_exact(x7), line_shape='hv', name='π exact'))
fig.update_layout(title='E303 — reconstructions successives du comptage', template='simple_white', hovermode='x unified')
fig.write_html(FIG / 'fig7_comptage.html', include_plotlyjs='directory')

f_, ax = plt.subplots(1, 3, figsize=(15, 4.5))
for a_, rg, ttl in ((ax[0], 'calibration', '|p̂_n − p_n| moyen, calibration'), (ax[1], 'validation', '|p̂_n − p_n| moyen, validation')):
    a_.hist([wc[rg]['erreur_abs_moy_p_hat'] for wc in wit_c], bins=30, color=MUTED, label='200 témoins')
    a_.axvline(CP[3][0][rg]['erreur_abs_moy_p_hat'], color=INK, lw=2, label='3 paires authentiques')
    a_.axvline(CP[0][0][rg]['erreur_abs_moy_p_hat'], color=COL[1], lw=1.5, ls='--', label='R seul (N = 0)')
    a_.set_title(ttl); a_.legend(fontsize=7, frameon=False)
ax[2].hist(ws_corr, bins=30, color=MUTED, label='témoins'); ax[2].axvline(WIN_CORR, color=INK, lw=2, label='authentiques')
ax[2].set_title('fenêtres de Z1 : corrélation demande / superposition'); ax[2].legend(fontsize=7, frameon=False)
f_.tight_layout(); f_.savefig(FIG / 'fig8_erreurs_temoins.png', dpi=130); f_.savefig(FIG / 'fig8_erreurs_temoins.svg'); plt.close(f_)
fig = make_subplots(rows=1, cols=3, subplot_titles=('|p̂ − p| calibration', '|p̂ − p| validation', 'corrélation fenêtres Z1'))
fig.add_trace(go.Histogram(x=[wc['calibration']['erreur_abs_moy_p_hat'] for wc in wit_c], name='témoins'), 1, 1)
fig.add_trace(go.Histogram(x=[wc['validation']['erreur_abs_moy_p_hat'] for wc in wit_c], name='témoins'), 1, 2)
fig.add_trace(go.Histogram(x=ws_corr, name='témoins'), 1, 3)
fig.add_vline(x=CP[3][0]['calibration']['erreur_abs_moy_p_hat'], row=1, col=1); fig.add_vline(x=CP[3][0]['validation']['erreur_abs_moy_p_hat'], row=1, col=2)
fig.add_vline(x=WIN_CORR, row=1, col=3)
fig.update_layout(title='E303 — erreurs et témoins (trait : hauteurs authentiques)', template='simple_white')
fig.write_html(FIG / 'fig8_erreurs_temoins.html', include_plotlyjs='directory')

f_, ax = plt.subplots(figsize=(14, 5))
xw = np.arange(len(wins))
for j in range(3):
    ax.bar(xw + (j - 1) * wdt, [w_[f'Delta_C_Z{j+1}'] for w_ in wins], width=wdt, color=COL[j], label=f'ΔC paire Z{j+1}')
ax.plot(xw, dem, 'k_', ms=12, label='demande Δ(J₀ − li − C)'); ax.plot(xw, tot3, 'o', color=INK, ms=3, label='superposition')
ax2 = ax.twinx(); ax2.plot(xw, [w_['premiers_dans_fenetre'] for w_ in wins], color=PRIMEC, lw=1)
ax2.set_ylabel('premiers dans la fenêtre', color=PRIMEC)
ax.set_xticks(xw[::2]); ax.set_xticklabels([f"{w_['x_debut']:.0f}" for w_ in wins][::2], rotation=90, fontsize=6)
ax.set_title(f'fenêtres de la première Tour (demi-périodes π/T₁) : signe suivi {WIN_SIGN:.2f}, corrélation {WIN_CORR:.2f}')
ax.legend(fontsize=7, frameon=False, loc='upper left'); ax.axhline(0, color=MUTED, lw=0.6)
f_.tight_layout(); f_.savefig(FIG / 'fig9_fenetres_premiere_tour.png', dpi=130); f_.savefig(FIG / 'fig9_fenetres_premiere_tour.svg'); plt.close(f_)
fig = go.Figure()
for j in range(3):
    fig.add_trace(go.Bar(x=xw, y=[w_[f'Delta_C_Z{j+1}'] for w_ in wins], name=f'paire Z{j+1}', marker_color=COL[j]))
fig.add_trace(go.Scatter(x=xw, y=dem, mode='markers', name='demande', marker=dict(color=INK, symbol='line-ew-open', size=14)))
fig.update_layout(title='E303 — fenêtres de la première Tour', barmode='group', template='simple_white')
fig.write_html(FIG / 'fig9_fenetres_premiere_tour.html', include_plotlyjs='directory')

# ============================================================ 11. sorties ==============================================
res = {'checks': checks, 'hierarchy': hier_sum, 'jensen': jens, 'events_vs_witness': wit_rows, 'counting_vs_witness': ccrow,
       'first_tower_windows': {'n': len(wins), 'sign_follow': WIN_SIGN, 'corr': WIN_CORR, 'rank_sign': WIN_RANK_SIGN, 'rank_corr': WIN_RANK_CORR,
                               'witness_mean_sign': float(ws_sign.mean()), 'witness_mean_corr': float(ws_corr.mean()), 'constructive_share': WIN_CONSTR},
       'gaps': {'sign_follow_3_pairs': GAP_SIGN, 'constructive_share': GAP_CONSTR,
                'jump_response_median': float(np.median(np.abs(jr))), 'jump_response_max': float(np.max(np.abs(jr)))},
       'energy': {'mean': float(2 * (a ** 2).sum()), 'var_slow': VAR_SLOW, 'var_fast': VAR_FAST},
       'event_tests': {'n_tests': NTESTS, 'raw_rank_lt_0.05': [(r_['canal'], r_['plage'], r_['M_rang']) for r_ in sig_raw],
                       'bonferroni': [(r_['canal'], r_['plage']) for r_ in sig_bonf]},
       'counting_N': {N: CP[N][0] for N in (0, 1, 2, 3)}, 'runtime_s': time.time() - T0}
json.dump(res, open(HERE / 'e303_results.json', 'w'), indent=1, ensure_ascii=False, default=float)
npass = sum(c['result'] == 'PASS' for c in checks)
log(f'== {npass} PASS / {len(checks)} contrôles ; {time.time() - T0:.0f} s')
(HERE / 'run.log').write_text('\n'.join(LOG) + '\n')
sys.exit(0 if npass == len(checks) else 1)
