#!/usr/bin/env python3
"""E174 -- comptage certifie des zeros, marge d'insertion, marge de detection par le reste exact (2026-10-05).

Suite de E173 (AUDIT_SOLUTION_20261005.md S11). Numerique, hors Lean. Trois lectures croisees :
  (1) comptage certifie : Arb (FLINT 3, via python-flint), arithmetique d'intervalles, independant de RH :
      - arb.zeta_nzeros(T) = nombre de zeros avec multiplicite dans 0 < Re s < 1, 0 < Im s <= T
        (methode de Turing, acb_dirichlet_zeta_nzeros) ;
      - signe certifie de la fonction Z de Hardy, Z(t) = exp(i theta(t)) zeta(1/2 + i t), aux points separateurs
        (milieux des hauteurs publiees d'Odlyzko) : chaque changement de signe certifie donne un zero d'ordre impair SUR la ligne.
      Si (changements de signe certifies sur ]0, T]) = (comptage total certifie), aucun zero hors ligne, aucun zero
      multiple et aucun zero supplementaire n'existe sous T.
  (2) contacts et derives des Tours : non recalcules ici (E173 S1-S4).
  (3) reste exact des premiers : objet LISSE A(x) = sum_{n<x} Lambda(n)(1 - n/x) - fond (smoothedRemainder),
      formule explicite A(x) = -sum_rho m x^rho/(rho(rho+1)) (somme absolument convergente, continue en x),
      fond = x/2 - log 2pi + (zeta'/zeta)(-1)/x - sum_k x^{-2k}/(2k(2k-1)) (termes triviaux inclus).

Lancer : python e174_certified_count_and_detection.py  (python-flint >= 0.7, mpmath, numpy). Sortie : *_output.md.
"""
import math, os, sys, time, hashlib
import numpy as np
import mpmath as mp
import flint
from flint import arb, acb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = []
CHK = []
t_start = time.time()


def P(s=""): OUT.append(s)


def check(label, cond, detail=""):
    CHK.append((label, bool(cond)))
    P(f"- [{'PASS' if cond else 'FAIL'}] {label}" + (f" -- {detail}" if detail else ""))


def sha(f): return hashlib.sha256(open(f, "rb").read()).hexdigest()


F300 = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
F5000 = os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")
T300 = [l.strip() for l in open(F300) if l.strip()]
T5000 = [l.strip() for l in open(F5000) if l.strip()]
G = np.array([float(s) for s in T5000])

P("# E174 -- comptage certifie, marge d'insertion, marge de detection")
P("")
P("## 0. Sources et versions")
P("")
P(f"- python {sys.version.split()[0]} ; python-flint {flint.__version__} (FLINT/Arb) ; mpmath {mp.__version__} ; numpy {np.__version__}")
P(f"- hauteurs : `data/odlyzko_zeros1_first300.txt` sha256 {sha(F300)[:16]}... ; `data/odlyzko_zeros1_first5000.txt` sha256 {sha(F5000)[:16]}...")
P("  (table zeros1 d'A. Odlyzko, 9 decimales ; elles ne servent ici QUE de points d'echantillonnage : la certification ne depend pas de leur exactitude)")
check("les 300 premieres lignes des deux fichiers coincident", T300 == T5000[:300])
P("")

# =====================================================================================  1. comptage certifie
P("## 1. Comptage certifie (Arb, intervalles, methode de Turing ; independant de RH)")
P("")
ctx.prec = 128


def Z_ball(t):
    """Z(t) = exp(i theta) zeta(1/2+it), theta = Im loggamma(1/4 + i t/2) - (t/2) log pi ; boule certifiee."""
    tt = arb(float(t))
    s = acb(0.5, tt)
    th = (acb(0.25, tt / 2).lgamma()).imag - tt / 2 * arb.pi().log()
    z = (acb(0, th).exp() * s.zeta())
    return z.real, z.imag


def sign_cert(t):
    re, im = Z_ball(t)
    if re > 0: return 1, re, im
    if re < 0: return -1, re, im
    return 0, re, im


def certify(N, g_next):
    """points t_0 = 10, t_i = milieu(g_i, g_{i+1}) ; T_cut = t_N."""
    pts = [10.0] + [(G[i] + (G[i + 1] if i + 1 < N else g_next)) / 2 for i in range(N)]
    signs, worst = [], 0.0
    for t in pts:
        sg, re, im = sign_cert(t)
        signs.append(sg)
        assert im.contains(0), "Z non reel ?"
        worst = max(worst, float(re.rad()))
    cert_signs = all(s != 0 for s in signs)
    changes = sum(1 for a, b in zip(signs, signs[1:]) if a * b < 0)
    alternate = all(a * b < 0 for a, b in zip(signs, signs[1:]))
    Tcut = pts[-1]
    ntot = arb(float(Tcut)).zeta_nzeros()
    return pts, cert_signs, changes, alternate, Tcut, ntot, worst


t0 = time.time()
g301 = float(acb.zeta_zero(301).imag.mid())
g5001 = float(acb.zeta_zero(5001).imag.mid())
RES = {}
for N, gn in ((300, g301), (5000, g5001)):
    pts, cs, ch, alt, Tc, nt, wr = certify(N, gn)
    RES[N] = (Tc, nt)
    _u = nt.unique_fmpz(); ntot_int = int(_u) if _u is not None else None
    P(f"### N = {N} : coupure T_cut = (gamma_{N} + gamma_{N+1})/2 = {Tc:.9f}")
    P("")
    check(f"N={N} : signe de Z certifie (boule excluant 0) aux {len(pts)} points separateurs", cs, f"rayon max des boules {wr:.1e}")
    check(f"N={N} : signes strictement alternes entre points consecutifs", alt, f"{ch} changements de signe certifies sur ]10, T_cut[ => au moins {ch} zeros DISTINCTS d'ordre impair sur la ligne")
    check(f"N={N} : comptage total certifie N(T_cut) (multiplicite, bande 0<Re<1) exact", ntot_int is not None, f"arb.zeta_nzeros(T_cut) = {nt}")
    check(f"N={N} : comptage total = changements de signe = {N}", ntot_int == ch == N,
          f"donc sous T_cut : {N} zeros, tous simples, tous sur la ligne ; aucun zero hors ligne, aucun zero multiple, aucun zero omis")
    check(f"N={N} : Z(T_cut) != 0 certifie (frontiere superieure hors ordonnee sur la ligne)", sign_cert(Tc)[0] != 0)
    P("")
P("Frontiere inferieure : aucun zero dans 0 < Im s <= 10 (compte par zeta_nzeros(10) = "
  f"{arb(10).zeta_nzeros()}). Zeros reels de la bande : aucun (classique) ; ils ne sont de toute facon pas comptes (Im > 0).")
P(f"Temps de la certification : {time.time()-t0:.1f} s.")
P("")

# Comparaison des hauteurs publiees aux zeros isoles par Arb
t0 = time.time()
zz = acb.zeta_zeros(1, 5000)
dev = max(abs(float(z.imag.mid()) - G[i]) for i, z in enumerate(zz))
rad = max(float(z.imag.rad()) for z in zz)
re_ok = all(z.real.contains(arb(0.5)) and z.real.rad() == 0 for z in zz)
check("hauteurs d'Odlyzko contre zeros isoles par Arb (acb.zeta_zeros, 5000)", dev < 3e-9,
      f"ecart max {dev:.1e} (precision annoncee de la table zeros1 : 3e-9) ; rayon max des boules Arb {rad:.1e} ; partie reelle exactement 1/2 : {re_ok}")
P(f"(Temps : {time.time()-t0:.1f} s.)")
P("")
P("Portee : resultat FINI. Il dit : sous T_cut, la liste est exhaustive et certifiee. Il ne dit rien au-dela de T_cut.")
P("Ce n'est pas une preuve compilee en Lean (calcul d'intervalles Arb, methode de Turing avec la borne de l'integrale de S(t) codee dans Arb).")
P("")

# =====================================================================================  2. marge d'insertion
P("## 2. Question A : le comptage autorise-t-il un zero supplementaire ?")
P("")
P("Effet de chaque operation sur les deux comptages certifies, pour une configuration SOUS T_cut (conjugues non comptes, Im > 0) :")
P("")
P("| operation | comptage total (multiplicite) | changements de signe de Z (zeros d'ordre impair sur la ligne) | compatible avec total = changements = N ? |")
P("|---|---|---|---|")
P("| ajout d'une paire miroir (1/2 - d + iT, 1/2 + d + iT) | N + 2 | N | non : total != N |")
P("| remplacement d'un zero ON par une paire | N + 1 | N - 1 | non |")
P("| deplacement conservant le total : deux zeros ON fusionnes en une paire | N | N - 2 | non : changements != N |")
P("| un zero ON rendu double (multiplicite 2) en retirant un voisin | N | N - 2 | non |")
P("")
P("Verdict A : sous T_cut = %.6f (N = 300) et T_cut = %.6f (N = 5000), AUCUNE de ces operations n'est permise par le comptage." % (RES[300][0], RES[5000][0]))
P("Au-dela de T_cut : le comptage calcule ici ne dit rien. Une configuration perturbee n'est d'ailleurs pas automatiquement le spectre")
P("d'une fonction verifiant les memes identites (produit d'Euler, equation fonctionnelle) ; le comptage l'exclut sans avoir a le savoir.")
P("")

# =====================================================================================  3. reste exact
P("## 3. Question B : le reste exact detecte-t-il une perturbation, et avec quelle erreur ?")
P("")
XMAX = 10 ** 7
sieve = np.ones(XMAX + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(XMAX ** .5) + 1):
    if sieve[i]: sieve[i * i::i] = False
PR = np.nonzero(sieve)[0]
ev, lw = [], []
for p in PR[PR <= int(XMAX ** .5) + 1]:
    q = int(p) * int(p)
    while q <= XMAX:
        ev.append(q); lw.append(math.log(p)); q *= int(p)
EV = np.concatenate([PR.astype(np.float64), np.array(ev, dtype=np.float64)])
LW = np.concatenate([np.log(PR.astype(np.float64)), np.array(lw)])
o = np.argsort(EV); EV, LW = EV[o], LW[o]
c0, c1 = np.cumsum(LW), np.cumsum(LW * EV)
mp.mp.dps = 30
c_m1 = float(mp.diff(mp.zeta, -1) / mp.zeta(-1))


def A_smooth(x):
    i = int(np.searchsorted(EV, x, side="left"))
    sm = (c0[i - 1] - c1[i - 1] / x) if i > 0 else 0.0
    bg = x / 2 - math.log(2 * math.pi) + c_m1 / x
    for k in range(1, 40):
        bg -= x ** (-2.0 * k) / (2 * k * (2 * k - 1))
    return sm - bg


RHO = 0.5 + 1j * G
WGT = 1.0 / (RHO * (RHO + 1))


def rec(lx, N):
    """reconstruction de reference -sum_{n<=N} (rho et conj rho) x^rho/(rho(rho+1)), vectorisee en lx = log x."""
    out = np.zeros_like(lx)
    for a in range(0, N, 250):
        b = min(a + 250, N)
        out += -2 * (WGT[a:b, None] * np.exp(np.outer(RHO[a:b], lx))).real.sum(axis=0)
    return out


def term(b, t, lx):
    r = complex(b, t)
    return -2 * ((1 / (r * (r + 1))) * np.exp(r * lx)).real


def perturb(kind, d, n, lx):
    """n = indice (1-based) du zero ON concerne ; 'add' : paire ajoutee a la hauteur gamma_n + 0.5 ecart ; 'rep' : gamma_n remplace ;
    'mov' : gamma_n et gamma_{n+1} fusionnes en une paire a leur milieu."""
    if kind == "add":
        tp = (G[n - 1] + G[n]) / 2
        return term(.5 - d, tp, lx) + term(.5 + d, tp, lx)
    if kind == "rep":
        tp = G[n - 1]
        return term(.5 - d, tp, lx) + term(.5 + d, tp, lx) - term(.5, tp, lx)
    tp = (G[n - 1] + G[n]) / 2
    return term(.5 - d, tp, lx) + term(.5 + d, tp, lx) - term(.5, G[n - 1], lx) - term(.5, G[n], lx)


def tail_bound_coeff(Tc, Nc):
    """Majorant CERTIFIE (inconditionnel) de sum_{gamma > Tc} 2 m/|rho(rho+1)| <= 2 sum 1/gamma^2,
    par sommation partielle avec la borne de Rosser (1941, th. 19) :
    |N(T) - (T/2pi log(T/2pi) - T/2pi + 7/8)| <= 0.137 log T + 0.443 log log T + 1.588, T >= 2,
    et N(Tc) = Nc certifie (section 1) : sum_{gamma>Tc} 1/gamma^2 = -Nc/Tc^2 + 2 int_Tc^inf N(t)/t^3 dt."""
    mp.mp.dps = 40
    Nup = lambda t: t / (2 * mp.pi) * mp.log(t / (2 * mp.pi)) - t / (2 * mp.pi) + mp.mpf(7) / 8 + mp.mpf("0.137") * mp.log(t) + mp.mpf("0.443") * mp.log(mp.log(t)) + mp.mpf("1.588")
    I = mp.quad(lambda t: Nup(t) / t ** 3, [Tc, 10 * Tc, 1000 * Tc, mp.inf])
    s = -mp.mpf(Nc) / mp.mpf(Tc) ** 2 + 2 * I
    return float(2 * s * mp.mpf("1.000001"))


P("Objet : reste LISSE A(x) (definition en tete). Formule explicite de cet objet : A(x) = -sum_rho m x^rho/(rho(rho+1)), absolument convergente ;")
P("les termes triviaux (-sum x^{-2k}/(2k(2k-1))), la constante -log 2pi et (zeta'/zeta)(-1)/x sont dans le fond ; A est continu (pas de demi-saut).")
P("Reconstruction de reference R_N : les N premiers zeros (certifies simples et en ligne, section 1), conjugues inclus, m = 1.")
P("")
P("Erreur CERTIFIEE de la reconstruction : A(x) - R_N(x) = contribution des zeros au-dessus de T_cut, dont rien n'est certifie sauf 0 < beta < 1 ;")
P("donc |A - R_N| <= x * eps_N, eps_N = sum_{gamma > T_cut} 2m/|rho(rho+1)| (majorant inconditionnel, sommation partielle + Rosser 1941).")
P("Une borne en sqrt(x) de cette queue supposerait ses zeros en ligne : c'est la question elle-meme, elle n'est pas utilisee comme certificat.")
P("")
EPS = {}
for N in (300, 5000):
    Tc, nt = RES[N]
    EPS[N] = tail_bound_coeff(Tc, N)
    P(f"- N = {N} : eps_N <= {EPS[N]:.4e} (inconditionnel) ; a titre de comparaison, le meme majorant SI la queue etait en ligne serait eps_N * sqrt(x)/x.")
P("")

NG = 4000
LX = np.linspace(math.log(2.0), math.log(XMAX - 1), NG)
Avals = np.array([A_smooth(math.exp(v)) for v in LX])
REC = {N: rec(LX, N) for N in (300, 1000, 5000)}
RESID = {N: Avals - REC[N] for N in REC}
sq = np.exp(LX / 2)
P(f"Grille : {NG} points en log x sur [log 2, log 1e7].")
P("")
P("| N | max |A - R_N|/sqrt x (observe) | max |A - R_N|/(x eps_N) (doit etre <= 1) | min de x eps_N / sqrt x sur la grille |")
P("|---|---|---|---|")
for N in (300, 5000):
    r = np.abs(RESID[N])
    P(f"| {N} | {np.max(r/sq):.3e} | {np.max(r/(np.exp(LX)*EPS[N])):.3e} | {np.min(np.exp(LX)*EPS[N]/sq):.3e} |")
    check(f"coherence : |A - R_{N}| sous le majorant certifie x eps_{N} sur toute la grille", np.max(r / (np.exp(LX) * EPS[N])) <= 1)
P("")

P("### 3a. Limite de detection, par operation, hauteur, ecart d, horizon (N = 5000, troncature et grille precisees)")
P("")
P("Detection CERTIFIEE de la perturbation Q a l'horizon X : il existe x <= X avec |A - R_N - Q| > x eps_N (sinon une queue admissible l'absorbe).")
P("Detection NUMERIQUE (non certifiee) : max |Q| / max |A - R_N| > 1 sur [2, X] (comparaison a un residu OBSERVE).")
P("")
P("| operation | indice n | hauteur | d | X | max|Q|/sqrt x | rapport num. max|Q|/max|A-R_N| | detection certifiee ? | max |A-R_N-Q|/(x eps_N) |")
P("|---|---|---|---|---|---|---|---|---|")
cert_any = False
rows_num = []
for kind in ("add", "rep", "mov"):
    for n in (1, 10, 100, 1000, 4999):
        for d in (0.02, 0.1, 0.3):
            Q = perturb(kind, d, n, LX)
            for X in (1e4, 1e7):
                m = LX <= math.log(X)
                rnum = np.max(np.abs(Q[m])) / np.max(np.abs(RESID[5000][m]))
                rc = np.max(np.abs(RESID[5000][m] - Q[m]) / (np.exp(LX[m]) * EPS[5000]))
                cert = rc > 1
                cert_any |= cert
                rows_num.append((kind, n, d, X, rnum))
                if d in (0.02, 0.3) and n in (10, 4999) or d == 0.1:
                    hgt = G[n - 1] if kind == "rep" else (G[n - 1] + G[n]) / 2
                    P(f"| {kind} | {n} | {hgt:.3f} | {d} | 1e{int(round(math.log10(X)))} | {np.max(np.abs(Q[m])/sq[m]):.2e} | {rnum:.3g} | {'OUI' if cert else 'non'} | {rc:.2e} |")
P("")
P("Lecture : la detection garantie a lieu aux PETITES abscisses (le majorant x eps_N y est le plus petit) et pour les paires BASSES ;")
P("elle ne grandit pas avec l'horizon (colonne de droite constante en X).")
P("")
P("Perturbations AU-DELA de la coupure T_cut (paire ajoutee a T_cut + 1, T_cut + 100, T_cut + 1e4) :")
P("")
P("| hauteur | d | max |A-R_N-Q|/(x eps_N) (X = 1e7) | detection garantie ? |")
P("|---|---|---|---|")
beyond_any = False
for dt in (1.0, 100.0, 1e4):
    tp = RES[5000][0] + dt
    for d in (0.1, 0.3, 0.45):
        Q = term(.5 - d, tp, LX) + term(.5 + d, tp, LX)
        rc = np.max(np.abs(RESID[5000] - Q) / (np.exp(LX) * EPS[5000]))
        beyond_any |= rc > 1
        P(f"| {tp:.1f} | {d} | {rc:.3e} | {'OUI' if rc > 1 else 'non'} |")
check("aucune perturbation AU-DELA de T_cut n'est detectee avec garantie (x <= 1e7)", not beyond_any,
      "la queue admissible (beta < 1 seulement) absorbe toute paire au-dessus de la coupure")
P("")
P("### 3c. Seuil de hauteur de la detection garantie (perturbation la plus haute detectee), selon N")
P("")
P("| N (coupure) | operation | d = 0 | d = 0,1 | d = 0,3 |")
P("|---|---|---|---|---|")
THR = {}
for N in (300, 5000):
    for kind in ("add", "rep", "mov"):
        cells = []
        for d in (0.0, 0.1, 0.3):
            best = 0
            for n in range(1, 160):
                Q = perturb(kind, d, n, LX)
                if np.max(np.abs(RESID[N] - Q) / (np.exp(LX) * EPS[N])) > 1:
                    best = n
            THR[(N, kind, d)] = best
            cells.append(f"n <= {best} (T ~ {G[best-1]:.1f})" if best else "aucune")
        P(f"| {N} | {kind} | " + " | ".join(cells) + " |")
P("")
P("(d = 0 : remplacement = zero rendu double ; ajout = zero double ajoute ; deplacement = deux zeros fusionnes en un zero double.)")
P("Portee : ces detections portent sur des hauteurs DEJA exclues par le comptage de la section 1 ; elles en sont une seconde lecture,")
P("independante, par les premiers (poids exacts). Garantie = majorant inconditionnel de la queue (Rosser 1941) ; arithmetique flottante")
P("64 bits controlee par mpmath (3b), pas en intervalles.")
P("")
P("Limite de detection NUMERIQUE (rapport > 1, non certifiee) : plus petit d detecte, par operation et hauteur (X = 1e7) :")
P("")
P("| operation | n=1 | n=10 | n=100 | n=1000 | n=4999 |")
P("|---|---|---|---|---|---|")
for kind in ("add", "rep", "mov"):
    cells = []
    for n in (1, 10, 100, 1000, 4999):
        dd = [d for (k, nn, d, X, r) in rows_num if k == kind and nn == n and X == 1e7 and r > 1]
        cells.append(f"{min(dd)}" if dd else "> 0,3")
    P(f"| {kind} | " + " | ".join(cells) + " |")
P("")
P("Erreur de ces rapports : ce sont des rapports a un RESIDU OBSERVE (troncature a N = 5000, queue non certifiee) ; leur variation avec N,")
P("la grille et la precision est mesuree en 3b. Les rapports 45 / 3 / 0,2 de E173 S6 sont de ce type : numeriques, non certifies.")
P("")

P("### 3b. Sensibilite : troncature, resolution, precision")
P("")
P("| quantite | valeur |")
P("|---|---|")
for N in (300, 1000, 5000):
    P(f"| max |A - R_{N}|/sqrt x | {np.max(np.abs(RESID[N])/sq):.3e} |")
for ng in (500, 1000, 2000, 4000):
    sel = np.linspace(0, NG - 1, ng).astype(int)
    P(f"| max |A - R_5000|/sqrt x, {ng} points | {np.max(np.abs(RESID[5000][sel])/sq[sel]):.3e} |")
mp.mp.dps = 30
idx = np.linspace(0, NG - 1, 8).astype(int)
dmax = 0.0
for i in idx:
    lx = mp.mpf(float(LX[i]))
    s = mp.mpf(0)
    for g in G[:300]:
        r = mp.mpc(0.5, float(g))
        s += -2 * mp.re(mp.exp(r * lx) / (r * (r + 1)))
    dmax = max(dmax, abs(float(s) - REC[300][i]))
check("precision flottante de R_300 contre mpmath 30 chiffres (8 abscisses)", dmax < 1e-9, f"ecart max {dmax:.1e}")
Q0 = perturb("rep", 0.1, 10, LX)
r_by_N = [np.max(np.abs(Q0)) / np.max(np.abs(RESID[N])) for N in (300, 1000, 5000)]
P("")
P(f"Rapport numerique (remplacement, n = 10, d = 0,1, X = 1e7) selon N = 300, 1000, 5000 : {r_by_N[0]:.3g} ; {r_by_N[1]:.3g} ; {r_by_N[2]:.3g}")
P("(le rapport depend de la troncature : il n'a pas de valeur de certificat).")
P("")

# =====================================================================================  4. paire lissee
P("## 4. Paire miroir, termes LISSES : terme croise")
P("")
P("Pour rho = beta + iT et son miroir 1 - conj(rho) : x^rho/(rho(rho+1)) * conj(x^{1-conj rho}/((1-conj rho)(2-conj rho))) = x / (w (w + 2)), w = rho(1 - rho).")
P("Re(1/(w(w+2))) a le signe de a(a+2) - b^2, a = beta(1-beta) + T^2, b = T(1-2beta) : positif des que 0 <= beta <= 1, T != 0.")
mx_err, mn_re = 0.0, 1e9
rng = np.random.default_rng(1)
for _ in range(2000):
    b = rng.uniform(0, 1); T = rng.uniform(0.5, 1e4); x = math.exp(rng.uniform(-3, 25))
    r = complex(b, T); rm = 1 - r.conjugate()
    lhs = (x ** r / (r * (r + 1))) * (x ** rm / (rm * (rm + 1))).conjugate()
    w = r * (1 - r)
    rhs = x / (w * (w + 2))
    mx_err = max(mx_err, abs(lhs - rhs) / abs(rhs)); mn_re = min(mn_re, (rhs.real / abs(rhs)))
check("identite du terme croise lisse (2000 tirages)", mx_err < 1e-9, f"ecart relatif max {mx_err:.1e} ; min Re/|.| = {mn_re:.3e} > 0")
P("Consequence (compilee, Terminal/MirrorPairExactSum.lean) : pour la paire isolee, le module au carre de la somme lissee depasse la somme des carres ;")
P("aucune compensation INTERNE a la paire, en termes lisses comme en termes bruts. Rien sur la somme avec les autres zeros.")
P("")

P("## 5. Bilan des controles")
P("")
P(f"{sum(c for _, c in CHK)}/{len(CHK)} PASS ; duree {time.time()-t_start:.0f} s.")
open(os.path.join(HERE, "e174_certified_count_and_detection_output.md"), "w").write("\n".join(OUT) + "\n")
print("\n".join(OUT[-3:]))
if not all(c for _, c in CHK):
    sys.exit(1)
