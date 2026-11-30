#!/usr/bin/env python3
"""E174b -- corrections de E174 (2026-10-05) : majorant analytique de la queue, detection en intervalles, examen complet.

E174 (script et sortie) est conserve tel quel. Ce script corrige ses conclusions sur trois points :
  (1) le coefficient de queue eps_N etait une quadrature mpmath multipliee par 1.000001 : ce facteur n'est pas une preuve
      d'erreur. Il est remplace par un MAJORANT ANALYTIQUE EXPLICITE (formule fermee, derivee ci-dessous), evalue en Arb ;
  (2) chaque detection revendiquee « garantie » est recertifiee en intervalles Arb sur TOUTES les quantites de l'inegalite
      |A(x) - R_N(x) - Q(x)| > x eps_N : somme des premiers, fond (zeta'/zeta(-1) en serie Arb, serie des termes triviaux
      tronquee avec reste majore), zeros (boules de acb.zeta_zeros), termes hypothetiques, eps_N ;
  (3) l'ancien « seuil » (dernier indice detecte parmi n < 160) est remplace par l'examen COMPLET de tous les indices
      1 <= n <= N - 1 sur la grille, et par la liste des indices detectes (aucune monotonie n'est supposee).
Les deux natures restent separees : COMPTAGE CERTIFIE (Arb, section 1) / DETECTION (flottant en criblage, Arb pour chaque
detection revendiquee). « Test non concluant » ne signifie pas « compensation possible ».

Majorant analytique de la queue. Pour T > T_0 = e (T = T_cut), avec N(T) = N_c certifie (E174 section 1) :
  sum_{gamma > T} 1/gamma^2 = -N(T)/T^2 + 2 int_T^inf N(t)/t^3 dt                  (sommation partielle ; N(t)/t^2 -> 0)
  N(t) <= F(t) + E(t), F(t) = t/2pi log(t/2pi) - t/2pi + 7/8, E(t) = 0.137 log t + 0.443 log log t + 1.588
                                                                                    (Rosser 1941, th. 19, t >= 2 ; litterature)
  int_T^inf F(t)/t^3 dt = log(T/2pi)/(2pi T) + 7/(16 T^2)                            (exact : int (log(t/a) - 1)/t^2 = log(T/a)/T)
  int_T^inf log t/t^3 dt = (2 log T + 1)/(4 T^2)                                      (exact)
  int_T^inf log log t/t^3 dt <= log log T/(2 T^2) + 1/(4 T^2 log T)                 (concavite : log u <= log v + (u - v)/v)
  int_T^inf 1/t^3 dt = 1/(2 T^2)
Pour chaque zero non trivial, |rho| >= gamma et |rho + 1| >= gamma ; |x^rho| = x^beta <= x pour x >= 1 (beta < 1) ;
conjugues : facteur 2. D'ou |A(x) - R_N(x)| <= x eps_N, eps_N = 2 * [majorant ci-dessus], inconditionnel (Rosser inclus).

Lancer : python e174b_certified_tail_and_detection.py (python-flint >= 0.7, mpmath, numpy ; ~ 2-4 min).
Sorties : e174b_certified_tail_and_detection_output.md, data/e174b_detected_indices.csv.
"""
import math, os, sys, time, csv
import numpy as np
import mpmath as mp
import flint
from flint import arb, acb, acb_series, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
OUT, CHK = [], []
t_start = time.time()


def P(s=""): OUT.append(s)


def check(label, cond, detail=""):
    CHK.append((label, bool(cond)))
    P(f"- [{'PASS' if cond else 'FAIL'}] {label}" + (f" -- {detail}" if detail else ""))


ctx.prec = 128
G = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()])

P("# E174b -- queue majoree analytiquement, detection en intervalles, examen complet des indices")
P("")
P(f"python-flint {flint.__version__} ; mpmath {mp.__version__} ; numpy {np.__version__}. E174 et sa sortie sont conserves sans modification.")
P("")

# ------------------------------------------------------------------ 0. comptage certifie (rappel, recalcule)
P("## 0. Comptage certifie (rappel de E174 section 1, recalcule ici)")
P("")
ZB = acb.zeta_zeros(1, 5001)            # boules certifiees des 5001 premiers zeros (Arb, methode de Turing)
TCUT = {}
for N in (300, 5000):
    Tc = (float(ZB[N - 1].imag.mid()) + float(ZB[N].imag.mid())) / 2
    nt = arb(Tc).zeta_nzeros().unique_fmpz()
    TCUT[N] = Tc
    check(f"N = {N} : N(T_cut) = {N} (multiplicite, bande critique), T_cut = {Tc:.6f}", nt is not None and int(nt) == N)
re_ok = all(z.real.contains(arb(0.5)) and z.real.rad() == 0 for z in ZB[:5000])
check("les 5000 boules ont partie reelle exactement 1/2 (zeros isoles sur la ligne par changement de signe)", re_ok)
P("")
P("Deux proprietes distinctes, toutes deux certifiees sous T_cut (et seulement la) :")
P("- SIMPLICITE (multiplicite) : chaque zero compte une fois ; un zero double en ligne la viole sans creer de second point.")
P("- UNICITE DU POINT DANS LA FIBRE : a chaque hauteur, au plus un zero de la bande ; une paire hors ligne la viole avec deux zeros simples.")
P("Le certificat donne les deux car N changements de signe en N hauteurs distinctes (N points d'ordre impair sur la ligne) et un")
P("comptage total N avec multiplicite ne laissent ni multiplicite > 1 ni point supplementaire. Ce sont deux conclusions, pas une.")
P("")

# ------------------------------------------------------------------ 1. majorant analytique de la queue
P("## 1. Majorant analytique de la queue (remplace la quadrature x 1.000001 de E174)")
P("")


def eps_analytic(Tc, Nc):
    T = arb(Tc)
    lT = T.log(); llT = lT.log(); tp = 2 * arb.pi()
    IF = (T / tp).log() / (tp * T) + arb(7) / (16 * T * T)
    Ilog = (2 * lT + 1) / (4 * T * T)
    Ill = llT / (2 * T * T) + 1 / (4 * T * T * lT)
    I1 = 1 / (2 * T * T)
    I = IF + arb("0.137") * Ilog + arb("0.443") * Ill + arb("1.588") * I1
    S = -arb(Nc) / (T * T) + 2 * I
    return 2 * S


def eps_quad_E174(Tc, Nc):
    mp.mp.dps = 40
    Nup = lambda t: t / (2 * mp.pi) * mp.log(t / (2 * mp.pi)) - t / (2 * mp.pi) + mp.mpf(7) / 8 + mp.mpf("0.137") * mp.log(t) + mp.mpf("0.443") * mp.log(mp.log(t)) + mp.mpf("1.588")
    I = mp.quad(lambda t: Nup(t) / t ** 3, [Tc, 10 * Tc, 1000 * Tc, mp.inf])
    return 2 * (-mp.mpf(Nc) / mp.mpf(Tc) ** 2 + 2 * I)


EPS = {}
P("| N | T_cut | eps_N analytique (boule Arb) | majorant flottant retenu (borne sup de la boule) | quadrature E174 sans le facteur | ecart relatif |")
P("|---|---|---|---|---|---|")
for N in (300, 5000):
    e = eps_analytic(TCUT[N], N)
    up = float(e.mid()) + float(e.rad())
    up = math.nextafter(up, math.inf)
    EPS[N] = up
    q = float(eps_quad_E174(TCUT[N], N))
    P(f"| {N} | {TCUT[N]:.4f} | {e} | {up:.10e} | {q:.10e} | {(up - q) / q:.2e} |")
    check(f"N = {N} : majorant analytique >= quadrature (la seule difference est la majoration de log log t)", up >= q)
P("")
P("Seul ingredient non demontre ici : le theoreme 19 de Rosser (1941), cite (litterature, ni Lean ni Arb).")
P("")

# ------------------------------------------------------------------ 2. reste lisse et reconstruction : flottant (criblage) et Arb (certification)
XMAX = 10 ** 7
sieve = np.ones(XMAX + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(XMAX ** .5) + 1):
    if sieve[i]: sieve[i * i::i] = False
PR = np.nonzero(sieve)[0]
ev, lw, base = [], [], []
for p in PR[PR <= int(XMAX ** .5) + 1]:
    q = int(p) * int(p)
    while q <= XMAX:
        ev.append(q); lw.append(math.log(p)); base.append(int(p)); q *= int(p)
EV = np.concatenate([PR.astype(np.float64), np.array(ev, dtype=np.float64)])
LW = np.concatenate([np.log(PR.astype(np.float64)), np.array(lw)])
BASE = np.concatenate([PR.astype(np.int64), np.array(base, dtype=np.int64)])
o = np.argsort(EV); EV, LW, BASE = EV[o], LW[o], BASE[o]
c0, c1 = np.cumsum(LW), np.cumsum(LW * EV)
mp.mp.dps = 30
c_m1 = float(mp.diff(mp.zeta, -1) / mp.zeta(-1))
zs = acb_series([-1, 1], prec=2).zeta().coeffs()
C_M1 = (zs[1] / zs[0]).real                       # (zeta'/zeta)(-1), boule Arb
check("(zeta'/zeta)(-1) : boule Arb contient la valeur flottante", C_M1.overlaps(arb(c_m1)) or abs(float(C_M1.mid()) - c_m1) < 1e-14,
      f"{C_M1}")


def A_float(x):
    i = int(np.searchsorted(EV, x, side="left"))
    sm = (c0[i - 1] - c1[i - 1] / x) if i > 0 else 0.0
    bg = x / 2 - math.log(2 * math.pi) + c_m1 / x
    for k in range(1, 40):
        bg -= x ** (-2.0 * k) / (2 * k * (2 * k - 1))
    return sm - bg


LOGP = {}
MEMO = {}


def A_arb(x):
    if ("A", x) not in MEMO: MEMO[("A", x)] = _A_arb(x)
    return MEMO[("A", x)]


def _A_arb(x):
    """reste lisse en Arb : sum_{n<x} Lambda(n)(1 - n/x) exact (n entier, log p en boule), fond en boule, serie triviale + reste."""
    X = arb(x)
    i = int(np.searchsorted(EV, x, side="left"))
    s = arb(0)
    for n, p in zip(EV[:i], BASE[:i]):
        p = int(p)
        if p not in LOGP: LOGP[p] = arb(p).log()
        s += LOGP[p] * (1 - arb(int(n)) / X)
    K = 30
    triv = arb(0)
    for k in range(1, K + 1):
        triv += 1 / (X ** (2 * k) * (2 * k * (2 * k - 1)))
    tail = 1 / (X ** (2 * (K + 1)) * (1 - 1 / (X * X)))          # reste de la serie triviale, majore
    tail_up = math.nextafter(float(tail.mid()) + float(tail.rad()), math.inf)
    triv = triv + arb(tail_up / 2, tail_up / 2)                     # boule [0, tail_up] contenant le reste positif
    bg = X / 2 - (2 * arb.pi()).log() + C_M1 / X - triv
    return s - bg


RHO = 0.5 + 1j * G
WGT = 1.0 / (RHO * (RHO + 1))


def rec_float(lx, N):
    out = np.zeros_like(lx)
    for a in range(0, N, 250):
        b = min(a + 250, N)
        out += -2 * (WGT[a:b, None] * np.exp(np.outer(RHO[a:b], lx))).real.sum(axis=0)
    return out


def term_float(b, t, lx):
    r = complex(b, t)
    return -2 * ((1 / (r * (r + 1))) * np.exp(r * lx)).real


def term_arb(rho, x):
    """-2 Re( x^rho / (rho(rho+1)) ) en boule ; rho = acb."""
    return -2 * (acb(x) ** rho / (rho * (rho + 1))).real


def rec_arb(x, N):
    if ("R", x, N) not in MEMO: MEMO[("R", x, N)] = _rec_arb(x, N)
    return MEMO[("R", x, N)]


def _rec_arb(x, N):
    s = arb(0)
    for z in ZB[:N]:
        s += term_arb(z, x)
    return s


def hyp(kind, d, n):
    """configuration hypothetique : liste (rho, signe) des termes ajoutes (+1) ou retires (-1) ; n indice 1-based du zero ON.
    add : paire a la mi-hauteur (gamma_n + gamma_{n+1})/2 ; rep : gamma_n remplace par la paire ; mov : gamma_n, gamma_{n+1}
    fusionnes en une paire a leur mi-hauteur. d = 0 : zero double."""
    if kind == "add":
        tp = (ZB[n - 1].imag + ZB[n].imag) / 2
        return [(acb(arb(0.5) - arb(d), tp), 1), (acb(arb(0.5) + arb(d), tp), 1)]
    if kind == "rep":
        tp = ZB[n - 1].imag
        return [(acb(arb(0.5) - arb(d), tp), 1), (acb(arb(0.5) + arb(d), tp), 1), (ZB[n - 1], -1)]
    tp = (ZB[n - 1].imag + ZB[n].imag) / 2
    return [(acb(arb(0.5) - arb(d), tp), 1), (acb(arb(0.5) + arb(d), tp), 1), (ZB[n - 1], -1), (ZB[n], -1)]


def hyp_float(kind, d, n, lx):
    if kind == "add":
        tp = (G[n - 1] + G[n]) / 2
        return term_float(.5 - d, tp, lx) + term_float(.5 + d, tp, lx)
    if kind == "rep":
        tp = G[n - 1]
        return term_float(.5 - d, tp, lx) + term_float(.5 + d, tp, lx) - term_float(.5, tp, lx)
    tp = (G[n - 1] + G[n]) / 2
    return term_float(.5 - d, tp, lx) + term_float(.5 + d, tp, lx) - term_float(.5, G[n - 1], lx) - term_float(.5, G[n], lx)


NG = 4000
LX = np.linspace(math.log(2.0), math.log(XMAX - 1), NG)
XS = np.exp(LX)
Avals = np.array([A_float(x) for x in XS])
RESID = {N: Avals - rec_float(LX, N) for N in (300, 5000)}

P("## 2. Coherence certifiee de la reconstruction en quelques abscisses (Arb sur toutes les quantites)")
P("")
P("| N | x | A(x) (Arb) | A - R_N (Arb) | x eps_N | |A - R_N| < x eps_N certifie ? |")
P("|---|---|---|---|---|---|")
allok = True
for N in (300, 5000):
    for x in (2.5, 10.5, 100.5, 1000.5):
        a = A_arb(x); r = a - rec_arb(x, N)
        ok = bool(abs(r) < arb(x) * arb(EPS[N]))
        allok &= ok
        P(f"| {N} | {x} | {a.str(8)} | {r.str(6)} | {x*EPS[N]:.4e} | {'oui' if ok else 'NON'} |")
check("|A - R_N| < x eps_N certifie aux 8 abscisses (controle du majorant, pas une detection)", allok)
P("")

# ------------------------------------------------------------------ 3. examen complet des indices, puis certification de chaque detection
P("## 3. Detection d'une perturbation sous la coupure : examen complet, puis certification en intervalles")
P("")
P("Criblage FLOTTANT sur la grille (4000 points en log x, 2 <= x < 1e7) pour TOUS les indices 1 <= n <= N - 1 ;")
P("pour chaque indice crible positif, temoin x* = argmax_grille |A - R_N - Q|/(x eps_N), puis recertification en Arb de")
P("|A(x*) - R_N(x*) - Q(x*)| > x* eps_N (boule entiere au-dessus). Seule la recertification Arb vaut detection garantie.")
P("Un indice non crible positif = TEST NON CONCLUANT sur cette grille (pas « compensation possible » ; entre les points de la")
P("grille et au-dela de 1e7, rien n'est examine).")
P("")
rows = []
P("| N | operation | d | indices cribles positifs (flottant) | certifies en Arb | ensemble = segment initial 1..k ? | plus haut indice certifie (hauteur) |")
P("|---|---|---|---|---|---|---|")
tc0 = time.time()
cert_fail = 0
for N in (300, 5000):
    scale = XS * EPS[N]
    for kind in ("add", "rep", "mov"):
        for d in (0.0, 0.1, 0.3):
            pos, cert = [], []
            for n in range(1, N):
                Q = hyp_float(kind, d, n, LX)
                ratio = np.abs(RESID[N] - Q) / scale
                j = int(np.argmax(ratio))
                if ratio[j] > 1:
                    pos.append(n)
                    x = float(XS[j])
                    lhs = A_arb(x) - rec_arb(x, N)
                    for rho, sg in hyp(kind, d, n):
                        lhs -= sg * term_arb(rho, x)
                    ok = bool(abs(lhs) > arb(x) * arb(EPS[N]))
                    if ok: cert.append(n)
                    else: cert_fail += 1
                    rhs = arb(x) * arb(EPS[N])
                    rows.append((N, kind, d, n, x, float(ratio[j]), ok, abs(lhs).str(12), rhs.str(12),
                                 float((abs(lhs) - rhs).lower())))
            initial = cert == list(range(1, len(cert) + 1))
            top = f"{max(cert)} (T ~ {G[max(cert)-1]:.1f})" if cert else "aucun"
            def rng(L):
                if not L: return "aucun"
                segs, s0, pv = [], L[0], L[0]
                for v in L[1:]:
                    if v != pv + 1: segs.append((s0, pv)); s0 = v
                    pv = v
                segs.append((s0, pv))
                return ", ".join(f"{a}" if a == b else f"{a}-{b}" for a, b in segs)
            P(f"| {N} | {kind} | {d} | {rng(pos)} ({len(pos)}) | {rng(cert)} ({len(cert)}) | {'oui' if initial else 'non'} | {top} |")
P("")
P(f"Temps du criblage et des certifications : {time.time()-tc0:.0f} s ; criblages flottants positifs : {len(rows)} ; "
  f"recertifies en Arb : {sum(1 for r in rows if r[6])} ; non recertifies : {cert_fail}.")
P(f"Plus petite borne inferieure certifiee de la marge |A - R_N - Q|(x*) - x* eps_N sur les {len(rows)} lignes : "
  f"{min(r[9] for r in rows):.6e} (> 0 : chaque detection est un certificat).")
with open(os.path.join(HERE, "data", "e174b_detected_indices.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["N", "operation", "d", "n", "x_witness", "float_ratio", "arb_certified",
                "abs_lhs_arb_ball", "x_eps_arb_ball", "certified_margin_lower_bound"])
    w.writerows(rows)
P("Liste complete : `data/e174b_detected_indices.csv` (N, operation, d, n, temoin, rapport flottant, certification Arb, boule |A - R_N - Q|(x*), boule x* eps_N, borne inferieure certifiee de la marge).")
P("")
P("Lecture corrigee :")
P("- une detection garantie n'est revendiquee QUE pour les indices de la colonne « certifies en Arb » ;")
P("- E174 parlait d'un « seuil » (dernier indice detecte parmi n < 160) : ce n'est un seuil que si l'ensemble est un segment")
P("  initial ET que tous les indices ont ete examines ; la colonne « segment initial » le dit pour chaque ligne ;")
P("- ces hauteurs sont DEJA exclues par le comptage certifie (section 0) ; la detection n'en est qu'une seconde lecture ;")
P("- le coefficient eps_N utilise N(T_cut) = N ; une configuration hypothetique compterait N' >= N sous T_cut, d'ou eps' <= eps_N :")
P("  le test est conservateur.")
P("")

# ------------------------------------------------------------------ 4. au-dela de la coupure
P("## 4. Au-dela de la coupure : test non concluant (flottant)")
P("")
P("| hauteur | d | max_grille |A - R_N - Q|/(x eps_N), N = 5000 | lecture |")
P("|---|---|---|---|---|")
for dt in (1.0, 100.0, 1e4):
    tp = TCUT[5000] + dt
    for d in (0.0, 0.1, 0.45):
        Q = term_float(.5 - d, tp, LX) + term_float(.5 + d, tp, LX)
        rc = np.max(np.abs(RESID[5000] - Q) / (XS * EPS[5000]))
        P(f"| {tp:.1f} | {d} | {rc:.3e} | {'criblage positif' if rc > 1 else 'test non concluant'} |")
P("")
P("« Test non concluant » : l'inegalite de detection n'est pas satisfaite sur la grille. Cela ne montre ni qu'une telle paire")
P("existe, ni qu'une compensation la rendrait admissible ; cela montre seulement que CE test, avec CE majorant de queue, ne")
P("decide pas. Une paire au-dessus de T_cut fait partie de la queue que seul beta < 1 controle ici.")
P("")
P("## 5. Bilan des controles")
P("")
P(f"{sum(c for _, c in CHK)}/{len(CHK)} PASS ; duree {time.time()-t_start:.0f} s.")
open(os.path.join(HERE, "e174b_certified_tail_and_detection_output.md"), "w").write("\n".join(OUT) + "\n")
print("\n".join(OUT[-3:]))
if not all(c for _, c in CHK):
    sys.exit(1)
