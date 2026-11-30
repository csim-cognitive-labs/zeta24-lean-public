#!/usr/bin/env python3
"""E173 : audit de E118, E163b, E172 ; depassement a abscisse commune ; somme collective signee ; lien avec les premiers.

Numerique, hors Lean. Hauteurs publiees d'Odlyzko deja presentes dans le depot (300 et 5000 premieres).
Deux objets a ne pas confondre :
  BRUT   : terme de Tour  F_rho(x) = x^rho / rho               (zeroTerm du depot ; E118, E163b, raccords de E172)
  LISSE  : terme du reste lisse  -m x^rho / (rho (rho+1))      (nontrivialZeroResidueTerm, followingSum, CollectiveBudget)
Aucune borne n'est transportee de l'un a l'autre.
Toute configuration OFF est HYPOTHETIQUE : un spectre modifie n'est pas le spectre de zeta, il n'herite pas de
l'identite exacte avec les memes premiers.
Chaque controle est une assertion executee (TDD) ; la sortie est e173_off_surplus_audit_output.md.
Reproduction : python3 e173_off_surplus_audit.py   (environ une minute)
"""
import math, os, time
import numpy as np
import mpmath as mp

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
T300 = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()])
T5000 = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()])
assert np.max(np.abs(T300 - T5000[:300])) < 1e-8
out = []
P = out.append
NCHK = [0]


def check(label, cond, detail=""):
    NCHK[0] += 1
    P(f"- CONTROLE {label} : {'PASS' if cond else 'FAIL'}" + (f" ; {detail}" if detail else ""))
    assert cond, label


def Tz(n):  # hauteur du zero d'indice global n (1-based)
    return float(T5000[n - 1])


def Fraw(b, t, x):
    """terme BRUT x^rho/rho (complexe)"""
    rho = complex(b, t)
    return np.exp(rho * np.log(x)) / rho


def nrm(b, t):
    return math.hypot(b, t)


def phi(b, t):
    return math.atan2(t, b)


def contact(b, t, k):
    return math.exp((phi(b, t) + k * math.pi) / t)


P("# E173 : audit de E118, E163b, E172 ; depassement, somme collective, lien avec les premiers")
P("")
P("Sortie de `e173_off_surplus_audit.py`. BRUT = x^rho/rho (Tour) ; LISSE = -m x^rho/(rho(rho+1)) (reste lisse, budget collectif).")
P("Toute configuration OFF est hypothetique. Chaque ligne CONTROLE est une assertion executee.")
P("")

# ============================================================== 1. E118
P("## 1. E118 : reproduction, objet de chaque courbe, signe aux contacts")
P("")
P("Objet de E118 : terme BRUT, non normalise, contribution INDIVIDUELLE, evalue aux contacts PROPRES de chaque Tour")
P("(abscisses differentes pour les deux courbes). phi = arg(b+iT) ; C_k = exp((phi+k pi)/T) ; A(k) = C_k^b/|b+iT|.")
P("")
T1 = Tz(1)
TSPEC = 14.134725          # hauteur arrondie a six decimales (valeurs de reference de la demande d'audit)
ref = {(0.5, 0): 0.074649949, (0.5, 9): 0.202954660, (0.6, 0): 0.075421923, (0.6, 9): 0.250461521}
for (b, k), v in ref.items():
    A = contact(b, TSPEC, k) ** b / nrm(b, TSPEC)
    A9 = contact(b, T1, k) ** b / nrm(b, T1)
    check(f"E118 A_{b}({k})", abs(A - v) < 5e-10 and abs(A9 - v) < 1e-8,
          f"T = 14,134725 : {A:.9f} (attendu {v:.9f}) ; T = {T1:.9f} (publie, celui de E118) : {A9:.9f}")
mx_im = mx_re = 0.0
for b in (0.5, 0.6):
    for k in range(0, 21):
        c = contact(b, T1, k)
        z = Fraw(b, T1, c)
        A = c ** b / nrm(b, T1)
        mx_im = max(mx_im, abs(z.imag) / A)
        mx_re = max(mx_re, abs(z.real - (-1) ** k * A) / A)
check("E118 signe au contact propre Re F(C_k) = (-1)^k A(k), Im = 0", mx_im < 1e-10 and mx_re < 1e-10,
      f"k = 0..20, b = 0,5 et 0,6 : ecart relatif max Re {mx_re:.1e}, Im {mx_im:.1e} (compile : zeroTerm_re_at_contact)")
xs118 = (nrm(0.6, T1) / nrm(0.5, T1)) ** (1 / 0.1)
P("")
P("Constats sur E118 (corrections consignees ici, le script E118 n'est pas modifie) :")
P(f"- le rapport d'amplitude a l'etage k compare deux abscisses DIFFERENTES (C_k(0,6) < C_k(0,5)) : a k = 0, 1,1142 contre 1,1147 ;")
P(f"  a abscisse COMMUNE le rapport est |rho_e|/|rho_l| x^0,1, egal a 1 en x* = {xs118:.6f} ; l'amplitude OFF depasse pour tout x > x*,")
P("  donc a tout etage k >= 0 (le texte de E118 dit « k >= 1 » : le rapport a k = 0 vaut 1,010341 > 1, il depasse deja).")
sur = []
for k in range(0, 13):
    c = contact(0.5, T1, k)
    sur.append(Fraw(0.6, T1, c).real - Fraw(0.5, T1, c).real)
alt = all(sur[i] * sur[i + 1] < 0 for i in range(len(sur) - 1))
check("E118 surplus SIGNE alterne (abscisses communes = contacts de la reference ON)", alt,
      "Re F_0,6 - Re F_0,5 aux contacts ON k = 0..12 : " + ", ".join(f"{v:+.4f}" for v in sur[:6]) + ", ...")
P("- le surplus d'AMPLITUDE est positif et croissant ; le surplus SIGNE alterne de signe a chaque contact : la grandeur tracee")
P("  « energie signee » est Re(x^rho/rho), elle n'est pas une energie positive ; aucun theoreme du depot ne la nomme ainsi.")
P("")

# ============================================================== 2. E163b
P("## 2. E163b : demi-somme de la paire, denominateurs exacts contre cosh")
P("")
P("Objet de E163b : terme BRUT ramene a sqrt(x) et multiplie par |rho_ON(T_n)| (normalisation propre a chaque hauteur) ou |rho_1| (commune) ;")
P("courbes individuelles et demi-somme de la paire ; abscisse commune u = log x in [0, 4].")
P("Demi-somme exacte : |rho_0| e^{iTu} (e^{du}/rho_+ + e^{-du}/rho_-)/2. La formule cosh(du) est exacte pour (e^{du}+e^{-du})/2 seul.")
P("Identite exacte (compilee : mirror_pair_normSq) : |F_+ + F_-|^2 = |F_+|^2 + |F_-|^2 + 2 x Re(1/(rho(1-rho))), terme croise > 0.")
P("")
P("| T_n | d | max ||demi-somme| - cosh(du)| sur u in [0,4] | meme ecart relatif | ecart a u = 0 | tolerance de E163b |")
P("|---|---|---|---|---|---|")
uu = np.linspace(0, 4, 40001)
mxid = 0.0
dev163 = {}
for n in (1, 2, 3):
    t = Tz(n)
    for d in (0.1, 0.05, 0.3):
        rp, rm, r0 = complex(0.5 + d, t), complex(0.5 - d, t), complex(0.5, t)
        half = abs(r0) * (np.exp(d * uu) / rp + np.exp(-d * uu) / rm) / 2
        dev = np.abs(np.abs(half) - np.cosh(d * uu))
        dev163[(n, d)] = float(dev.max())
        P(f"| {t:.6f} | {d} | {dev.max():.2e} | {np.max(dev / np.cosh(d * uu)):.2e} | {dev[0]:.2e} | 2e-3 |")
        # identite exacte au carre
        x = np.exp(uu)
        Fp, Fm = Fraw(0.5 + d, t, x), Fraw(0.5 - d, t, x)
        lhs = np.abs(Fp + Fm) ** 2
        cr = (1 / (rp * (1 - rp))).real
        rhs = np.abs(Fp) ** 2 + np.abs(Fm) ** 2 + 2 * x * cr
        mxid = max(mxid, float(np.max(np.abs(lhs - rhs) / rhs)))
        assert cr > 0 and np.all(np.abs(Fp + Fm) > np.maximum(np.abs(Fp), np.abs(Fm)))
check("E163b identite exacte du carre de la paire", mxid < 1e-12, f"ecart relatif max {mxid:.1e} ; terme croise > 0 ; |paire| > |chaque membre| en tout point")
check("E163b ecart a cosh reproduit (d = 0,1)", abs(dev163[(1, 0.1)] - 1.5e-4) < 1e-5 and abs(dev163[(2, 0.1)] - 6.9e-5) < 1e-5,
      f"T_1 : {dev163[(1,0.1)]:.1e}, T_2 : {dev163[(2,0.1)]:.1e}, T_3 : {dev163[(3,0.1)]:.1e} (E163b : 1,5e-04 ; 6,9e-05 ; 4,9e-05)")
P("")
P("Constat : E163b ne REMPLACE pas la paire ponderee par cosh ; il calcule la demi-somme avec 1/rho_+ et 1/rho_- et mesure l'ecart a cosh")
P("(tolerance 2e-3). L'ecart vient des seuls denominateurs ; il est non nul des u = 0 et d'ordre d/T^2. La legende « ce que lit le cote")
P("arithmetique » designe la paire BRUTE isolee ; le cote arithmetique lit la somme sur tous les zeros, et le budget du depot porte sur le terme LISSE.")
P("")

# ============================================================== 3. E172 index
P("## 3. E172 : indexation du premier partage, avant / apres")
P("")
s = np.ones(10 ** 7 + 1, dtype=bool); s[:2] = False
for i in range(2, int(1e7 ** .5) + 1):
    if s[i]: s[i * i::i] = False
PR = np.nonzero(s)[0]
del s
PRIMES = [int(p) for p in PR[:6000]]
P("Convention Lean : nZeroSourceIndex z = nombre de membres superieurs qui precedent z (0 pour le premier) ; occurrence z = Nat.nth Prime (index) ;")
P("expectedMinimumPrime z = Nat.nth Prime (index + 1) ; Nat.nth Prime 0 = 2. Avec n = indice global 1-based (index = n - 1) et PRIMES 0-based :")
P("Occ(n) = PRIMES[n-1], p_min(n) = PRIMES[n] ; premier partage du passage n -> n+1 = p_min(n) = Occ(n+1) = PRIMES[n].")
check("index PRIMES[0] = 2 = Nat.nth Prime 0", PRIMES[0] == 2 and PRIMES[1] == 3 and PRIMES[2] == 5)
check("index premier partage p_min(n) = Occ(n+1) = PRIMES[n]", all(PRIMES[(n + 1) - 1] == PRIMES[n] for n in range(1, 300)),
      "passage quittant le zero n : PRIMES[n] ; l'acces PRIMES[n-1] est Occ(n), le premier du raccord PRECEDENT")
src = open(os.path.join(HERE, "e172_second_off_zero_window.py")).read()
check("index E172 actuel : trois acces PRIMES[n], PRIMES[j0 + i], PRIMES[j0 + i] ; aucun PRIMES[n - 1] ni PRIMES[j0 + i - 1]",
      src.count("PRIMES[j0 + i]") == 2 and "M = PRIMES[n] " in src and "PRIMES[n - 1]" not in src and "PRIMES[j0 + i - 1]" not in src)
P("")
P("Passage 3 -> 4 du monde OFF (premier bas (b, T3) vers second (1-b, T3), depart d'indice global n = j0+2), rapport M^{1-2b} |rho_b|/|rho_{1-b}| :")
P("")
P("| b | mediane AVANT (M = PRIMES[n-1] = Occ du depart) | mediane APRES (M = PRIMES[n] = premier partage) | sortie E172 corrigee |")
P("|---|---|---|---|")
exp172 = {0.45: 1.7306, 0.4: 2.9950, 0.2: 26.8661}
old172 = {0.45: 1.7292, 0.4: 2.9900, 0.2: 26.7321}
for b in (0.45, 0.4, 0.2):
    av, ap = [], []
    for j0 in (1, 10, 50, 100, 200):
        n = j0 + 2
        t3 = Tz(n)
        f = nrm(b, t3) / nrm(1 - b, t3)
        av.append(PRIMES[n - 1] ** (1 - 2 * b) * f)
        ap.append(PRIMES[n] ** (1 - 2 * b) * f)
    P(f"| {b} | {np.median(av):.4f} | {np.median(ap):.4f} | {exp172[b]:.4f} |")
    assert abs(np.median(ap) - exp172[b]) < 6e-5 and abs(np.median(av) - old172[b]) < 6e-5
check("E172 avant / apres reproduits", True, "AVANT = 1,7292 ; 2,9900 ; 26,7321 (commit 1170a73e) ; APRES = 1,7306 ; 2,9950 ; 26,8661 (commit 972d63d1)")
P("")
P("Constat : la correction de rang change les valeurs de moins de 1 % et aucun cote de 1. Dans le monde OFF de E172 la paire occupe les positions 3 et 4")
P("(elle remplace deux zeros reels) : les rangs des zeros suivants sont inchanges. Les mondes P et S remplacent a des hauteurs differentes (T3, T4) ;")
P("la comparaison a meme hauteur est S3 contre P (deja dans E172) et la section 4 ci-dessous.")
P("")

# ============================================================== 4. depassement a abscisse commune
P("## 4. Depassement a abscisse commune (BRUT ; mesures fonctions de (b, T) seuls, aucun poids premier lu)")
P("")
P("Pour chaque hauteur : ON (1/2, T), membre bas (1/2 - d, T), miroir haut (1/2 + d, T), paire entiere (somme des deux, phases et denominateurs exacts).")
P("Identite controlee : |F_b(x)|/|F_1/2(x)| = |1/2+iT|/|b+iT| x^(b-1/2). x* = abscisse d'egalite miroir haut / ON de meme hauteur.")
P("")
P("| n | T_n | d | identite (err. rel. max, premiers <= 1000) | x* | signe de |F_haut|-|F_ON| en x*(1-1e-6), x*(1+1e-6) | premiers <= 1000 ou haut > ON | ou bas < ON | ou |paire| > |haut| |")
P("|---|---|---|---|---|---|---|---|---|")
P1000 = np.array([p for p in PRIMES if p <= 1000], dtype=float)
for n in (1, 10, 100, 300):
    t = Tz(n)
    for d in (0.1, 0.3):
        Fon, Fhi, Flo = Fraw(0.5, t, P1000), Fraw(0.5 + d, t, P1000), Fraw(0.5 - d, t, P1000)
        e1 = np.max(np.abs(np.abs(Fhi) / np.abs(Fon) - nrm(0.5, t) / nrm(0.5 + d, t) * P1000 ** d))
        e2 = np.max(np.abs(np.abs(Flo) / np.abs(Fon) - nrm(0.5, t) / nrm(0.5 - d, t) * P1000 ** (-d)) * P1000 ** d)
        xs = (nrm(0.5 + d, t) / nrm(0.5, t)) ** (1 / d)
        sg = [float(abs(Fraw(0.5 + d, t, xs * f)) - abs(Fraw(0.5, t, xs * f))) for f in (1 - 1e-6, 1 + 1e-6)]
        assert max(e1, e2) < 1e-10 and sg[0] < 0 < sg[1]
        pair = Fhi + Flo
        P(f"| {n} | {t:.4f} | {d} | {max(e1, e2):.1e} | {xs:.8f} | {'-' if sg[0] < 0 else '+'}, {'+' if sg[1] > 0 else '-'} | "
          f"{int(np.sum(np.abs(Fhi) > np.abs(Fon)))}/168 | {int(np.sum(np.abs(Flo) < np.abs(Fon)))}/168 | {int(np.sum(np.abs(pair) > np.abs(Fhi)))}/168 |")
check("identite d'amplitude et abscisse d'egalite (meme hauteur)", True, "verifiees de part et d'autre de x* pour n = 1, 10, 100, 300 et d = 0,1 ; 0,3")
P("")
P("Aux contacts (signes) : contacts PROPRES k = 0..20 : Re F = (-1)^k A, Im F = 0 (section 1). Aux contacts de la REFERENCE ON :")
P("")
P("| n | d | Im F_haut/|F_haut| aux contacts ON (constant) | surplus signe Re F_haut - Re F_ON, k = 1..6 | alterne |")
P("|---|---|---|---|---|")
for n in (1, 100):
    t = Tz(n)
    for d in (0.1, 0.3):
        cs = np.array([contact(0.5, t, k) for k in range(1, 21)])
        Fh, Fo = Fraw(0.5 + d, t, cs), Fraw(0.5, t, cs)
        im = np.abs(Fh.imag) / np.abs(Fh)
        sp = Fh.real - Fo.real
        a = bool(np.all(sp[:-1] * sp[1:] < 0))
        assert a and np.ptp(im) < 1e-9
        P(f"| {n} | {d} | {im[0]:.2e} | " + ", ".join(f"{v:+.3e}" for v in sp[:6]) + f" | {a} |")
P("")
P("Miroir haut du successeur (1/2 + d, T_{n+1}) contre le zero ENGAGE (1/2, T_n), hauteurs differentes : egalite des amplitudes en")
P("x** = (|rho_w|/|rho_e|)^(1/d) (compile : upper_member_exact_horizon). Premiers des raccords : p_min(n) = PRIMES[n] (raccord e -> l),")
P("p_min(n+1) = PRIMES[n+1] (raccord l -> second).")
P("")
P("| n | d | x** | signes en x**(1 -/+ 1e-6) | p_min(n) | p_min(n+1) | miroir haut > engage en p_min(n+1) ? | rapport en p_min(n+1) |")
P("|---|---|---|---|---|---|---|---|")
over = []
for n in (1, 10, 100, 1000):
    te, tw = Tz(n), Tz(n + 1)
    for d in (0.05, 0.1, 0.3):
        xx = (nrm(0.5 + d, tw) / nrm(0.5, te)) ** (1 / d)
        sg = [float(abs(Fraw(0.5 + d, tw, xx * f)) - abs(Fraw(0.5, te, xx * f))) for f in (1 - 1e-6, 1 + 1e-6)]
        assert sg[0] < 0 < sg[1]
        q = PRIMES[n + 1]
        r = q ** d * nrm(0.5, te) / nrm(0.5 + d, tw)
        over.append(r > 1)
        P(f"| {n} | {d} | {xx:.4f} | -, + | {PRIMES[n]} | {q} | {'oui' if r > 1 else 'non'} | {r:.4f} |")
check("miroir haut contre zero engage : egalite en x**, verifiee des deux cotes", True, f"depassement au raccord suivant dans {sum(over)}/{len(over)} cas (depend de d et de l'ecart de hauteur)")
P("")
P("Lecture : « depassement individuel ETABLI » = au-dela de x* (meme hauteur) ou de x** (zero engage), calcule et compile ; il a lieu en des premiers")
P("arbitrairement grands (horizontal_escape_at_prime, upper_member_exact_horizon). « depassement INTERDIT par un contrat demontre » : aucun theoreme")
P("du depot n'interdit a une Tour d'en depasser une autre ; la captivite au raccord qui quitte le membre bas est FAUSSE par calcul dans le cas bas.")
P("")

# ============================================================== 5. somme collective signee
P("## 5. Somme collective signee, avec compensations (LISSE : objet de followingSum et de CollectiveBudget)")
P("")
P("followingSum(H, x) = sum sur TOUS les indices |Im| > H (conjugues inclus, multiplicite m) de -m x^rho/(rho(rho+1)). Ici m = 1, tronque aux N premiers zeros publies.")
P("Divise par sqrt(x) : couple (rho, conj rho) -> -2 Re(e^{(rho-1/2)u}/(rho(rho+1))), u = log x. La somme complexe est reelle (paires conjuguees).")
P("Configuration hypothetique : le zero ON de hauteur Tp est remplace par la paire (1/2 - d, Tp), (1/2 + d, Tp) ; effet = difference avec la reference.")
P("")
NPTS = 200001
U0, U1 = math.log(2.0), math.log(1e10)
u = np.linspace(U0, U1, NPTS)
XH = [1e4, 1e7, 1e10]
MASK = {X: u <= math.log(X) + 1e-12 for X in XH}
rho_all = 0.5 + 1j * T5000
w_all = 1.0 / (rho_all * (rho_all + 1))
amp_all, ph_all = 2 * np.abs(w_all), -np.angle(w_all)      # -2 Re(w e^{iTu}) = -amp cos(Tu - ph)
CUM = {}
PRE = {}
acc = np.zeros(NPTS)
CH = 20
for a in range(0, 5000, CH):
    b_ = min(a + CH, 5000)
    for (lo, hi) in [(a, b_)]:
        blk = -amp_all[lo:hi, None] * np.cos(np.outer(T5000[lo:hi], u) - ph_all[lo:hi, None])
        cs = np.cumsum(blk, axis=0)
        for j in (1, 10, 100):
            if lo < j <= hi:
                PRE[j] = acc + cs[j - 1 - lo]
        for N in (300, 1000, 5000):
            if lo < N <= hi:
                CUM[N] = acc + cs[N - 1 - lo]
        acc = acc + cs[-1]
del blk, cs


def tsm(b, t, uu=u):
    rho = complex(b, t)
    w = 1 / (rho * (rho + 1))
    return -2 * (w * np.exp((rho - 0.5) * uu)).real


def Fsum(j, N):
    return CUM[N] - PRE[j]


def delta(d, tp):
    return tsm(0.5 - d, tp) + tsm(0.5 + d, tp) - tsm(0.5, tp)


def mx(f, X): return float(np.max(np.abs(f[MASK[X]])))
def rms(f, X): return float(np.sqrt(np.mean(f[MASK[X]] ** 2)))


P(f"Grille : {NPTS} points en u de log 2 a log 1e10 ({2*math.pi/T5000[-1]/((U1-U0)/(NPTS-1)):.1f} points par periode de T_5000).")
P("")
P("### 5a. Reglage de base : zero engage n = 10 (H = T_10), paire a Tp = T_11, d = 0,1, N = 5000")
P("")
P("| horizon X | REF max |S|/sqrt x | REF rms | OFF max | OFF rms | max |effet de la paire| | enveloppe du membre haut 2 X^d/|rho(rho+1)| |")
P("|---|---|---|---|---|---|---|")
F0 = Fsum(10, 5000)
D0 = delta(0.1, Tz(11))
for X in XH:
    env = 2 * X ** 0.1 / abs(complex(0.6, Tz(11)) * complex(1.6, Tz(11)))
    P(f"| 1e{int(round(math.log10(X)))} | {mx(F0, X):.5f} | {rms(F0, X):.5f} | {mx(F0 + D0, X):.5f} | {rms(F0 + D0, X):.5f} | {mx(D0, X):.5f} | {env:.5f} |")
P("")
P("### 5b. Ecart a 1/2 (n = 10, Tp = T_11, N = 5000)")
P("")
P("| d | X=1e7 : OFF max | max |effet| | X=1e10 : OFF max | max |effet| | part de la grille (en u) ou |S_OFF|/sqrt x > max REF observe | premier x >= 1e3 ou c'est le cas |")
P("|---|---|---|---|---|---|---|")
refmax = mx(F0, 1e10)
for d in (0.02, 0.05, 0.1, 0.3):
    D = delta(d, Tz(11))
    exm = np.abs(F0 + D) > refmax
    ex = np.nonzero(exm & (u >= math.log(1e3)))[0]
    fx = f"{math.exp(u[ex[0]]):.4g}" if len(ex) else "aucun sur la grille"
    P(f"| {d} | {mx(F0 + D, 1e7):.5f} | {mx(D, 1e7):.5f} | {mx(F0 + D, 1e10):.5f} | {mx(D, 1e10):.5f} | {100*np.mean(exm):.3f} % | {fx} |")
P("")
P("(Le maximum de la reference est atteint pres de x = 5 ; un depassement a cet endroit est un deplacement du meme pic, pas une croissance.)")
P("")
P("### 5c. Hauteur de la paire, coupure fixe (H = T_10, d = 0,1, N = 5000)")
P("")
P("| Tp | X=1e7 : max |effet| | OFF max | X=1e10 : max |effet| | OFF max | REF max (1e10) |")
P("|---|---|---|---|---|---|")
for m in (11, 20, 100, 1000):
    D = delta(0.1, Tz(m))
    P(f"| T_{m} = {Tz(m):.3f} | {mx(D, 1e7):.6f} | {mx(F0 + D, 1e7):.5f} | {mx(D, 1e10):.6f} | {mx(F0 + D, 1e10):.5f} | {refmax:.5f} |")
P("")
P("### 5d. Hauteur de coupure (paire au successeur immediat, d = 0,1, N = 5000)")
P("")
P("| zero engage n | H = T_n | X=1e7 : REF max | OFF max | X=1e10 : REF max | OFF max | effet/REF (1e10) |")
P("|---|---|---|---|---|---|---|")
for j in (1, 10, 100):
    F = Fsum(j, 5000); D = delta(0.1, Tz(j + 1))
    P(f"| {j} | {Tz(j):.3f} | {mx(F, 1e7):.5f} | {mx(F + D, 1e7):.5f} | {mx(F, 1e10):.5f} | {mx(F + D, 1e10):.5f} | {mx(D, 1e10)/mx(F, 1e10):.3f} |")
P("")
P("### 5e. Nombre de termes retenus et queue (n = 10)")
P("")
P("| N | T_N | REF max (1e7) | REF max (1e10) | max |S_N - S_5000| (1e10) | majorant de la queue SI elle est en ligne : sum_{n>N} 2/|rho(rho+1)| ~ (log(T_N/2pi)+1)/(pi T_N) |")
P("|---|---|---|---|---|---|")
for N in (300, 1000, 5000):
    F = Fsum(10, N)
    tl = (math.log(Tz(N) / (2 * math.pi)) + 1) / (math.pi * Tz(N))
    P(f"| {N} | {Tz(N):.2f} | {mx(F, 1e7):.5f} | {mx(F, 1e10):.5f} | {mx(F - F0, 1e10):.2e} | {tl:.2e} |")
bud = float(np.sum(amp_all[10:]))
P("")
P(f"Somme des modules des 4990 termes retenus au-dessus de T_10 (budget d'amplitude tronque) : {bud:.5f} ; max observe de la somme signee : {refmax:.5f}.")
P("La queue au-dela du 5000e zero n'est PAS certifiee : le majorant ci-dessus suppose ses zeros en ligne et la densite asymptotique ; ni l'un ni l'autre n'est compile.")
P("")
P("### 5f. Resolution et precision (n = 10, N = 5000)")
P("")
P("| pas de grille (points par periode de T_5000) | REF max (1e7) | REF max (1e10) | OFF d=0,1 max (1e10) |")
P("|---|---|---|---|")
for st in (1, 2, 4, 8):
    sel = np.arange(0, NPTS, st)
    f1 = np.abs(F0[sel]); f2 = np.abs((F0 + D0)[sel]); m7 = MASK[1e7][sel]
    P(f"| {2*math.pi/T5000[-1]/((U1-U0)/(NPTS-1))/st:.1f} | {f1[m7].max():.5f} | {f1.max():.5f} | {f2.max():.5f} |")
mp.mp.dps = 30
idx = np.linspace(0, NPTS - 1, 12).astype(int)
mxd = mxi = 0.0
for i in idx:
    ui = mp.mpf(float(u[i]))
    sv = mp.mpc(0)
    for t in T5000[10:1000]:
        for sgn in (1, -1):
            rho = mp.mpc(0.5, sgn * float(t))
            sv += -mp.exp((rho - mp.mpf(1) / 2) * ui) / (rho * (rho + 1))
    fl = float(CUM[1000][i] - PRE[10][i])
    mxd = max(mxd, abs(float(sv.real) - fl)); mxi = max(mxi, abs(float(sv.imag)))
check("precision : somme complexe (rho et conj rho explicites, mpmath 30 chiffres, N = 1000) contre flottant 64 bits", mxd < 1e-10 and mxi < 1e-20,
      f"12 abscisses : |ecart| max {mxd:.1e} ; |partie imaginaire| max {mxi:.1e}")
P("")
P("Lecture de la section 5 :")
P("- OBSERVATION FINIE : sur [2, 1e10], la somme signee de reference reste dans une plage ; l'effet de la paire a la forme d'un terme d'enveloppe")
P("  2 x^d/|rho(rho+1)| (membre haut) ; il est petit devant la reference quand d est petit ou la paire haute, et l'ordre s'inverse quand l'horizon grandit.")
P("- RESULTAT ASYMPTOTIQUE DEMONTRE (compile) : un seul suivant hors ligne refute toute borne C sqrt(x) de la somme (offLine_following_refutes_collectiveBudget),")
P("  par unicite spectrale ; ce theoreme nie le budget dans le cas bas, il ne fournit pas le budget.")
P("- ERREUR NUMERIQUE : flottant contre 30 chiffres ci-dessus ; resolution : le maximum change peu d'un pas a l'autre (tableau 5f) ; troncature : tableau 5e.")
P("- Aucune compensation n'est EXCLUE sur une fenetre finie par ces mesures ; aucune « croissance sans plafond » n'est lue sur la grille.")
P("")

# ============================================================== 6. lien avec les premiers
P("## 6. Lien avec les premiers aux raccords canoniques (mesures qui LISENT les poids exacts)")
P("")
XMAX = 10 ** 7
ev, lw = [], []
for p in PR[PR <= int(XMAX ** .5) + 1]:
    q = int(p) * int(p)
    while q <= XMAX:
        ev.append(q); lw.append(math.log(p)); q *= int(p)
EV = np.concatenate([PR.astype(np.float64), np.array(ev, dtype=np.float64)])
LW = np.concatenate([np.log(PR.astype(np.float64)), np.array(lw)])
o = np.argsort(EV); EV, LW = EV[o], LW[o]
c0, c1 = np.cumsum(LW), np.cumsum(LW * EV)
c_m1 = float(mp.diff(mp.zeta, -1) / mp.zeta(-1))


def A_smooth(x):
    """reste LISSE exact : sum_{n<x} L(n)(1-n/x) - fond (meme objet que smoothedRemainder)"""
    i = int(np.searchsorted(EV, x, side="left"))
    sm = (c0[i - 1] - c1[i - 1] / x) if i > 0 else 0.0
    bg = x / 2 - math.log(2 * math.pi) + c_m1 / x
    for k in range(1, 40):
        bg -= x ** (-2.0 * k) / (2 * k * (2 * k - 1))
    return sm - bg


def A_raw(x):
    """reste BRUT exact : psi_0(x) - x + log 2pi + (1/2) log(1 - x^-2), demi-saut en x"""
    i = int(np.searchsorted(EV, x, side="left"))
    ps = c0[i - 1] if i > 0 else 0.0
    j = int(np.searchsorted(EV, x, side="right"))
    if j > i: ps += 0.5 * (c0[j - 1] - (c0[i - 1] if i > 0 else 0.0))
    return ps - x + math.log(2 * math.pi) + 0.5 * math.log(1 - x ** -2.0)


def rec_smooth(x, N):
    rho = rho_all[:N]
    return float(-2 * np.sum((np.exp(rho * math.log(x)) / (rho * (rho + 1))).real))


def rec_raw(x, N):
    rho = rho_all[:N]
    return float(-2 * np.sum((np.exp(rho * math.log(x)) / rho).real))


P("Objet : reste LISSE A(x) = sum_{n<x} L(n)(1-n/x) - fond, calcule depuis les premiers seuls (poids exacts) ; reconstruction = -2 sum_{n<=N} Re x^rho/(rho(rho+1)).")
P("Colonnes divisees par sqrt(M). M = premier partage du passage quittant le zero d'indice n (M = PRIMES[n]). Effet = paire hypothetique (d = 0,1) a la hauteur du zero n+1.")
P("")
P("| n | M | A(M)/sqrt M (premiers) | residu N=300 | residu N=1000 | residu N=5000 | effet de la paire en M | effet/residu(5000) | BRUT : residu N=5000 de psi_0 - x |")
P("|---|---|---|---|---|---|---|---|---|")
res_s, res_r = [], []
for n in (1, 2, 3, 10, 11, 12, 100, 101, 102, 1000):
    M = float(PRIMES[n]); sq = math.sqrt(M)
    A = A_smooth(M)
    rs = [(A - rec_smooth(M, N)) / sq for N in (300, 1000, 5000)]
    eff = float(tsm(0.4, Tz(n + 1), math.log(M)) + tsm(0.6, Tz(n + 1), math.log(M)) - tsm(0.5, Tz(n + 1), math.log(M)))
    rr = (A_raw(M) - rec_raw(M, 5000)) / sq
    res_s.append(abs(rs[2])); res_r.append(abs(rr))
    P(f"| {n} | {int(M)} | {A/sq:+.6f} | {rs[0]:+.2e} | {rs[1]:+.2e} | {rs[2]:+.2e} | {eff:+.2e} | {abs(eff)/max(abs(rs[2]),1e-300):.1f} | {rr:+.2e} |")
check("reconstruction LISSE aux raccords (N = 5000)", max(res_s) < 2e-3, f"|residu|/sqrt M max {max(res_s):.1e} ; BRUT max {max(res_r):.1e} (convergence conditionnelle, autre objet)")
P("")
P("Meme lecture loin des raccords (x grands) :")
P("")
P("| x | A(x)/sqrt x | residu N=5000 | effet paire d=0,1 a T_11 | effet paire d=0,3 a T_11 |")
P("|---|---|---|---|---|")
for x in (1e3 + 0.5, 1e5 + 0.5, 1e7 - 0.5):
    A = A_smooth(x); sq = math.sqrt(x); ux = math.log(x)
    e1 = float(tsm(0.4, Tz(11), ux) + tsm(0.6, Tz(11), ux) - tsm(0.5, Tz(11), ux))
    e3 = float(tsm(0.2, Tz(11), ux) + tsm(0.8, Tz(11), ux) - tsm(0.5, Tz(11), ux))
    P(f"| {x:.1f} | {A/sq:+.6f} | {(A - rec_smooth(x, 5000))/sq:+.2e} | {e1:+.2e} | {e3:+.2e} |")
P("")
P("Lecture de la section 6 : le reste lisse exact des premiers est reconstruit par les zeros publies a la troncature pres ; une paire hypothetique")
P("deplacerait la reconstruction d'une quantite superieure au residu des que la colonne effet/residu depasse 1 : sur la plage calculee, le spectre publie")
P("(en ligne) est compatible avec les premiers et la variante ne l'est pas A CETTE HAUTEUR et pour CE d. C'est une verification numerique de zeros deja")
P("connus en ligne (littérature), sur une plage finie ; elle ne porte pas sur un zero non calcule et ne donne aucune borne universelle.")
P("")

# ============================================================== 7. tableau
P("## 7. Tableau : affirmation / definition / resultat mesure / theoreme / limite")
P("")
P("| Affirmation | Definition (objet) | Resultat mesure | Theoreme compile | Limite |")
P("|---|---|---|---|---|")
P("| E118 : l'amplitude OFF depasse a chaque etage | BRUT, individuel, contacts propres | A_0,5(0)=0,074649949 ; A_0,5(9)=0,202954660 ; A_0,6(0)=0,075421923 ; A_0,6(9)=0,250461521 ; depasse des k = 0 | amplitude_ratio_sameHeight, zeroTerm_norm | fonction de (b, T) seuls ; abscisses differentes par courbe ; ne lit aucun poids |")
P("| E118 : « energie signee » | Re(x^rho/rho) au contact | (-1)^k A(k) ; surplus signe alterne | zeroTerm_re_at_contact (nouveau) | pas une energie positive ; seul le surplus d'amplitude est positif |")
P("| E163b : demi-somme = cercle x cosh(du) | BRUT / sqrt x, normalisation propre, paire | ecart 1,5e-4 ; 6,9e-5 ; 4,9e-5 (d = 0,1) ; non nul des u = 0 | mirror_pair_normSq, mirror_pair_no_internal_compensation (nouveaux) | cosh exact sans les 1/rho seulement ; paire isolee |")
P("| E172 : raccord premier -> second renverse | BRUT, rapport d'energie au premier partage | 1,7306 ; 2,9950 ; 26,8661 (avant correction 1,7292 ; 2,9900 ; 26,7321) | sameHeight_local_budget_refuted, second_zero_window | fonction de (b, T) et du premier partage ; vrai aussi dans le monde temoin |")
P("| Depassement individuel du miroir haut | BRUT, abscisse commune | egalite en x*, x**, verifiee des deux cotes | upper_member_exact_horizon, horizontal_escape_at_prime | etabli, non interdit : aucun contrat demontre ne l'exclut |")
P("| Compensation collective exclue ? | LISSE, somme signee de tous les suivants | plage finie observee ; effet de la paire selon d, Tp, H, N, X (section 5) | offLine_following_refutes_collectiveBudget (asymptotique) | le theoreme nie le budget dans le cas bas ; le budget n'est derive nulle part ; queue non certifiee |")
P("| Les premiers contredisent la paire ? | LISSE, reste exact des premiers contre spectre | residu/sqrt M <= 4,3e-5 aux raccords (N = 5000) ; effet/residu de 45 (n = 1) a 0,2 (n = 1000) | remainder_eq_preceding_add_following (identite) | verification de zeros connus sur plage finie ; identite, pas une borne |")
P("")
P(f"{NCHK[0]} controles executes, tous PASS. Duree {time.time() - t0:.0f} s.")

open(os.path.join(HERE, "e173_off_surplus_audit_output.md"), "w").write("\n".join(out) + "\n")
print("\n".join(out))
