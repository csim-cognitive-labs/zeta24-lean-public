"""E172 : premier OFF contre second OFF sur des fenetres de W = 4, 6, 12 zeros consecutifs (numerique, hors Lean).

Hypothese testee, non presupposee : « le PREMIER zero OFF est transparent ; SEUL le SECOND le trahit ».
Conventions reprises de e153/e164 : reste lisse A(x) = sum_{n<x} w(n)(1-n/x) - fond ; spectre -sum m x^rho/(rho(rho+1))
(conjugues inclus) ; zeros publies d'Odlyzko (300 premiers) ; monde temoin zeta(s-d)zeta(s+d), poids L(n)(n^d+n^-d).
Tout est divise par sqrt(x) : terme (beta,T) -> -2 a e^{(beta-1/2)u} cos(T u - phi), u = log x, a = 1/|rho(rho+1)|.
Fenetre : zero a (indice j0), e (j0+1), positions 3 et 4 = indices j0+2, j0+3 (1-based).
Mondes : REEL, OFF (paire (b,1-b) a la hauteur du n°3), P (premier seul, T3), S (second seul, T4), S3 (second seul, T3), J (jumeaux ON a la hauteur n°3).
"""
import math, os, time
import numpy as np
import mpmath as mp

t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e172_second_off_zero_window.txt")
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")) if l.strip()])
NZ = len(T)
XMAX = 10 ** 7
DELTA = 0.1
mp.mp.dps = 30
out = []
P = out.append
J0S = [1, 10, 50, 100, 200]
WS = [4, 6, 12]
BETAS = [0.45, 0.4, 0.2]
XS = [10 ** 3, 10 ** 5, 10 ** 7]
WORLDS = ["REEL", "OFF", "P", "S", "S3", "J"]

# ---------- arithmetique exacte ----------
s = np.ones(XMAX + 1, dtype=bool); s[:2] = False
for i in range(2, int(XMAX ** .5) + 1):
    if s[i]: s[i * i::i] = False
PR = np.nonzero(s)[0]
del s
ev, lw = [], []
for p in PR[PR <= int(XMAX ** .5) + 1]:
    q = int(p) * int(p)
    while q <= XMAX:
        ev.append(q); lw.append(math.log(p)); q *= int(p)
EV = np.concatenate([PR.astype(np.float64), np.array(ev, dtype=np.float64)])
LW = np.concatenate([np.log(PR.astype(np.float64)), np.array(lw)])
o = np.argsort(EV); EV, LW = EV[o], LW[o]
PRIMES = [int(p) for p in PR[:400]]


def make_smoothed(w):
    c0, c1 = np.cumsum(w), np.cumsum(w * EV)

    def S(x):
        i = np.searchsorted(EV, x, side="left")
        a = np.where(i > 0, c0[np.maximum(i - 1, 0)], 0.0)
        b = np.where(i > 0, c1[np.maximum(i - 1, 0)], 0.0)
        return a - b / x
    return S


def nld(z):
    return mp.diff(mp.zeta, z) / mp.zeta(z)


c_m1 = float(nld(-1))


def bg_Z(x):
    v = x / 2 - math.log(2 * math.pi) + c_m1 / x
    for k in range(1, 40):
        v = v - x ** (-2.0 * k) / (2 * k * (2 * k - 1))
    return v


def world_W(d):
    W = LW * (EV ** d + EV ** (-d))
    S = make_smoothed(W)
    c0 = float(-(nld(d) + nld(-d)))
    cm1 = float(nld(-1 - d) + nld(-1 + d))

    def bg(x):
        v = x ** (1 + d) / ((1 + d) * (2 + d)) + x ** (1 - d) / ((1 - d) * (2 - d)) + c0 + cm1 / x
        for k in range(1, 40):
            for t in (-2 * k + d, -2 * k - d):
                v = v - x ** t / (t * (t + 1))
        return v
    return S, bg


# grille logarithmique : 58 points par periode de la plus rapide Tour (T_300)
NPTS = 60001
U0, U1 = math.log(2.0) + 1e-7, math.log(XMAX - 1)
u = np.linspace(U0, U1, NPTS)
x = np.exp(u)
sx = np.sqrt(x)
MASK = {X: u <= math.log(X) for X in XS}


def term(b, t, uu=u):
    """contribution normalisee par sqrt(x) du couple (rho, conj) : -2 Re(x^{rho-1/2}/(rho(rho+1)))"""
    a = 1.0 / (math.sqrt(b * b + t * t) * math.sqrt((b + 1) ** 2 + t * t))
    ph = math.atan2(t, b) + math.atan2(t, b + 1)
    return -2 * a * np.exp((b - 0.5) * uu) * np.cos(t * uu - ph)


def spectrum(zs):
    acc = np.zeros_like(u)
    for (b, t) in zs:
        acc += term(b, t)
    return acc


def rms(f, X):
    return float(np.sqrt(np.mean(f[MASK[X]] ** 2)))


def amp(f, X, tt):
    m = MASK[X]
    c = 2 * np.mean(f[m] * np.cos(tt * u[m]))
    sn = 2 * np.mean(f[m] * np.sin(tt * u[m]))
    return math.hypot(c, sn)


P("# E172 : premier OFF contre second OFF, fenetres de 4, 6, 12 zeros (sortie de `e172_second_off_zero_window.py`)")
P("")
P("Conventions : reste lisse A(x) = sum_{n<x} w(n)(1-n/x) - fond (e153/e164), spectre -2 Re x^rho/(rho(rho+1)) sur 300 zeros publies (+ conjugues),")
P(f"tout /sqrt(x), grille {NPTS} points en u = log x de log 2 a log(1e7) ({2*math.pi/T[-1]/((U1-U0)/(NPTS-1)):.0f} pts par periode de T_300).")
P("Fenetre : a = zero j0, e = zero j0+1, positions 3, 4 = zeros j0+2, j0+3 (1-based). Mondes : REEL, OFF (paire (b,1-b) a la hauteur du n°3),")
P("P (premier seul : (b, T3) ; position 4 reelle), S (second seul : (1-b, T4) ; position 3 reelle), S3 (second seul a la MEME hauteur que P : (1-b, T3) en position 3 ; position 4 reelle), J (jumeaux ON (1/2,T3)x2).")
P("")


def Tz(j):          # hauteur du zero d'indice j (1-based)
    return float(T[j - 1])


def zlist(j0, W, world, b):
    """liste (beta, T) des W positions de la fenetre dans le monde donne"""
    zs = [(0.5, Tz(j0 + i)) for i in range(W)]
    T3, T4 = Tz(j0 + 2), Tz(j0 + 3)
    if world == "OFF":
        zs[2], zs[3] = (b, T3), (1 - b, T3)
    elif world == "P":
        zs[2] = (b, T3)
    elif world == "S":
        zs[3] = (1 - b, T4)
    elif world == "S3":          # second seul A LA MEME HAUTEUR que P : (1-b, T3) en position 3
        zs[2] = (1 - b, T3)
    elif world == "J":
        zs[2], zs[3] = (0.5, T3), (0.5, T3)
    return zs


def theta(b, t):
    return math.atan2(t, b)


def contact(b, t, k):
    return math.exp((k * math.pi + theta(b, t)) / t)


def Pi(b, t, q):
    return (t * math.log(q) - theta(b, t)) / math.pi


# =====================================================================  M1
P("## M1. Contacts, sens, entrelacement (fonctions de (beta, T) seuls)")
P("")
P("Contact C_k : T log x - arctan(T/b) = k pi. Facteur radial r = C_k(b,T)/C_k(1/2,T) = exp((arctan(T/b) - arctan 2T)/T) (independant de k).")
P("Derivee en u = log x de Im(x^rho/rho) au contact = (-1)^k T x^b/|rho| (en x : meme expression fois 1/x > 0) : meme signe pour tout b. Derive radiale du module /sqrt(x) : e^{(b-1/2)u}/|rho| : signe de (b - 1/2).")
P("Entrelacement avec e (ON, hauteur T_e < T3) : C_k(z)/C_k(e), k = 1..8 ; pour la paire de meme hauteur : C_k(2nd)/C_k(1er) = exp((th2 - th1)/T), constant.")
P("")
P("| j0 | b | objet | T | r=C/Cligne | dlogx vs ligne | sgn d/dlogx Im k=1..4 | sens derive module | #k (de 8) C_k>C_k(e) | C_k/C_k(e) min..max |")
P("|---|---|---|---|---|---|---|---|---|---|")
m1 = {}
for j0 in J0S:
    Te = Tz(j0 + 1); T3 = Tz(j0 + 2); T4 = Tz(j0 + 3)
    for b in BETAS:
        objs = [("ON n°3 reel", 0.5, T3), ("ON n°4 reel", 0.5, T4), ("1er OFF (b)", b, T3),
                ("2nd OFF (1-b)", 1 - b, T3), ("J jumeau ON", 0.5, T3)]
        for name, bb, tt in objs:
            r = math.exp((theta(bb, tt) - theta(0.5, tt)) / tt)
            dl = (theta(bb, tt) - theta(0.5, tt)) / tt
            sg = "".join("+" if ((-1) ** k) * tt > 0 else "-" for k in range(1, 5))
            drift = "constant" if abs(bb - 0.5) < 1e-12 else ("decroissant" if bb < 0.5 else "croissant")
            rat = [contact(bb, tt, k) / contact(0.5, Te, k) for k in range(1, 9)]
            nb = sum(1 for v in rat if v > 1)
            P(f"| {j0} | {b} | {name} | {tt:.3f} | {r:.5f} | {dl:+.2e} | {sg} | {drift} | {nb} | {min(rat):.4f}..{max(rat):.4f} |")
            m1[(j0, b, name)] = (r, dl, sg, drift, nb, min(rat), max(rat))
        c2 = math.exp((theta(1 - b, T3) - theta(b, T3)) / T3)
        P(f"| {j0} | {b} | 2nd/1er meme k | {T3:.3f} | C_k(2nd)/C_k(1er) = {c2:.5f} (constant en k, decalage log x = {(theta(1-b,T3)-theta(b,T3))/T3:+.2e}) | | | | | |")
        m1[(j0, b, "pair")] = c2
P("")
P("Dependance en W (M1) : aucune PAR CONSTRUCTION ; M1 ne lit que (b, T) du zero et du predecesseur e.")
P("")

# =====================================================================  M2
P("## M2. Raccords successifs : rapport d'energie M^{b_l-b_e} |rho_e|/|rho_l| au premier partage M = p_min(depart) = Occ(arrivee) = p_{n+1} (n = indice global du zero de depart)")
P("")
P("Passages : e->3, 3->4, 4->5, 5->6 (5->6 si W>=6 ; pour W=4 le passage 4->5 sort de la fenetre, marque *). Valeurs > 1 en gras-etoile (^).")
P("")


def passage_ratios(j0, W, world, b, npass=4):
    zs = zlist(j0, W, world, b)
    res = []
    for i in range(1, 1 + npass):       # passage de la position (i+1) vers (i+2) en 1-based : i=1 : e->3
        if i + 1 >= len(zs):
            # position au-dela de la fenetre : zero reel
            z_e = zs[i] if i < len(zs) else (0.5, Tz(j0 + i))
            z_l = (0.5, Tz(j0 + i + 1))
        else:
            z_e, z_l = zs[i], zs[i + 1]
        n = j0 + i        # indice global du zero de depart (position i+1 -> indice j0+i)
        M = PRIMES[n]     # premier partage = p_min(depart) = Occ(arrivee) = p_{n+1} (corrige : etait Occ(depart) = p_n)
        be, te = z_e; bl, tl = z_l
        ratio = M ** (bl - be) * math.hypot(be, te) / math.hypot(bl, tl)
        res.append(ratio)
    return res


P("| j0 | b | monde | e->3 (M=p_{j0+2}) | 3->4 | 4->5 | 5->6 |")
P("|---|---|---|---|---|---|---|")
m2 = {}
for j0 in J0S:
    for b in BETAS:
        for w in WORLDS:
            rs = passage_ratios(j0, 12, w, b)
            m2[(j0, b, w)] = rs
            P(f"| {j0} | {b} | {w} | " + " | ".join(f"{v:.4f}{'^' if v > 1 else ''}" for v in rs) + " |")
P("")
P("Dependance en W : nombre de passages de la fenetre (e->3 ... jusqu'a la position W) dont le rapport est > 1, par monde (somme sur j0, b) ; fenetre de W zeros = W-2 passages e->3 .. (W-1)->W.")
P("")
P("| W | monde | passages comptes | rapports > 1 | produit median des rapports (e->W) |")
P("|---|---|---|---|---|")
m2w = {}
for W in WS:
    for w in WORLDS:
        cnt = tot = 0
        prods = []
        for j0 in J0S:
            for b in BETAS:
                zs = zlist(j0, W, w, b)
                pr = 1.0
                for i in range(1, W - 1):
                    be, te = zs[i]; bl, tl = zs[i + 1]
                    M = PRIMES[j0 + i]
                    r = M ** (bl - be) * math.hypot(be, te) / math.hypot(bl, tl)
                    cnt += r > 1; tot += 1; pr *= r
                prods.append(pr)
        m2w[(W, w)] = (cnt, tot, float(np.median(prods)))
        P(f"| {W} | {w} | {tot} | {cnt} | {np.median(prods):.4f} |")
P("")

# =====================================================================  M4
P("## M4. Registre a deux pas : Pi(b,T,q) = (T log q - arctan(T/b))/pi, q = premier partage du passage")
P("")
P("dPi(passage) = Pi_l(q) - Pi_e(q). Ecart a J = valeur du monde - valeur de J (jumeaux ON), meme passage, memes q.")
P("")
P("| j0 | b | monde | dPi e->3 | dPi 3->4 | dPi 4->5 | dPi 5->6 | e->3->4 | 4->5->6 | ecart J : e->3 | 3->4 | 4->5 | 5->6 | e->3->4 | 4->5->6 |")
P("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")


def dpis(j0, world, b):
    zs = zlist(j0, 12, world, b)
    res = []
    for i in range(1, 5):
        be, te = zs[i]; bl, tl = zs[i + 1]
        q = PRIMES[j0 + i]
        res.append(Pi(bl, tl, q) - Pi(be, te, q))
    return res


m4 = {}
for j0 in J0S:
    for b in BETAS:
        dJ = dpis(j0, "J", b)
        for w in WORLDS:
            d = dpis(j0, w, b)
            s1, s2 = d[0] + d[1], d[2] + d[3]
            gap = [d[i] - dJ[i] for i in range(4)]
            g1, g2 = s1 - (dJ[0] + dJ[1]), s2 - (dJ[2] + dJ[3])
            m4[(j0, b, w)] = (d, s1, s2, gap, g1, g2)
            P(f"| {j0} | {b} | {w} | " + " | ".join(f"{v:+.4f}" for v in d) + f" | {s1:+.4f} | {s2:+.4f} | "
              + " | ".join(f"{v:+.4f}" for v in gap) + f" | {g1:+.4f} | {g2:+.4f} |")
P("")
P("Dependance en W (M4) : e->3->4 existe pour W>=4 ; 4->5->6 pour W>=6 ; pour W=4 les passages 4->5, 5->6 sortent de la fenetre (positions reelles).")
P("")

# =====================================================================  M3
P("## M3. Cote premiers : residu R = (A(x) - spectre des 300 premiers zeros) / sqrt(x), norme L2 en log x")
P("")
S_Z = make_smoothed(LW)
A_Z = (S_Z(x) - bg_Z(x)) / sx
BASE_Z = spectrum([(0.5, float(t)) for t in T])
R_real = A_Z - BASE_Z
P("Le residu du monde variante = R_reel + (termes reels des positions 3,4) - (termes de la variante) : seul le contenu des positions 3 et 4 est modifie,")
P("donc l'independance de M3 a W est CONSTRUITE (les autres zeros de la fenetre sont inchanges) ; elle ne teste pas l'effet collectif d'une fenetre plus longue.")
P("M3 LIT les poids exacts L(n) (A est calcule depuis les premiers) ; le spectre modifie n'est pas certifie comme spectre d'une identite arithmetique exacte :")
P("l'ecart mesure une perturbation sur grille finie, il ne demontre pas l'impossibilite d'une compensation par la queue (zeros au-dela du 300e).")
P("")
P("Niveau de base (monde REEL, troncature a 300 zeros) rms(R_reel) : " + ", ".join(f"X=1e{int(round(math.log10(X)))} : {rms(R_real, X):.4e}" for X in XS))
P("rms(A/sqrt x) pour echelle : " + ", ".join(f"X=1e{int(round(math.log10(X)))} : {rms(A_Z, X):.4e}" for X in XS))
P("")


def window_terms(j0, world, b):
    T3, T4 = Tz(j0 + 2), Tz(j0 + 3)
    real = [(0.5, T3), (0.5, T4)]
    zs = zlist(j0, 4, world, b)
    new = [zs[2], zs[3]]
    first = term(*real[0]) - term(*new[0])
    second = term(*real[1]) - term(*new[1])
    return first, second


m3 = {}
P("| j0 | b | monde | " + " | ".join(f"rms R X=1e{int(round(math.log10(X)))} | rms(R-R_reel)/rms(R_reel) X=1e{int(round(math.log10(X)))}" for X in XS) + " |")
P("|---|---|---|" + "---|---|" * len(XS))
for j0 in J0S:
    for b in BETAS:
        for w in WORLDS:
            f1, f2 = window_terms(j0, w, b)
            Rv = R_real + f1 + f2
            row = []
            for X in XS:
                nr = rms(Rv, X)
                dr = rms(f1 + f2, X) / rms(R_real, X)
                m3[(j0, b, w, X)] = (nr, dr)
                row += [f"{nr:.3e}", f"{dr:.3f}"]
            P(f"| {j0} | {b} | {w} | " + " | ".join(row) + " |")
P("")

P("### M3 bis : projection du residu sur la frequence de la paire, contribution du premier et du second")
P("Amplitude = sqrt(c^2+s^2), c,s = 2 moyenne_u[f cos/sin(T u)] sur u in [log 2, log X], f = contribution/ residu divise par sqrt(x).")
P("1er = terme reel n°3 - terme de la variante en position 3 ; 2nd = idem position 4. Frequences : T3 (hauteur du n°3) et T4. 'base' = |R_reel| projete (bruit de troncature).")
P("")
P("| j0 | b | monde | X | base@T3 | R_var@T3 | 1er@T3 | 2nd@T3 | base@T4 | R_var@T4 | 1er@T4 | 2nd@T4 |")
P("|---|---|---|---|---|---|---|---|---|---|---|---|")
m3p = {}
for j0 in J0S:
    T3, T4 = Tz(j0 + 2), Tz(j0 + 3)
    for b in BETAS:
        for w in ["OFF", "P", "S", "S3", "J"]:
            f1, f2 = window_terms(j0, w, b)
            Rv = R_real + f1 + f2
            for X in [10 ** 5, 10 ** 7]:
                vals = []
                for tt in (T3, T4):
                    vals += [amp(R_real, X, tt), amp(Rv, X, tt), amp(f1, X, tt), amp(f2, X, tt)]
                m3p[(j0, b, w, X)] = vals
                P(f"| {j0} | {b} | {w} | 1e{int(round(math.log10(X)))} | " + " | ".join(f"{v:.3e}" for v in vals) + " |")
P("")

# ---- monde temoin
P("### M3 temoin : monde zeta(s-d)zeta(s+d), d = 0,1 ; poids L(n)(n^d+n^-d) ; zeros (1/2 -+ d) + iT_n (verite = paires OFF)")
P("Fenetre temoin : positions 3,4 = la paire (1/2-d, 1/2+d) a la hauteur T_{j0+2} (le 1er = bas, le 2nd = haut). Variantes : P = 1er remplace par ON (1/2),")
P("S = 2nd remplace par ON, J = les deux ON (le 'tout ON' de la fenetre, fausse), TOUT-ON = les 300 paires remplacees par un zero ON.")
P("")
S_W, bg_W = world_W(DELTA)
A_W = (S_W(x) - bg_W(x)) / sx
zs_W = []
for t in T:
    zs_W += [(0.5 - DELTA, float(t)), (0.5 + DELTA, float(t))]
BASE_W = spectrum(zs_W)
R_W = A_W - BASE_W
P("rms(R_temoin_vrai) : " + ", ".join(f"X=1e{int(round(math.log10(X)))} : {rms(R_W, X):.4e}" for X in XS))
Rall = A_W - spectrum([(0.5, float(t)) for t in T for _ in range(2)])
P("rms(R) avec les 300 paires toutes remplacees par ON doubles : " + ", ".join(f"X=1e{int(round(math.log10(X)))} : {rms(Rall, X):.4e}" for X in XS))
P("")
P("| j0 | variante | " + " | ".join(f"rms R X=1e{int(round(math.log10(X)))} | rms(R-R_vrai)/rms(R_vrai) X=1e{int(round(math.log10(X)))}" for X in XS) + " | proj@T3 1er (1e7) | proj@T3 2nd (1e7) | base@T3 (1e7) |")
P("|---|---|" + "---|---|" * len(XS) + "---|---|---|")
m3w = {}
for j0 in J0S:
    T3 = Tz(j0 + 2)
    lo, hi = term(0.5 - DELTA, T3), term(0.5 + DELTA, T3)
    for w, (nlo, nhi) in [("VRAI", (lo, hi)), ("P", (term(0.5, T3), hi)), ("S", (lo, term(0.5, T3))), ("J", (term(0.5, T3), term(0.5, T3)))]:
        f1, f2 = lo - nlo, hi - nhi
        Rv = R_W + f1 + f2
        row = []
        for X in XS:
            nr = rms(Rv, X); dr = rms(f1 + f2, X) / rms(R_W, X)
            m3w[(j0, w, X)] = (nr, dr)
            row += [f"{nr:.3e}", f"{dr:.3f}"]
        a1, a2, ab = amp(f1, 10 ** 7, T3), amp(f2, 10 ** 7, T3), amp(R_W, 10 ** 7, T3)
        m3w[(j0, w, "proj")] = (a1, a2, ab)
        P(f"| {j0} | {w} | " + " | ".join(row) + f" | {a1:.3e} | {a2:.3e} | {ab:.3e} |")
P("")

# temoin : M1/M2 des zeros du temoin (vrais) : meme formule, (b,T) seuls
P("Temoin, M1/M2 : le premier (1/2-d) et le second (1/2+d) du temoin ont le facteur radial exp((arctan(T/b)-arctan 2T)/T) comme ci-dessus ; "
  "pour d = 0,1, T3 = T_{j0+2} :")
for j0 in J0S:
    T3 = Tz(j0 + 2)
    r1 = math.exp((theta(0.5 - DELTA, T3) - theta(0.5, T3)) / T3); r2 = math.exp((theta(0.5 + DELTA, T3) - theta(0.5, T3)) / T3)
    P(f"  j0={j0} T3={T3:.3f} : r(1er)={r1:.5f}  r(2nd)={r2:.5f}  derive module 1er decroissante, 2nd croissante")
P("")

# =====================================================================  STATS + VERDICT
def med(vals):
    return float(np.median(vals))


stat = {}
for X in XS:
    for w in ["OFF", "P", "S", "S3", "J"]:
        for b in BETAS:
            stat[(w, b, X)] = med([m3[(j0, b, w, X)][1] for j0 in J0S])
statw = {}
for X in XS:
    for w in ["P", "S", "J"]:
        statw[(w, X)] = med([m3w[(j0, w, X)][1] for j0 in J0S])

P("## Statistiques de synthese (mediane sur j0 de rms(R_var - R_reel)/rms(R_reel), i.e. effet du remplacement relatif au niveau de troncature)")
P("")
P("| X | b | OFF | P (1er seul, T3) | S (2nd seul, T4) | S3 (2nd seul, T3 : meme hauteur que P) | J (jumeaux ON) |")
P("|---|---|---|---|---|---|---|")
for X in XS:
    for b in BETAS:
        P(f"| 1e{int(round(math.log10(X)))} | {b} | " + " | ".join(f"{stat[(w,b,X)]:.3f}" for w in ["OFF", "P", "S", "S3", "J"]) + " |")
P("")
P("Temoin (d=0,1), memes rapports : | X | P | S | J |")
for X in XS:
    P(f"| 1e{int(round(math.log10(X)))} | " + " | ".join(f"{statw[(w,X)]:.3f}" for w in ["P", "S", "J"]) + " |")
P("")

# amplitudes projetees medianes (X=1e7)
def pm(w, b, idx, X=10 ** 7):
    return med([m3p[(j0, b, w, X)][idx] for j0 in J0S])


V = []
Q = V.append
Q("## VERDICT")
Q("")
Q("(les valeurs sont des medianes sur j0 in {1,10,50,100,200} ; 'effet' = rms(R_var - R_reel)/rms(R_reel), R_reel = niveau de troncature a 300 zeros ; "
  "mesures sur une grille finie, X <= 1e7.)")
Q("")
# M1
r1 = {b: med([m1[(j0, b, '1er OFF (b)')][0] for j0 in J0S]) for b in BETAS}
r2 = {b: med([m1[(j0, b, '2nd OFF (1-b)')][0] for j0 in J0S]) for b in BETAS}
allsg = all(m1[(j0, b, n)][2] == m1[(j0, b, "ON n°3 reel")][2] for j0 in J0S for b in BETAS for n in ["1er OFF (b)", "2nd OFF (1-b)", "J jumeau ON"])
nb1 = [m1[(j0, b, '1er OFF (b)')][4] for j0 in J0S for b in BETAS]
nb2 = [m1[(j0, b, '2nd OFF (1-b)')][4] for j0 in J0S for b in BETAS]
nb0 = [m1[(j0, b, 'ON n°3 reel')][4] for j0 in J0S for b in BETAS]
Q("M1 (contacts, sens, entrelacement)")
dl1 = {b: med([m1[(j0, b, '1er OFF (b)')][1] for j0 in J0S]) for b in BETAS}
dl2 = {b: med([m1[(j0, b, '2nd OFF (1-b)')][1] for j0 in J0S]) for b in BETAS}
Q("  (i) premier OFF transparent ? NON pour les contacts : decalage log x des contacts vs ligne (r = e^dlogx, mediane) = " + ", ".join(f"b={b}: {dl1[b]:+.2e}" for b in BETAS)
  + " (signe +, contacts vers les x grands ; derive du module /sqrt(x) decroissante), contre 0 et module constant pour un ON ; grandeur petite (~1/T) mais non nulle.")
Q(f"      Entrelacement avec e : #k (sur 8) avec C_k(z) > C_k(e) : premier OFF max {max(nb1)}, second OFF max {max(nb2)}, ON n°3 reel max {max(nb0)} "
  "(0 partout = les contacts de meme indice du suivant restent en deca de ceux de e pour les trois ; le premier OFF ne se distingue pas d'un ON par cet ordre).")
Q("  (ii) second OFF le trahit ? OUI, par le meme type de quantite, de signe oppose : decalage log x des contacts vs ligne = " + ", ".join(f"b={b}: {dl2[b]:+.2e}" for b in BETAS)
  + " (signe -, contacts vers les x petits ; derive du module croissante). Le sens du second est INVERSE de celui du premier pour le decalage des contacts et la derive radiale ; "
  "mais le premier differe aussi d'un ON (|dlogx| du meme ordre, sens oppose, grandeurs proches mais NON exactement egales, l'arctangente n'etant pas lineaire : |dl2|/|dl1| - 1 = " + ", ".join(f"b={b}: {abs(dl2[b]/dl1[b]) - 1:+.2e}" for b in BETAS) + ") : les deux sont distincts d'un ON, pas seulement le second.")
Q(f"      Signe de la derivee (en log x ; en x : facteur 1/x > 0) de Im(terme) au contact : identique pour premier, second, ON, J pour tout k : {allsg} ; ce n'est donc PAS un sens inverse du second.")
Q("      Contacts de meme indice premier/second : jamais confondus ; decalage log x constant en k (second - premier) = " + ", ".join(f"b={b}: {med([math.log(m1[(j0,b,'pair')]) for j0 in J0S]):+.2e}" for b in BETAS)
  + " : le second ne reutilise ni les contacts ni la Tour du premier ; sa Tour est DISTINCTE, de meme intervalle logarithmique, decalee d'une translation rigide en log x.")
Q("  (iii) quantite fonction de (b, T) seuls : OUI (formules ci-dessus, vraies dans le temoin et pour J ; J donne r = 1). Aucun premier lu.")
Q("  (iv) W : aucune dependance par construction (M1 ne lit que le zero et son predecesseur e).")
Q("")
# M2
Q("M2 (raccords, rapport d'energie M^{b_l-b_e}|rho_e|/|rho_l|)")
c = {w: m2w[(4, w)] for w in WORLDS}
def first_pass_gt1(w, i):
    return sum(1 for j0 in J0S for b in BETAS if m2[(j0, b, w)][i] > 1), len(J0S) * len(BETAS)
Q("  Nombre de cas (sur 15 = 5 j0 x 3 b) avec rapport > 1 au passage e->3 / 3->4 / 4->5 / 5->6 :")
for w in WORLDS:
    Q(f"    {w:5s}: " + " / ".join(f"{first_pass_gt1(w, i)[0]}" for i in range(4)))
def mr(w, i, b): return med([m2[(j0, b, w)][i] for j0 in J0S])
Q("  (i) e->3 : rapport > 1 dans " + f"{first_pass_gt1('OFF',0)[0]}/15 cas (OFF), {first_pass_gt1('REEL',0)[0]}/15 (REEL), {first_pass_gt1('J',0)[0]}/15 (J) ; rapport median REEL / OFF : "
  + ", ".join(f"b={b}: {mr('REEL',0,b):.4f} / {mr('OFF',0,b):.4f}" for b in BETAS)
  + " : le premier OFF reste du cote < 1 comme un ON, mais sa valeur differe de celle du ON (donc transparent au sens 'meme cote de 1', non transparent en valeur).")
Q("      rapport median 3->4 : " + ", ".join(f"b={b}: OFF {mr('OFF',1,b):.4f}, REEL {mr('REEL',1,b):.4f}, J {mr('J',1,b):.4f}" for b in BETAS))
Q(f"  (ii) 3->4 (le second apres le premier) : rapport > 1 dans {first_pass_gt1('OFF',1)[0]}/15 cas (OFF), {first_pass_gt1('S',1)[0]}/15 (S), {first_pass_gt1('P',1)[0]}/15 (P), {first_pass_gt1('REEL',1)[0]}/15 (REEL), {first_pass_gt1('J',1)[0]}/15 (J).")
Q("  (iii) fonction de (b, T, M) seuls : OUI (identite M^{b_l-b_e}|rho_e|/|rho_l| ; meme formule dans le temoin) ; M = p_{n+1} n'entre que comme base de la puissance.")
Q("  (iv) W : " + "; ".join(f"W={W} : " + ", ".join(f"{w} {m2w[(W,w)][0]}/{m2w[(W,w)][1]}" for w in WORLDS) + " (passages > 1 / passages)" for W in WS) + ".")
Q("       Produit cumule median des rapports de la fenetre (e->W) : " + "; ".join(f"W={W} : " + ", ".join(f"{w} {m2w[(W,w)][2]:.4f}" for w in WORLDS) for W in WS)
  + ". Le produit cumule DEPEND de W (les rapports des passages conserves ne changent pas) ; ce n'est pas une loi de compensation : il multiplie des rapports lus a des premiers differents.")
Q("")
# M3
Q("M3 (cote premiers : residu exact premiers - spectre)")
for X in [10 ** 5, 10 ** 7]:
    lab = f"X=1e{int(round(math.log10(X)))}"
    Q(f"  {lab} effet P (1er seul)  : " + ", ".join(f"b={b}: {stat[('P',b,X)]:.3f}" for b in BETAS)
      + " | effet S (2nd seul, T4) : " + ", ".join(f"b={b}: {stat[('S',b,X)]:.3f}" for b in BETAS)
      + " | effet S3 (2nd seul, T3, meme hauteur que P) : " + ", ".join(f"b={b}: {stat[('S3',b,X)]:.3f}" for b in BETAS)
      + " | OFF : " + ", ".join(f"b={b}: {stat[('OFF',b,X)]:.3f}" for b in BETAS)
      + " | J : " + ", ".join(f"b={b}: {stat[('J',b,X)]:.3f}" for b in BETAS))
Q("  X=1e3 : " + "P " + ", ".join(f"{stat[('P',b,10**3)]:.3f}" for b in BETAS) + " | S " + ", ".join(f"{stat[('S',b,10**3)]:.3f}" for b in BETAS) + " | S3 " + ", ".join(f"{stat[('S3',b,10**3)]:.3f}" for b in BETAS)
  + " | OFF " + ", ".join(f"{stat[('OFF',b,10**3)]:.3f}" for b in BETAS) + " | J " + ", ".join(f"{stat[('J',b,10**3)]:.3f}" for b in BETAS))
Q("  Projection a T3 (amplitude mediane, X=1e7) : base " + ", ".join(f"b={b}: {pm('OFF',b,0):.2e}" for b in BETAS)
  + " ; contribution du 1er (OFF) " + ", ".join(f"b={b}: {pm('OFF',b,2):.2e}" for b in BETAS)
  + " ; contribution du 2nd (OFF, a T3) " + ", ".join(f"b={b}: {pm('OFF',b,3):.2e}" for b in BETAS)
  + " ; J : 1er " + ", ".join(f"{pm('J',b,2):.2e}" for b in BETAS) + " 2nd " + ", ".join(f"{pm('J',b,3):.2e}" for b in BETAS))
Q("  Temoin d=0,1, effet (P, S, J) : " + " ; ".join(f"X=1e{int(round(math.log10(X)))}: " + ", ".join(f"{statw[(w,X)]:.3f}" for w in ['P', 'S', 'J']) for X in XS)
  + " ; projection a T3 (1e7, mediane) 1er " + f"{med([m3w[(j0,'J','proj')][0] for j0 in J0S]):.2e}, 2nd {med([m3w[(j0,'J','proj')][1] for j0 in J0S]):.2e}, base {med([m3w[(j0,'J','proj')][2] for j0 in J0S]):.2e} (variante J).")
Q("  (iv) W : independance CONSTRUITE (seules les positions 3 et 4 sont modifiees) ; l'effet collectif d'une fenetre plus longue n'est pas teste. M3 lit les poids exacts ; le spectre modifie n'est pas certifie ; la queue au-dela du 300e zero n'est pas controlee.")
Q("")
# M4
def mm(w, b, idx):
    return med([m4[(j0, b, w)][idx] for j0 in J0S])
Q("M4 (registre a deux pas ; ecart a J, mediane sur j0)")
for b in BETAS:
    Q(f"  b={b} (S3 e->3 : {med([m4[(j0,b,'S3')][3][0] for j0 in J0S]):+.4f}) : ecart a J, pas e->3 : OFF {med([m4[(j0,b,'OFF')][3][0] for j0 in J0S]):+.4f}, P {med([m4[(j0,b,'P')][3][0] for j0 in J0S]):+.4f}, S {med([m4[(j0,b,'S')][3][0] for j0 in J0S]):+.4f}, REEL {med([m4[(j0,b,'REEL')][3][0] for j0 in J0S]):+.4f} ; "
      f"pas 3->4 : OFF {med([m4[(j0,b,'OFF')][3][1] for j0 in J0S]):+.4f}, P {med([m4[(j0,b,'P')][3][1] for j0 in J0S]):+.4f}, S {med([m4[(j0,b,'S')][3][1] for j0 in J0S]):+.4f}, REEL {med([m4[(j0,b,'REEL')][3][1] for j0 in J0S]):+.4f} ; "
      f"e->3->4 : OFF {mm('OFF',b,4):+.4f} ; 4->5->6 : OFF {mm('OFF',b,5):+.4f}, P {mm('P',b,5):+.4f}, S {mm('S',b,5):+.4f}")
Q(f"  Lecture : le monde REEL differe de J de {med([m4[(j0,0.4,'REEL')][3][1] for j0 in J0S]):+.4f} (mediane) au pas 3->4 (avance de hauteur reelle T4-T3 ; J n'avance pas), P et S aussi ; OFF (meme hauteur, comme J) ne differe de J que de ~1e-3 (donc l'ecart 'meme hauteur' contre 'hors ligne' est de l'ordre de |dPi| = O(1e-4 a 1e-3) : OFF-J non nul au pas e->3 (premier) et au pas 3->4 (second), de signes opposes, somme e->3->4 plus petite que chacun).")
Q("  (iii) fonction de (b, T, q) seuls : OUI (Pi(b,T,q) ; meme dans le temoin) ; (iv) W : e->3->4 des W>=4, 4->5->6 des W>=6 ; valeurs identiques pour W=6 et W=12 (le registre ne lit que les 5 premieres positions).")
Q("")
dur = time.time() - t0
Q(f"Duree d'execution : {dur:.0f} s.")
out += V
open(OUT, "w").write("\n".join(out) + "\n")
print("\n".join(V))
print(f"duree {dur:.0f} s")
