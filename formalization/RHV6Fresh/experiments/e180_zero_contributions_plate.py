#!/usr/bin/env python3
"""E180 — « Contributions des zéros et reconstruction du reste arithmétique » (planche + agrandissement des quinze premiers raccords).

Question centrale : quelle part de l'avantage du premier zéro vient de son amplitude, et quelle part vient des phases et des
événements premiers ? Aucun zéro synthétique : uniquement les zéros publiés d'Odlyzko (data/odlyzko_zeros1_first300.txt),
beta_n = 1/2, multiplicité m_n = 1 (zéros publiés simples ; les coefficients m_n restent explicites dans les formules),
rho_n = 1/2 + i T_n, phi_n = arg rho_n = arctan(2 T_n). Axe commun u = log x, horizon x in [2, 10^4] (planche), [2, 53] (zoom).
Toutes les assertions `check` sont exécutées AVANT le dessin ; les contrôles d'observation (non identités) sont consignés
PASS/FAIL sans interrompre le script.

CONVENTION DES INDICES : rangs de zéros n = 1, 2, ... ; premiers p_0 = 2, p_1 = 3, p_2 = 5, ... (indice 0 : même
indexation que E179, PR[r]) ; événement r = passage p_r -> p_{r+1}. Fenêtres à partir de r = a = 2 (p = 5, premiers > 3).
Le raccord canonique du rang n (E178) lit Occ(n) = p_{n-1} dans l'indexation 1-based p_1 = 2, soit PR[n-1] ici.

PANNEAU 1 — « Le reste réellement à reconstruire » (canal de COMPTAGE J, canal pondéré)
  1a : pi(x) - li(x) (li de Riemann = mpmath.li, valeur principale, li(2) = 1,04516...), pi au milieu des sauts ;
       bandeau des premiers (ticks a u = log p ; pour p <= 100 : écart g_r, couleur = classe a_r, ensuite ticks seuls).
       1a n'est PAS superposé au canal J : les puissances de premiers séparent les deux objets
       (pi(x) = sum_k mu(k)/k J(x^{1/k}) ; on ne reconstruit pas pi ici, on le trace seul).
  1b : J0(x) = sum_{p^k <= x} 1/k (convention du milieu des sauts : à x = p^k exact on prend la demi-somme ; la grille en u est évaluée
       en des points qui ne sont pas des puissances de premiers, hormis x = 2 exact, traité par la demi-somme),
       cible corrigée R_J(x) = J0(x) - li(x) + log 2 - int_x^inf dt/(t(t^2-1) log t) (mpmath.quad), identique, par la formule explicite
       de Riemann réarrangée, à -sum_rho li(x^rho), somme sur TOUS les zéros non triviaux par paires conjuguées.
       Sommes tronquées « aux N premiers zéros » : S_N(x) = -2 sum_{n<=N} m_n Re li(x^{rho_n}), li(x^rho) = Ei(rho log x).
       BRANCHE : mpmath.ei(z) est la détermination principale de l'intégrale exponentielle (coupure sur l'axe réel négatif) ;
       ici z = rho u avec Im(z) = T_n u > 0 : la coupure n'est jamais franchie ; continuité en u et d/du Ei(rho u) = e^{rho u}/u
       sont vérifiées par `check`. Le terme x^rho/rho (Tour BRUTE) n'est JAMAIS substitué à li(x^rho) dans ce panneau.
       Cette série converge conditionnellement ; une somme tronquée lisse les sauts de J0 (phénomène de Gibbs).
  1c : erreurs R_J - S_N pour N = 1, 3, 15, 100, 300.
PANNEAU 2 — « Contribution individuelle et enveloppe »
  2a : « contribution au comptage » j_n(x) = -2 m_n Re li(x^{rho_n}) (canal J), quinze zéros ;
  2b : « contribution instantanée » c_n(x) = -(2 m_n x^{beta-1/2}/|rho_n|) cos(T_n log x - phi_n) = -2 m_n Re(x^rho/rho)/sqrt(x)
       (canal BRUT normalisé, terme x^rho/rho de la Tour brute), et « enveloppe » A_n(x) = 2 m_n x^{beta-1/2}/|rho_n| (pointillés).
       Ces trois objets ne sont pas des rayons.
PANNEAU 3 — « Contacts, anneaux et sollicitation première »
  contacts authentiques log C_{n,k} = (phi_n + k pi)/T_n, W_n = pi/T_n ; une ligne par zéro (ordonnée = rang n) ;
  cellules du zéro 1 = [log C_{1,k}, log C_{1,k+1}[ (bandes alternées) ; événements premiers r (p_r -> p_{r+1}) : bande colorée par
  transition (AA, BB maintiens = bleus ; AB orange ; BA vert ; p = 2, 3 sans état mod 6, hachurés), hauteur de barre
  Delta theta_{1,r} = T_1 L_r, L_r = log(p_{r+1}/p_r), g_r = 6 m_r + a_r ; fenêtres de 12, 24, 36 événements = blocs consécutifs
  [a, a+W), a = 2 + W k, sans sélection rétrospective, avec L = log(p_b/p_a), plancher L >= log(1 + 3W/p_a) et verrou |#AB - #BA| <= 1.
  Delta theta_{n,r} = T_n L_r est une avance de PHASE ; ce n'est pas une progression de hauteur.
PANNEAU 4 — « Pourquoi le premier raffine le plus » (canal BRUT NORMALISÉ, support fixé = 16 premiers 2..53, 15 membres)
  conventions de E178 : R(x_i) = (psi_0(x_i) - (x_i - log 2pi - 1/2 log(1 - x_i^-2)))/sqrt(x_i), c_n(x_i) normalisées,
  r_n = R - sum_{j<=n} c_j, E_n = ||c_n||^2, I_n = <r_n, c_n>, D_n = ||r_{n-1}||^2 - ||r_n||^2 = E_n + 2 I_n.
  4a barres E_n, I_n, D_n ; 4b E_1 - E_n, 2(I_n - I_1), D_1 - D_n ; 4c matrice <c_n, c_j> et phases relatives phi_n - phi_j.
  Contrôles 100 premiers/100 membres et 300/300 : tableaux dans l'output.md et encart.
  RÉSERVE : les gains du canal brut (panneau 4) n'expliquent pas les erreurs du canal de comptage (panneau 1).

PORTÉE : identités démontrées (D = E + 2I, produits de phase, contacts, dérivée de Ei) ; observations numériques (premier gain
maximal sur 16/100/300 premiers ; erreurs R_J - S_N) ; raccord ouvert (gain maximal => domination ponctuelle, NON démontré ; la
prémisse D_n <= D_1 est une hypothèse explicite non dérivée). Rien ici ne démontre RH. Le terme brut c_n n'est pas le terme lissé.
"""
import os, math, time, platform, textwrap, csv
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpec, GridSpecFromSubplotSpec
from matplotlib.patches import Rectangle, Patch
from matplotlib.lines import Line2D

T0 = time.time()
mp.mp.dps = 20
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data")
TS = np.array([float(l) for l in open(os.path.join(DATA, "odlyzko_zeros1_first300.txt")) if l.strip()])
assert len(TS) == 300
BETA, MULT = 0.5, 1
RHO = BETA + 1j * TS
PHI = np.angle(RHO)
XMAX = 1e4
U0, U1 = math.log(2), math.log(XMAX)
NZ = 15
cm = plt.get_cmap("tab20")
ZC = [cm(i) for i in [0, 2, 4, 6, 8, 10, 12, 16, 18, 1, 3, 5, 7, 9, 11]]    # une couleur par zéro (15), identique partout
GREY, BLACK = "#8a8a8a", "#000000"

LOG = []; OBS = []
def check(label, cond, detail, hard=True):
    LOG.append(f"- {label} : {'PASS' if cond else 'FAIL'} — {detail}")
    if hard: assert cond, label

# ------------------------------------------------------------------ premiers, arithmétique exacte
def sieve(N):
    s = np.ones(N + 1, dtype=bool); s[:2] = False
    for i in range(2, int(N ** .5) + 1):
        if s[i]: s[i * i::i] = False
    return np.nonzero(s)[0]
PR = sieve(10200)
PRL = PR.tolist()
# puissances de premiers <= 1e4 avec poids 1/k (J0) et log p (psi)
PP = []
for p in PRL:
    if p > XMAX: break
    q, k = p, 1
    while q <= XMAX:
        PP.append((q, 1.0 / k, math.log(p))); q *= p; k += 1
PP.sort()
PPq = np.array([a for a, _, _ in PP], float); PPw = np.array([b for _, b, _ in PP]); PPl = np.array([c for _, _, c in PP])
CJ = np.concatenate([[0], np.cumsum(PPw)])
def J0(x):
    """J0(x) = sum_{p^k <= x} 1/k, milieu des sauts."""
    i = int(np.searchsorted(PPq, x * (1 - 1e-13), side="left"))   # nombre de q < x (strict)
    val = CJ[i]
    if i < len(PPq) and abs(PPq[i] - x) < 1e-9 * max(1, x): val += 0.5 * PPw[i]
    return val
def pi0(x):
    i = int(np.searchsorted(PR, x * (1 - 1e-13), side="left"))
    v = float(i)
    if i < len(PR) and abs(PR[i] - x) < 1e-9 * max(1, x): v += 0.5
    return v
LOG2PI = math.log(2 * math.pi)
CUMPSI = np.cumsum(np.bincount(PPq.astype(int), weights=PPl, minlength=int(XMAX) + 2))   # psi(n) pour entiers n
LAMV = np.bincount(PPq.astype(int), weights=PPl, minlength=int(XMAX) + 2)
def psi_mid(n): return CUMPSI[n] - LAMV[n] / 2
def raw_remainder(n): return psi_mid(n) - (n - LOG2PI - 0.5 * math.log(1 - float(n) ** -2.0))

# ------------------------------------------------------------------ grammaire des événements premiers
NPR = len(PRL)
def ev_table():
    rows = []
    for r in range(NPR - 1):
        p, q = PRL[r], PRL[r + 1]
        if p > XMAX: break
        g = q - p; L = math.log(q / p)
        if r < 2:
            rows.append(dict(r=r, p=p, q=q, g=g, m=None, a=None, st=None, tr="sans état", L=L))
            continue
        m, a = divmod(g, 6)
        st = 'A' if p % 6 == 5 else 'B'
        tr = {2: "AB", 4: "BA", 0: st + st}[a] if a in (0, 2, 4) else "??"
        rows.append(dict(r=r, p=p, q=q, g=g, m=m, a=a, st=st, tr=tr, L=L))
    return rows
EV = ev_table()
check("grammaire g = 6m + a, a in {0,2,4}, états mod 6", all(e["a"] in (0, 2, 4) and e["g"] == 6 * e["m"] + e["a"] for e in EV[2:]),
      f"{len(EV) - 2} événements p >= 5 jusqu'à p <= {XMAX:g}")
check("transitions cohérentes avec l'état d'arrivée", all(
    (EV[i + 1]["st"] == ('B' if EV[i]["tr"] in ("AB", "BB") else 'A')) for i in range(2, len(EV) - 1)),
    "AB, BB -> arrivée en B ; BA, AA -> arrivée en A (résidu mod 6)")
chg = [e["tr"] for e in EV[2:] if e["tr"] in ("AB", "BA")]
check("alternance AB/BA des changements", all(chg[i] != chg[i + 1] for i in range(len(chg) - 1)), f"{len(chg)} changements, alternance stricte")
WIN = {}
for W in (12, 24, 36):
    blocks = []; a = 2
    while a + W < len(EV) + 1 and PRL[a + W] <= XMAX:
        evs = EV[a:a + W]
        nAB = sum(e["tr"] == "AB" for e in evs); nBA = sum(e["tr"] == "BA" for e in evs)
        pa, pb = PRL[a], PRL[a + W]
        Lw = math.log(pb / pa); fl = math.log(1 + 3 * W / pa)
        blocks.append(dict(a=a, pa=pa, pb=pb, L=Lw, floor=fl, nAB=nAB, nBA=nBA,
                           nAA=sum(e["tr"] == "AA" for e in evs), nBB=sum(e["tr"] == "BB" for e in evs)))
        a += W
    WIN[W] = blocks
    check(f"fenêtres de {W} : plancher L >= log(1 + 3W/p_a)", all(b["L"] >= b["floor"] - 1e-12 for b in blocks),
          f"{len(blocks)} blocs [a, a+{W}), a = 2 + {W}k, aucune sélection ; min(L - plancher) = {min(b['L'] - b['floor'] for b in blocks):.4f}")
    check(f"fenêtres de {W} : verrou |#AB - #BA| <= 1", all(abs(b["nAB"] - b["nBA"]) <= 1 for b in blocks),
          f"max |#AB - #BA| = {max(abs(b['nAB'] - b['nBA']) for b in blocks)}")

# ------------------------------------------------------------------ grilles en u
def ei_matrix(u, K=300):
    M = np.empty((K, len(u)), complex)
    for n in range(K):
        z0 = mp.mpc(0.5, TS[n])
        for i, ui in enumerate(u):
            M[n, i] = complex(mp.ei(z0 * mp.mpf(ui)))
    return M
def is_pp(x): return np.min(np.abs(PPq - x)) < 1e-9 * x

# contrôles Ei : branche, continuité, dérivée, série
mp.mp.dps = 30
z = mp.mpc(0.5, TS[0]) * mp.mpf(1.3)
ser = mp.euler + mp.log(z) + mp.nsum(lambda k: z ** k / (k * mp.factorial(k)), [1, 400])
check("Ei(rho u) = gamma + log z + sum z^k/(k k!) (branche principale, Im z > 0)", abs(mp.ei(z) - ser) < 1e-18,
      f"|diff| = {float(abs(mp.ei(z) - ser)):.1e} en u = 1,3, T_1")
dmax = 0
for n in (0, 1, 14, 299):
    for u in (0.8, 3.1, 7.7, 9.0):
        h = mp.mpf("1e-10"); z0 = mp.mpc(0.5, TS[n])
        d = (mp.ei(z0 * (u + h)) - mp.ei(z0 * (u - h))) / (2 * h)
        ex = mp.exp(z0 * u) / u
        dmax = max(dmax, float(abs(d - ex) / abs(ex)))
check("d/du Ei(rho u) = e^{rho u}/u", dmax < 1e-8, f"erreur relative max {dmax:.1e} sur 4 zéros x 4 abscisses")
mp.mp.dps = 20
ug = np.linspace(U0, U1, 3000); h = ug[1] - ug[0]
e1 = np.array([complex(mp.ei(mp.mpc(0.5, TS[0]) * mp.mpf(v))) for v in ug])
jump = np.abs(np.diff(e1)); bound = h * np.exp(ug[1:] / 2) / ug[:-1] * 1.02 + 1e-9
check("continuité de u -> Ei(rho_1 u) (Im(rho u) > 0 : coupure non franchie)", bool(np.all(jump <= bound)) and np.all(TS[:300] * ug[0] > 0),
      f"max |Delta Ei| / borne de la valeur moyenne = {np.max(jump / bound):.3f} sur 3000 points")

NG = 800
UG = np.linspace(U0, U1, NG); XG = np.exp(UG)
t1 = time.time()
M = ei_matrix(UG)
T_EI = time.time() - t1
JN = -2 * MULT * M.real                                 # j_n(x) = -2 m_n Re li(x^rho_n), n = 1..300 (lignes)
CUM = np.cumsum(JN, axis=0)
NSUM = (1, 3, 15, 100, 300)
SN = {N: CUM[N - 1] for N in NSUM}
J0G = np.array([J0(x) for x in XG])
PIG = np.array([pi0(x) for x in XG])
LIG = np.array([float(mp.li(x)) for x in XG])
check("li(2) = 1,04516...", abs(float(mp.li(2)) - 1.0451637801) < 1e-9, f"li(2) = {float(mp.li(2)):.10f}")
TAIL = np.array([float(mp.quad(lambda s: 1 / (s * (s * s - 1) * mp.log(s)), [x, mp.inf])) for x in XG])
check("intégrale de queue positive, décroissante, petite", bool(np.all(TAIL > 0) and np.all(np.diff(TAIL) < 0)),
      f"de {TAIL[0]:.5f} (x = 2) à {TAIL[-1]:.2e} (x = 10^4)")
RJ = J0G - LIG + math.log(2) - TAIL
check("grille : aucun point x = puissance de premier sauf x = 2", sum(is_pp(x) for x in XG) <= 1, f"{sum(is_pp(x) for x in XG)} point(s) (x = 2, demi-somme)")
ERR = {N: RJ - SN[N] for N in NSUM}
STAT = {N: (float(np.max(np.abs(ERR[N]))), float(np.sqrt(np.mean(ERR[N] ** 2))), float(np.median(np.abs(ERR[N])))) for N in NSUM}
SENS = SN[300] - SN[100]
RJ_RMS = float(np.sqrt(np.mean(RJ ** 2)))
check("observation : RMS(R_J - S_N) décroît de N = 1 à 300", all(STAT[a][1] >= STAT[b][1] - 1e-9 for a, b in zip(NSUM[:-1], NSUM[1:])),
      "RMS " + ", ".join(f"N={N}: {STAT[N][1]:.4f}" for N in NSUM), hard=False)
check("observation : RMS(R_J - S_300) < RMS(R_J)", STAT[300][1] < RJ_RMS, f"{STAT[300][1]:.4f} contre {RJ_RMS:.4f}", hard=False)

# zoom : grille [log 2, log 53]
UZ0, UZ1 = math.log(2), math.log(53)
NZG = 500
UZ = np.linspace(UZ0, UZ1, NZG); XZ = np.exp(UZ)
MZ = ei_matrix(UZ); CUMZ = np.cumsum(-2 * MULT * MZ.real, axis=0)
SNZ = {N: CUMZ[N - 1] for N in NSUM}
LIZ = np.array([float(mp.li(x)) for x in XZ])
TAILZ = np.array([float(mp.quad(lambda s: 1 / (s * (s * s - 1) * mp.log(s)), [x, mp.inf])) for x in XZ])
RJZ = np.array([J0(x) for x in XZ]) - LIZ + math.log(2) - TAILZ

# ------------------------------------------------------------------ panneau 2 : contributions
U2 = UG
AMP = 2 * MULT * XG[None, :] ** (BETA - 0.5) / np.abs(RHO[:NZ])[:, None]                   # A_n(x)
Cn = -AMP * np.cos(TS[:NZ, None] * U2[None, :] - PHI[:NZ, None])                           # c_n(x)
Cref = -2 * MULT * (np.exp(RHO[:NZ, None] * U2[None, :]) / RHO[:NZ, None]).real / np.sqrt(XG)[None, :]
check("c_n = -2 Re(x^rho/rho)/sqrt(x)", np.max(np.abs(Cn - Cref)) < 1e-12, f"écart max {np.max(np.abs(Cn - Cref)):.1e}")
check("|c_n| <= A_n", bool(np.all(np.abs(Cn) <= AMP + 1e-15)), "enveloppe respectée sur la grille, 15 zéros")
check("A_n = 2/|rho_n| constante (beta = 1/2)", np.max(np.abs(AMP - 2 / np.abs(RHO[:NZ])[:, None])) < 1e-12, "enveloppe horizontale")

# contacts
def contacts(n, u0, u1):
    t, ph = TS[n - 1], PHI[n - 1]
    ks = [k for k in range(0, 4000) if u0 <= (ph + k * math.pi) / t <= u1]
    return ks, np.array([(ph + k * math.pi) / t for k in ks])
CONT = {n: contacts(n, U0, U1) for n in range(1, NZ + 1)}
CONTZ = {n: contacts(n, UZ0, UZ1) for n in range(1, NZ + 1)}
ok1 = ok2 = ok3 = True; e2 = e3 = 0
for n in range(1, NZ + 1):
    ks, lc = CONT[n]
    ok1 &= bool(np.all(np.abs(np.diff(lc) - math.pi / TS[n - 1]) < 1e-11))
    cosv = np.cos(TS[n - 1] * lc - PHI[n - 1]); sgn = np.array([(-1) ** k for k in ks])
    e2 = max(e2, np.max(np.abs(cosv - sgn)))
    cn = -2 * np.cos(TS[n - 1] * lc - PHI[n - 1]) / abs(RHO[n - 1])
    e3 = max(e3, np.max(np.abs(np.abs(cn) - 2 / abs(RHO[n - 1]))))
check("log C_{n,k+1} - log C_{n,k} = pi/T_n", ok1, f"15 zéros, {sum(len(CONT[n][0]) for n in CONT)} contacts dans l'horizon")
check("cos(T_n log C_{n,k} - phi_n) = (-1)^k à 1e-9", e2 < 1e-9, f"écart max {e2:.1e}")
check("|c_n| = A_n aux contacts", e3 < 1e-9, f"écart max {e3:.1e}")
check("phi_n = arctan(2 T_n) = arg rho_n", np.max(np.abs(PHI - np.arctan(2 * TS))) < 1e-12, "beta = 1/2")

# ------------------------------------------------------------------ panneau 4 : gains sur support fixé
def contribs_norm(xs, K):
    rho = RHO[:K]
    xr = np.exp(np.outer(rho, np.log(xs.astype(float))))
    return -2 * MULT * (xr / rho[:, None]).real / np.sqrt(xs.astype(float))[None, :]
def gains(nsup, K):
    xs = PR[:nsup]
    R = np.array([raw_remainder(int(x)) / math.sqrt(x) for x in xs])
    C = contribs_norm(xs, K)
    cum = np.cumsum(C, axis=0)
    r_prev = np.vstack([R, R - cum[:-1]]); r_n = R - cum
    E = (C ** 2).sum(1); I = (r_n * C).sum(1); D = (r_prev ** 2).sum(1) - (r_n ** 2).sum(1)
    return dict(xs=xs, R=R, C=C, E=E, I=I, D=D, K=K)
G16 = gains(16, 15)
E, I, D = G16["E"], G16["I"], G16["D"]
check("D_n = E_n + 2 I_n (16 premiers, 15 membres)", np.max(np.abs(D - (E + 2 * I))) < 1e-12, f"écart max {np.max(np.abs(D - (E + 2 * I))):.1e}")
d1 = D[0] - D; dd = (E[0] - E) - 2 * (I - I[0])
check("D_1 - D_n = (E_1 - E_n) - 2(I_n - I_1)", np.max(np.abs(d1 - dd)) < 1e-12, f"écart max {np.max(np.abs(d1 - dd)):.1e}")
check("reproduction E178 (E_1, I_1, D_1 ; canal brut, 16 premiers)",
      abs(E[0] - 0.13739) < 1e-4 and abs(I[0] + 0.02605) < 1e-4 and abs(D[0] - 0.08528) < 1e-4,
      f"E_1 = {E[0]:.5f} (réf. 0.13739), I_1 = {I[0]:.5f} (réf. -0.02605), D_1 = {D[0]:.5f} (réf. 0.08528) à 1e-4")
G100 = gains(100, 100); G300 = gains(300, 300)
def summ(G):
    E_, I_, D_ = G["E"], G["I"], G["D"]
    return dict(maxgain=bool(np.all(D_[1:] <= D_[0])), rI=[n + 1 for n in range(1, len(I_)) if I_[n] < I_[0]],
                rD=[n + 1 for n in range(1, len(D_)) if D_[n] > D_[0]], rE=[n + 1 for n in range(1, len(E_)) if E_[n] > E_[0]])
S16, S100, S300 = summ(G16), summ(G100), summ(G300)
check("identités D = E + 2I sur 100/300 premiers", max(np.max(np.abs(G["D"] - G["E"] - 2 * G["I"])) for G in (G100, G300)) < 1e-10,
      "écart max " + f"{max(np.max(np.abs(G['D'] - G['E'] - 2 * G['I'])) for G in (G100, G300)):.1e}")
check("observation : premier gain maximal sur 16 premiers", S16["maxgain"], f"rangs avec D_n > D_1 : {S16['rD'] or 'aucun'}", hard=False)
check("observation : I_n < I_1 aux rangs 3 et 4 (16 premiers)", {3, 4} <= set(S16["rI"]), f"rangs {S16['rI']}", hard=False)
CM = G16["C"] @ G16["C"].T                                  # <c_n, c_j>
check("matrice d'interactions : diagonale = E_n", np.max(np.abs(np.diag(CM) - E)) < 1e-12, "symétrique, diag = énergies propres")
PH = PHI[:15, None] - PHI[None, :15]
own = E[0] - E; inter = 2 * (I[0] - I)
share = np.where(np.abs(d1) > 1e-12, own / np.where(d1 == 0, 1, d1), np.nan)
share_abs = np.abs(own) / (np.abs(own) + np.abs(inter))
MED_SHARE = float(np.nanmedian(share[1:])); MED_SHARE_ABS = float(np.median(share_abs[1:]))
GAIN_RANKS = np.arange(1, 16)

# ------------------------------------------------------------------ données CSV
with open(os.path.join(DATA, "e180_truncated_sums.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["u", "x", "pi_minus_li", "R_J", "S_1", "S_3", "S_15", "S_100", "S_300"])
    for i in range(NG):
        w.writerow([f"{UG[i]:.10f}", f"{XG[i]:.8f}", f"{PIG[i] - LIG[i]:.10f}", f"{RJ[i]:.10f}"] + [f"{SN[N][i]:.10f}" for N in NSUM])
with open(os.path.join(DATA, "e180_gains_support16.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["n", "T_n", "E_n", "I_n", "D_n", "E1_minus_En", "2(In_minus_I1)", "D1_minus_Dn"])
    for k in range(15):
        w.writerow([k + 1, f"{TS[k]:.9f}", f"{E[k]:.10f}", f"{I[k]:.10f}", f"{D[k]:.10f}", f"{E[0]-E[k]:.10f}", f"{2*(I[k]-I[0]):.10f}", f"{D[0]-D[k]:.10f}"])
with open(os.path.join(DATA, "e180_interaction_matrix.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["n", "j", "inner_cn_cj", "phase_phin_minus_phij"])
    for n in range(15):
        for j in range(15):
            w.writerow([n + 1, j + 1, f"{CM[n, j]:.10f}", f"{PH[n, j]:.10f}"])
with open(os.path.join(DATA, "e180_contacts_events.csv"), "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["kind", "n_or_r", "k_or_p_r", "logC_or_g_r", "C_or_m_r", "W_or_a_r", "transition", "L_r", "dtheta_1r"])
    for n in range(1, 16):
        ks, lc = CONT[n]
        for k, l in zip(ks, lc):
            w.writerow(["contact", n, k, f"{l:.10f}", f"{math.exp(l):.8f}", f"{math.pi/TS[n-1]:.10f}", "", "", ""])
    for e in EV:
        w.writerow(["event", e["r"], e["p"], e["g"], "" if e["m"] is None else e["m"], "" if e["a"] is None else e["a"],
                    e["tr"], f"{e['L']:.10f}", f"{TS[0]*e['L']:.10f}"])

# ------------------------------------------------------------------ dessin
TRC = {"AA": "#6baed6", "BB": "#2171b5", "AB": "#f28e2b", "BA": "#59a14f", "sans état": "#cccccc"}
CLC = {0: "#2171b5", 2: "#d95f02", 4: "#1b7837"}
LEFT = ["Règles acquises", "",
 "• Premier zéro connu : position ON, hauteur 14,134725… ; certification : liste exhaustive certifiée en intervalles (Arb, méthode de Turing, E174/E176, hors Lean). Intégration Lean : AUCUN terme Lean pour « β(canonicalZero 1) = 1/2 » (ANCHOR_ON_PROVED=NON) ; seul le lien à l'ancre « premier membre de l'énumération » est compilé (canonicalZero_one_bottom).",
 "• Contacts déterminés par (β, T) seuls : log C_k = (φ + kπ)/T, W = π/T [compilé].",
 "• Rangs, raccords et premiers attendus canoniques : rang n ↔ index zéro-source n − 1, Occ(n) = p_{n−1}, p_min(n) = p_n = Occ(n+1) [compilé].",
 "• Rigidité modulo six : g = 6m + a, a ∈ {0,2,4}, alternance des changements AB/BA, |#AB − #BA| ≤ 1 [compilé].",
 "• Multiplicités traitées explicitement : coefficients m_n (= 1 pour les zéros publiés, simples).",
 "• Mêmes supports et mêmes poids pour comparer les gains (support fixé avant calcul)."]
def RIGHT():
    return ["Implications et limite ouverte", "",
 "• « ON et hauteur croissante ⟹ intervalle W = π/T décroissant et amplitude unitaire A = 2/|ρ| décroissante » [compilé].",
 "• « D_n ≤ D_1 pour tout n ≥ 1 est notre unique prémisse collective » (hypothèse explicite, non dérivée).",
 "• Chaîne : gain maximal ⟹ (OUVERT) domination ponctuelle ⟹ (avec ancre ON, compilé) RH.",
 "   gain maximal → domination ponctuelle : NON DÉMONTRÉ ; domination → RH : COMPILÉ ; ancre ON : NON COMPILÉE.",
 "• Portée : IDENTITÉ DÉMONTRÉE (décomposition D = E + 2I, produits de phase, contacts) ; OBSERVATION NUMÉRIQUE (premier gain maximal sur "
 f"16/100/300 premiers : {'OUI' if S16['maxgain'] else 'NON'}/{'OUI' if S100['maxgain'] else 'NON'}/{'OUI' if S300['maxgain'] else 'NON'} ; erreurs R_J − S_N) ; RACCORD OUVERT (gain maximal ⟹ domination).",
 "• Réserve : panneau 4 = canal BRUT normalisé ; panneau 1 = canal J de comptage ; les gains du canal brut n'expliquent pas les erreurs du canal de comptage."]
def textbox(ax, lines, fs=9.2, wrap=46):
    ax.axis("off"); y = 0.995
    for i, l in enumerate(lines):
        if i == 0:
            ax.text(0.0, y, l, fontsize=12, fontweight="bold", va="top", transform=ax.transAxes); y -= 0.035; continue
        if not l: continue
        wl = textwrap.wrap(l, wrap, subsequent_indent="  ")
        ax.text(0.0, y, "\n".join(wl), fontsize=fs, va="top", transform=ax.transAxes, linespacing=1.25)
        y -= (len(wl) * 0.0165 + 0.02) * (fs / 9.2) * 1.0
    ax.add_patch(Rectangle((-0.02, 0), 1.04, 1.0, transform=ax.transAxes, fill=False, ec="#555", lw=1, clip_on=False))

def xticks_top(ax, xs):
    sec = ax.secondary_xaxis("top", functions=(np.exp, np.log))
    sec.set_xticks(xs); sec.set_xticklabels([f"{v:g}" for v in xs], fontsize=8); sec.set_xlabel("x", fontsize=8, labelpad=1)
    return sec

def draw_1a(ax, axb):
    ax.step(UG, PIG - LIG, where="mid", color="#222", lw=1.0)
    ax.axhline(0, color="#999", lw=.6)
    ax.set_ylabel(r"$\pi(x)-\mathrm{li}(x)$", fontsize=9)
    ax.set_title("1a · déficit exact $\\pi(x)-\\mathrm{li}(x)$ (li de Riemann, valeur principale ; $\\pi$ au milieu des sauts) — objet distinct du canal J ci-dessous", fontsize=9.5, loc="left", pad=24)
    for p in PRL:
        if p > XMAX: break
        axb.vlines(math.log(p), 0, 0.5, color="#555", lw=.5)
    for e in EV:
        if e["p"] > 100: break
        if e["a"] is not None:
            axb.text(math.log(e["p"]) + .5 * e["L"], 0.72, str(e["g"]), color=CLC[e["a"]], fontsize=6.3, ha="center", va="center")
    axb.set_ylim(0, 1); axb.set_yticks([]); axb.set_ylabel("premiers", fontsize=8, rotation=0, ha="right", va="center")
    axb.text(0.995, 0.95, "ticks : premiers $p\\leq 10^4$ ; chiffres : écart $g_r$ pour $p\\leq 100$ (couleur = classe $a_r$ : 0 bleu, 2 orange, 4 vert)",
             transform=axb.transAxes, ha="right", va="top", fontsize=7)

def draw_1b(ax, u, RJv, SNv, zoom=False):
    ax.plot(u, SNv[300], color=BLACK, lw=.8, label="somme tronquée aux 300 premiers zéros $S_{300}$")
    ax.plot(u, SNv[100], color=GREY, lw=.9, label="somme tronquée aux 100 premiers zéros $S_{100}$")
    ax.plot(u, SNv[15], color="#333", lw=1.1, ls="-.", label="somme tronquée aux 15 premiers zéros $S_{15}$")
    ax.plot(u, SNv[3], color="#333", lw=1.1, ls="--", label="somme tronquée aux 3 premiers zéros $S_{3}$")
    ax.plot(u, SNv[1], color=ZC[0], lw=1.6, label="somme tronquée au premier zéro $S_{1}$ (couleur du zéro 1)")
    ax.plot(u, RJv, color=BLACK, lw=2.6, ls=":", label=r"cible $R_J=J_0-\mathrm{li}+\log 2-\int_x^\infty\frac{dt}{t(t^2-1)\log t}$")
    ax.axhline(0, color="#999", lw=.5)
    ax.set_ylabel("canal J (comptage)", fontsize=9)
    ax.set_title("1b · canal pondéré $J_0$ (milieu des sauts) : cible corrigée $R_J=-\\sum_\\rho \\mathrm{li}(x^\\rho)$ et sommes tronquées $S_N=-2\\sum_{n\\leq N}m_n\\,\\mathrm{Re}\\,\\mathrm{li}(x^{\\rho_n})$, "
                 "$\\mathrm{li}(x^\\rho)=\\mathrm{Ei}(\\rho\\log x)$ branche principale ($\\mathrm{Im}\\,\\rho u=Tu>0$, coupure non franchie)", fontsize=9, loc="left")
    ax.legend(fontsize=7, loc="upper left", ncol=2, framealpha=.9)
def draw_1c(ax, u, RJv, SNv):
    sty = {1: dict(color=ZC[0], lw=1.2), 3: dict(color="#333", ls="--", lw=1), 15: dict(color="#333", ls="-.", lw=1),
           100: dict(color=GREY, lw=.9), 300: dict(color=BLACK, lw=.8)}
    for N in NSUM:
        ax.plot(u, RJv - SNv[N], label=f"$R_J-S_{{{N}}}$", **sty[N])
    ax.axhline(0, color="#999", lw=.5); ax.set_ylabel("erreur", fontsize=9)
    ax.set_title("1c · erreurs $R_J-S_N$ (somme tronquée aux $N$ premiers zéros), $N=1,3,15,100,300$", fontsize=9, loc="left")
    ax.legend(fontsize=7, ncol=5, loc="upper left")

def draw_2a(ax):
    for n in range(NZ):
        ax.plot(UG, JN[n], color=ZC[n], lw=.8)
    ax.axhline(0, color="#999", lw=.5); ax.set_ylabel("canal J", fontsize=9)
    ax.set_title("2a · contribution au comptage $j_n(x)=-2m_n\\,\\mathrm{Re}\\,\\mathrm{li}(x^{\\rho_n})$, zéros 1 à 15 (une couleur par zéro)", fontsize=9, loc="left")

def draw_2b(ax, u, X, zoom=False):
    for n in range(NZ):
        t = TS[n]
        A = 2 * MULT * X ** (BETA - .5) / abs(RHO[n])
        c = -A * np.cos(t * u - PHI[n])
        ax.plot(u, c, color=ZC[n], lw=.8 if not zoom else 1.0)
        ax.axhline(A[0], color=ZC[n], lw=.7, ls=":"); ax.axhline(-A[0], color=ZC[n], lw=.7, ls=":")
    ax.set_ylabel("canal brut normalisé", fontsize=9)
    ax.set_title("2b · contribution instantanée $c_n(x)=-(2m_nx^{\\beta-1/2}/|\\rho_n|)\\cos(T_n\\log x-\\varphi_n)$ (traits pleins) et enveloppe $A_n=2m_nx^{\\beta-1/2}/|\\rho_n|$ (pointillés, $\\pm A_n$) — "
                 "canal BRUT normalisé par $\\sqrt{x}$, terme brut $x^\\rho/\\rho$ (≠ terme lissé)", fontsize=9, loc="left")

def draw_3a(ax, u0, u1, zoom):
    ctab = CONTZ if zoom else CONT
    ks1, lc1 = ctab[1]
    # cellules du zéro 1 (ou de chaque zéro en zoom)
    nrange = range(1, NZ + 1) if zoom else [1]
    for n in nrange:
        t, ph = TS[n - 1], PHI[n - 1]
        kmin = int(math.floor((t * u0 - ph) / math.pi)) - 1; kmax = int(math.ceil((t * u1 - ph) / math.pi)) + 1
        for k in range(kmin, kmax + 1):
            a, b = (ph + k * math.pi) / t, (ph + (k + 1) * math.pi) / t
            if k % 2 == 0 and b > u0 and a < u1:
                if zoom: ax.add_patch(Rectangle((max(a, u0), n - .45), min(b, u1) - max(a, u0), .9, fc=ZC[n - 1], alpha=.17, lw=0, zorder=0))
                else: ax.axvspan(max(a, u0), min(b, u1), color=ZC[0], alpha=.10, lw=0, zorder=0)
    for n in range(1, NZ + 1):
        ks, lc = ctab[n]
        ax.plot(lc, np.full(len(lc), n), "|", color=ZC[n - 1], ms=6 if zoom else 7, mew=1.0 if not zoom else 1.4)
    for p in PRL:
        if p > (math.exp(u1) if zoom else 100): break
        if math.log(p) >= u0: ax.axvline(math.log(p), color="#444", lw=.4 if not zoom else .6, alpha=.5, zorder=0)
    ax.set_ylim(NZ + .8, 0); ax.set_yticks(range(1, NZ + 1)); ax.set_yticklabels([str(n) for n in range(1, NZ + 1)], fontsize=7); ax.set_ylabel("rang du zéro $n$", fontsize=9)
    for tl, col in zip(ax.get_yticklabels(), ZC): tl.set_color(col)
    # annotation W_1
    ks, lc = ctab[1]
    if len(lc) >= 3:
        i = 1 if zoom else 2
        a, b = lc[i], lc[i + 1]
        ax.annotate("", xy=(b, 0.35), xytext=(a, 0.35), arrowprops=dict(arrowstyle="<->", color=ZC[0], lw=1.3), annotation_clip=False)
        ax.text((a + b) / 2, 0.62, f"$W_1=\\pi/T_1={math.pi/TS[0]:.4f}$", color=ZC[0], fontsize=8, ha="center", va="bottom",
                bbox=dict(fc="white", ec="none", alpha=.85, pad=1))
    ax.set_title("3a · contacts authentiques $\\log C_{n,k}=(\\varphi_n+k\\pi)/T_n$ (marqueurs ; une ligne par zéro) ; "
                 + ("cellules $[\\log C_{n,k},\\log C_{n,k+1}[$ alternées de chaque zéro ; " if zoom else "cellules du zéro 1 (bandes alternées) ; ")
                 + "lignes verticales grises = premiers $p\\leq 100$"+("" if zoom else " (non tracés au-delà)")+"", fontsize=9, loc="left")

def draw_3b(ax, u0, u1, zoom):
    pmax = math.exp(u1)
    for e in EV:
        if e["q"] > pmax * 1.0001 and zoom: break
        a, b = math.log(e["p"]), math.log(e["q"])
        h = TS[0] * e["L"]
        ax.add_patch(Rectangle((a, 0), b - a, h, fc=TRC[e["tr"]], ec="#333" if zoom else "none", lw=.4,
                               hatch="//" if e["tr"] == "sans état" else None, alpha=.95))
        if zoom:
            txt = f"g={e['g']}\nL={e['L']:.3f}\n$\\Delta\\theta$={h:.2f}"
            if e["m"] is not None: txt += f"\n{e['tr']} m={e['m']}"
            ax.text((a + b) / 2, h + .15, txt, fontsize=6.6, ha="center", va="bottom")
    ax.set_xlim(u0, u1)
    hm = max(TS[0] * e["L"] for e in EV if math.log(e["q"]) <= u1 and math.log(e["p"]) >= u0)
    ax.set_ylim(0, hm * (1.9 if zoom else 1.12))
    ax.set_ylabel("$\\Delta\\theta_{1,r}=T_1L_r$", fontsize=9)
    ax.set_title("3b · événements premiers $p_r\\to p_{r+1}$ : bande $[\\log p_r,\\log p_{r+1}]$, hauteur = avance de PHASE $\\Delta\\theta_{1,r}=T_1\\log(p_{r+1}/p_r)$ (pas une progression de hauteur), "
                 "$g_r=6m_r+a_r$ ; couleur = transition", fontsize=9, loc="left")
    ax.legend(handles=[Patch(fc=TRC["AA"], label="AA (maintien A)"), Patch(fc=TRC["BB"], label="BB (maintien B)"), Patch(fc=TRC["AB"], label="AB"),
                       Patch(fc=TRC["BA"], label="BA"), Patch(fc=TRC["sans état"], hatch="//", label="p = 2, 3 : sans état mod 6")],
              fontsize=7, ncol=5, loc="upper right")

def draw_3c(ax, u0, u1, zoom):
    rowy = {12: 2, 24: 1, 36: 0}
    for W, blocks in WIN.items():
        for i, b in enumerate(blocks):
            a, c = math.log(b["pa"]), math.log(b["pb"])
            if a > u1 or c < u0 or (zoom and W != 12) or (zoom and i > 0): continue
            col = ["#4e79a7", "#9ecae1"][i % 2]
            ax.add_patch(Rectangle((a, rowy[W] - .35), c - a, .7, fc=col, ec="#223", lw=.5))
            if zoom or i < 4 or (W == 36 and i < 8):
                ax.text((a + c) / 2, rowy[W], (f"L={b['L']:.3f} ≥ {b['floor']:.3f} ; AB−BA={b['nAB']-b['nBA']:+d} ; p_a={b['pa']}→p_b={b['pb']}" if zoom else f"L={b['L']:.2f}"),
                        fontsize=7 if zoom else 6, ha="center", va="center")
    ax.set_ylim(-.6, 2.6); ax.set_yticks([2, 1, 0]); ax.set_yticklabels(["12", "24", "36"], fontsize=8)
    ax.set_ylabel("fenêtre $W$", fontsize=9); ax.set_xlim(u0, u1)
    ax.set_title("3c · fenêtres de 12, 24, 36 événements : blocs consécutifs $[a,a+W)$, $a=2+Wk$ (premier bloc : $p_a=5$), sans sélection ; "
                 "$L=\\log(p_b/p_a)\\geq\\log(1+3W/p_a)$ et $|N_{AB}-N_{BA}|\\leq 1$ vérifiés sur tous les blocs", fontsize=9, loc="left")

def draw_4(fig, spec):
    gs = GridSpecFromSubplotSpec(1, 3, subplot_spec=spec, width_ratios=[1.25, 1.25, 1.0], wspace=.28)
    a4, b4, c4 = fig.add_subplot(gs[0]), fig.add_subplot(gs[1]), fig.add_subplot(gs[2])
    w = .27
    a4.bar(GAIN_RANKS - w, E, w, color="#555", label="$E_n=\\|c_n\\|^2$")
    a4.bar(GAIN_RANKS, I, w, color="#c9c9c9", ec="#555", hatch="//", label="$I_n=\\langle r_n,c_n\\rangle$")
    a4.bar(GAIN_RANKS + w, D, w, color=ZC[:15], ec="#222", lw=.4)
    a4.plot([], [], "s", color=ZC[0], label="$D_n=E_n+2I_n$ (couleur du zéro $n$)")
    a4.axhline(0, color="#777", lw=.6); a4.set_xticks(GAIN_RANKS); a4.set_xlabel("rang $n$ (zéro)", fontsize=9)
    a4.legend(fontsize=7.5, loc="upper right")
    a4.set_title("4a · gains par rang — canal BRUT normalisé, support 16 premiers (2..53), 15 membres", fontsize=9, loc="left")
    a4.text(.99, .62, f"contrôle 100 / 300 premiers :\nprémisse $D_n\\leq D_1$ : {'OUI' if S100['maxgain'] else 'NON'} / {'OUI' if S300['maxgain'] else 'NON'}\n"
            f"rangs $I_n<I_1$ (100) : {len(S100['rI'])} rangs {S100['rI'][:6]}…\nrangs $I_n<I_1$ (300) : {len(S300['rI'])} rangs {S300['rI'][:6]}…",
            transform=a4.transAxes, ha="right", va="top", fontsize=7.2, bbox=dict(fc="white", ec="#888", lw=.6, alpha=.92))
    a4.set_ylim(min(I.min(), 0) * 1.15, max(E.max(), D.max()) * 1.9)
    # 4b
    nn = GAIN_RANKS[1:]
    b4.plot(nn, (E[0] - E)[1:], "o-", color="#444", label="$E_1-E_n$ (énergie propre)")
    b4.plot(nn, (2 * (I - I[0]))[1:], "s--", color="#b15928", label="$2(I_n-I_1)$ (interactions)")
    b4.plot(nn, d1[1:], "^-", color="#000", lw=2, label="$D_1-D_n=(E_1-E_n)-2(I_n-I_1)$")
    b4.axhline(0, color="#777", lw=.8)
    for n in S16["rI"]:
        b4.annotate(f"$I_{{{n}}}<I_1$", (n, 2 * (I[n - 1] - I[0])), xytext=(0, -16), textcoords="offset points", fontsize=7.5, ha="center", arrowprops=dict(arrowstyle="-", lw=.6))
    b4.text(.99, .03, "rangs avec $D_n>D_1$ : " + (str(S16["rD"]) if S16["rD"] else "aucun (premier gain maximal observé)"), transform=b4.transAxes, ha="right", fontsize=7.5)
    b4.set_xticks(nn); b4.set_xlabel("rang $n$", fontsize=9); b4.legend(fontsize=7.5, loc="upper left")
    b4.set_title("4b · décomposition de l'avantage du premier : $D_1-D_n$ = part propre + part interactions", fontsize=9, loc="left")
    # 4c
    vm = np.max(np.abs(CM))
    from matplotlib.colors import SymLogNorm
    im = c4.imshow(CM, cmap="RdBu_r", norm=SymLogNorm(linthresh=.004, vmin=-vm, vmax=vm), origin="upper")
    for n in range(15):
        for j in range(n):
            c4.text(j, n, f"{PH[n, j]*100:.1f}", fontsize=4.6, ha="center", va="center", color="#111")
    c4.set_xticks(range(15)); c4.set_xticklabels(range(1, 16), fontsize=6.5); c4.set_yticks(range(15)); c4.set_yticklabels(range(1, 16), fontsize=6.5)
    plt.colorbar(im, ax=c4, fraction=.045, pad=.02).ax.tick_params(labelsize=7)
    c4.set_title("4c · $\\langle c_n,c_j\\rangle$ (canal brut normalisé, support 16 premiers) ;\nchiffres sous la diagonale : $(\\varphi_n-\\varphi_j)\\times10^{2}$ rad", fontsize=8.5, loc="left")
    return a4, b4, c4

QUESTION = "Quelle part de l'avantage du premier zéro vient de son amplitude, et quelle part vient des phases et des événements premiers ?"

# ---- planche complète
fig = plt.figure(figsize=(26, 19.5))
fig.suptitle("Contributions des zéros et reconstruction du reste arithmétique (E180)", fontsize=18, fontweight="bold", y=.999)
fig.text(.5, .967, "Question centrale : " + QUESTION, ha="center", fontsize=12.5, style="italic",
         bbox=dict(fc="#f3f3f3", ec="#888", boxstyle="round,pad=.3"))
outer = GridSpec(1, 3, figure=fig, width_ratios=[3.4, 17.6, 4.2], left=.012, right=.992, top=.895, bottom=.045, wspace=.035)
axL = fig.add_subplot(outer[0]); axR = fig.add_subplot(outer[2])
textbox(axL, LEFT, 9.3, 40); textbox(axR, RIGHT(), 9.3, 42)
hr = [1.5, .35, 1.9, 1.0, 1.35, 1.5, 1.8, 1.15, .75, 3.2]
cg = GridSpecFromSubplotSpec(len(hr), 1, subplot_spec=outer[1], height_ratios=hr, hspace=.75)
a1a = fig.add_subplot(cg[0]); a1p = fig.add_subplot(cg[1], sharex=a1a); a1b = fig.add_subplot(cg[2], sharex=a1a); a1c = fig.add_subplot(cg[3], sharex=a1a)
a2a = fig.add_subplot(cg[4], sharex=a1a); a2b = fig.add_subplot(cg[5], sharex=a1a)
a3a = fig.add_subplot(cg[6], sharex=a1a); a3b = fig.add_subplot(cg[7], sharex=a1a); a3c = fig.add_subplot(cg[8], sharex=a1a)
draw_1a(a1a, a1p); draw_1b(a1b, UG, RJ, SN); draw_1c(a1c, UG, RJ, SN); draw_2a(a2a); draw_2b(a2b, UG, XG)
draw_3a(a3a, U0, U1, False); draw_3b(a3b, U0, U1, False); draw_3c(a3c, U0, U1, False)
a1a.set_xlim(U0, U1); xticks_top(a1a, [2, 5, 10, 30, 100, 300, 1000, 3000, 10000])
for ax in (a1a, a1p, a1b, a1c, a2a, a2b, a3a, a3b):
    ax.tick_params(labelbottom=False, labelsize=8)
a3c.tick_params(labelsize=8); a3c.set_xlabel("$u=\\log x$ (axe commun aux panneaux 1 à 3 ; $x\\in[2,10^4]$)", fontsize=10)
# légende commune des couleurs de zéros
fig.legend(handles=[Line2D([], [], color=ZC[n], lw=3, label=f"zéro {n+1} ($T$={TS[n]:.2f})") for n in range(15)],
           loc="upper center", bbox_to_anchor=(.5, .958), ncol=15, fontsize=7.2, frameon=False, handlelength=1.2, columnspacing=.8)
# titre du panneau 4 + 4abc
draw_4(fig, cg[9])
# bandeau panneau 4 : réserve
fig.text(.5, .0075, "Panneau 4 : canal BRUT normalisé par √x, support 16 premiers ; panneau 1 : canal J de comptage. Les gains du canal brut n'expliquent pas les erreurs du canal de comptage. "
         "Aucun zéro synthétique. Panneaux 1 à 3 : zéros 1 à 15 (couleurs) ; contrôles à 100 et 300 zéros en gris/noir.", ha="center", fontsize=9)
fig.savefig(os.path.join(HERE, "e180_zero_contributions_plate_full.png"), dpi=160)
plt.close(fig)

# ---- zoom
fig = plt.figure(figsize=(26, 18))
fig.suptitle("Contributions des zéros et reconstruction du reste arithmétique (E180) — agrandissement des quinze premiers raccords, $p_1..p_{15}=2..47$, $u\\in[\\log 2,\\log 53]$", fontsize=16, fontweight="bold", y=.992)
fig.text(.5, .962, "Question centrale : " + QUESTION, ha="center", fontsize=12, style="italic", bbox=dict(fc="#f3f3f3", ec="#888", boxstyle="round,pad=.3"))
hz = [1.9, 1.8, 2.4, 2.3, .7, 3.0]
gz = GridSpec(len(hz), 1, figure=fig, height_ratios=hz, left=.04, right=.972, top=.925, bottom=.05, hspace=.6)
z1 = fig.add_subplot(gz[0]); z2 = fig.add_subplot(gz[1], sharex=z1); z3 = fig.add_subplot(gz[2], sharex=z1)
z4 = fig.add_subplot(gz[3], sharex=z1); z5 = fig.add_subplot(gz[4], sharex=z1)
draw_1b(z1, UZ, RJZ, SNZ, True)
for p in PRL:
    if p <= 53: z1.axvline(math.log(p), color="#aaa", lw=.5, zorder=0)
draw_2b(z2, UZ, XZ, True)
for p in PRL:
    if p <= 53: z2.axvline(math.log(p), color="#aaa", lw=.5, zorder=0)
draw_3a(z3, UZ0, UZ1, True); draw_3b(z4, UZ0, UZ1, True); draw_3c(z5, UZ0, UZ1, True)
z1.set_xlim(UZ0, UZ1)
for ax in (z1, z2, z3, z4): ax.tick_params(labelbottom=False, labelsize=8)
z5.tick_params(labelsize=8); z5.set_xlabel("$u=\\log x$ ; ticks = $\\log p$ pour $p=2,3,5,\\dots,53$", fontsize=10)
z1.legend(fontsize=7, loc="upper left", ncol=3, framealpha=.9)
fig.legend(handles=[Line2D([], [], color=ZC[n], lw=3, label=f"zéro {n+1}") for n in range(15)], loc="upper center", bbox_to_anchor=(.5, .949), ncol=15, fontsize=8, frameon=False)
draw_4(fig, gz[5])
fig.text(.5, .008, "Panneau 4 (canal BRUT normalisé, support 16 premiers) inchangé par rapport à la planche ; panneau 1b : canal J de comptage ; les gains du canal brut n'expliquent pas les erreurs du canal de comptage.", ha="center", fontsize=9)
fig.savefig(os.path.join(HERE, "e180_zero_contributions_plate_zoom15.png"), dpi=160)
plt.close(fig)

# ------------------------------------------------------------------ output.md
DUR = time.time() - T0
o = []
P = o.append
P("# E180 — Contributions des zéros et reconstruction du reste arithmétique")
P("")
P(f"Script : `e180_zero_contributions_plate.py` ; durée totale {DUR:.1f} s (dont Ei complexe, 300 zéros × {NG} points : {T_EI:.1f} s) ; "
  f"Python {platform.python_version()}, numpy {np.__version__}, mpmath {mp.__version__}, matplotlib {matplotlib.__version__}.")
P("Zéros : hauteurs publiées d'Odlyzko (300 premiers), β = 1/2, m_n = 1 ; aucun zéro synthétique. Grille : "
  f"{NG} points en u de log 2 à log 10⁴ (mpmath dps = 20) ; zoom : {NZG} points de log 2 à log 53.")
P("")
P("## Contrôles")
P(""); [P(l) for l in LOG]; P("")
P("## Panneau 1 — canal J de comptage : R_J − S_N")
P("")
P("R_J = J₀ − li + log 2 − ∫_x^∞ dt/(t(t²−1)log t) (identité de la formule explicite de Riemann réarrangée, sommation sur tous les zéros) ; "
  "S_N somme tronquée aux N premiers zéros avec li(x^ρ) = Ei(ρ log x) (branche principale, Im(ρu) > 0). Convention du milieu des sauts pour J₀.")
P("")
P(f"RMS(R_J) sur la grille = {RJ_RMS:.5f} ; max |R_J| = {np.max(np.abs(RJ)):.5f}")
P("")
P("| N | max abs(R_J − S_N) | RMS | médiane abs |")
P("|---|---|---|---|")
for N in NSUM: P(f"| {N} | {STAT[N][0]:.5f} | {STAT[N][1]:.5f} | {STAT[N][2]:.5f} |")
P("")
P(f"Sensibilité à la troncature (S_300 − S_100) : max abs = {np.max(np.abs(SENS)):.5f}, RMS = {np.sqrt(np.mean(SENS**2)):.5f}.")
P("")
P("Portée : identité démontrée (formule explicite, dérivée de Ei) ; la série converge conditionnellement, une somme tronquée est lissée aux sauts de J₀ ; "
  "les erreurs mesurées sont des OBSERVATIONS NUMÉRIQUES sur x ∈ [2, 10⁴], aucune borne uniforme n'en découle. 1a (π − li) n'est pas reconstruit.")
P("")
P("## Panneau 3 — fenêtres (blocs consécutifs à partir du rang a = 2, p = 5)")
P("")
P("Δθ_{n,r} = T_n L_r est une avance de PHASE (L_r = log(p_{r+1}/p_r)), pas une progression de hauteur.")
P("")
for W, bl in WIN.items():
    P(f"Fenêtres de {W} : {len(bl)} blocs complets dans x ≤ 10⁴. Premiers blocs :")
    P(""); P("| a | p_a → p_b | L = log(p_b/p_a) | plancher log(1+3W/p_a) | AA | BB | #AB | #BA |"); P("|---|---|---|---|---|---|---|---|")
    for b in bl[:5]: P(f"| {b['a']} | {b['pa']} → {b['pb']} | {b['L']:.5f} | {b['floor']:.5f} | {b['nAA']} | {b['nBB']} | {b['nAB']} | {b['nBA']} |")
    P("")
P("## Panneau 4 — canal BRUT normalisé, support fixé (16 premiers 2..53, 15 membres)")
P("")
P("Conventions E178 : r_n = R − Σ_{j≤n} c_j, E_n = ‖c_n‖², I_n = ⟨r_n, c_n⟩, D_n = ‖r_{n−1}‖² − ‖r_n‖² = E_n + 2I_n. Identité démontrée (algèbre) ; valeurs = calcul.")
P(""); P("| n | T_n | E_n | I_n | D_n | E_1−E_n (énergie propre) | 2(I_1−I_n) (interactions) | D_1−D_n | part propre (E_1−E_n)/(D_1−D_n) |"); P("|---|---|---|---|---|---|---|---|---|")
for k in range(15):
    sh = "—" if k == 0 or abs(d1[k]) < 1e-12 else f"{share[k]:.3f}"
    P(f"| {k+1} | {TS[k]:.4f} | {E[k]:.5f} | {I[k]:.5f} | {D[k]:.5f} | {own[k]:.5f} | {inter[k]:.5f} | {d1[k]:.5f} | {sh} |")
P("")
P("Décomposition D_1 − D_n = (E_1 − E_n) + 2(I_1 − I_n) : part « énergie propre » et part « interactions » ci-dessus (colonnes 6 et 7).")
P("")
P("### Réponse à la question centrale, en chiffres (support 16 premiers, canal brut normalisé ; observation numérique)")
P("")
P(f"- part médiane de E_1 − E_n dans D_1 − D_n (rangs n = 2..15) : {MED_SHARE:.3f} (rapport signé ; instable quand D_1 − D_n est petit) ;")
P(f"- part médiane de |E_1 − E_n| / (|E_1 − E_n| + |2(I_1 − I_n)|) (rangs 2..15) : {MED_SHARE_ABS:.3f} ;")
P(f"- E_n ≤ E_1 à tous les rangs 2..15 : {bool(np.all(E[1:] <= E[0]))} ; rangs avec I_n < I_1 : {S16['rI']} ; rangs avec D_n > D_1 : {S16['rD'] or 'aucun'}.")
P(f"- amplitudes : E_1 / E_n pour n = 2, 3, 15 : {E[0]/E[1]:.2f}, {E[0]/E[2]:.2f}, {E[0]/E[14]:.2f} (|ρ_n|² croissant ; E_n est une somme de c_n(x_i)², pas |ρ_n|⁻² seul).")
P("")
P("Portée : « le premier raffine le plus » est observé (D_n ≤ D_1) ; l'avantage se décompose exactement en énergie propre (amplitude, phases d'échantillonnage sur le support) et interactions "
  "(corrélations de phase avec le reste) ; aucune dérivation de D_n ≤ D_1 n'est donnée, la prémisse reste une hypothèse explicite. "
  "RACCORD OUVERT : gain maximal ⟹ domination ponctuelle, NON DÉMONTRÉ.")
P("")
P("### Contrôles 100 / 300 premiers (mêmes conventions, support = autant de premiers que de membres)")
P("")
for lab, G, S in (("100 premiers / 100 membres", G100, S100), ("300 premiers / 300 membres", G300, S300)):
    K = G["K"]
    P(f"**{lab}** : premier gain maximal (D_n ≤ D_1 ∀ n ≥ 2) : {'OUI' if S['maxgain'] else 'NON'} ; rangs avec I_n < I_1 : {len(S['rI'])} rangs "
      f"{S['rI'] if len(S['rI']) < 30 else S['rI'][:30]}{'…' if len(S['rI']) >= 30 else ''} ; rangs avec D_n > D_1 : {S['rD'] or 'aucun'} ; rangs avec E_n > E_1 : {S['rE'] or 'aucun'}.")
    P("")
    P("| n | E_n | I_n | D_n | D_1−D_n |"); P("|---|---|---|---|---|")
    for n in list(range(1, 11)) + [20, 50, K]:
        k = n - 1; P(f"| {n} | {G['E'][k]:.5f} | {G['I'][k]:.5f} | {G['D'][k]:.5f} | {G['D'][0]-G['D'][k]:.5f} |")
    P("")
P("Rangs avec I_n < I_1 (récapitulatif) : 16 premiers : " + str(S16["rI"]) + " ; 100 : " + str(len(S100["rI"])) + " rangs ; 300 : " + str(len(S300["rI"])) + " rangs.")
P("")
P("## Matrice d'interactions ⟨c_n, c_j⟩ (n, j ≤ 15) et phases relatives")
P("")
P("Données complètes : `data/e180_interaction_matrix.csv`. Extrait (⟨c_n, c_j⟩, n, j ≤ 6) :")
P(""); P("| | " + " | ".join(str(j + 1) for j in range(6)) + " |"); P("|---|" + "---|" * 6)
for n in range(6): P(f"| {n+1} | " + " | ".join(f"{CM[n, j]:.4f}" for j in range(6)) + " |")
P("")
P("## Réserve de canal")
P("")
P("Panneau 1 (canal J de comptage : J₀, li, Ei) et panneau 4 (canal brut normalisé : ψ₀ − fond, c_n = −2 Re(x^ρ/ρ)/√x) sont deux canaux distincts. "
  "Les gains du canal brut n'expliquent pas les erreurs R_J − S_N du canal de comptage. Le terme brut x^ρ/ρ (panneaux 2b, 4) n'est pas le terme lissé ni li(x^ρ).")
P("")
P("## Portée de chaque résultat")
P("")
P("- IDENTITÉ DÉMONTRÉE : D = E + 2I ; D_1 − D_n = (E_1 − E_n) − 2(I_n − I_1) ; contacts log C_{n,k} = (φ + kπ)/T, W = π/T, cos(T log C − φ) = (−1)^k ; d/du Ei(ρu) = e^{ρu}/u ; R_J = −Σ_ρ li(x^ρ) (formule explicite).")
P("- OBSERVATION NUMÉRIQUE : premier gain maximal sur les supports de 16/100/300 premiers ; erreurs R_J − S_N ; part médiane de l'énergie propre ; fenêtres 12/24/36 (plancher, verrou vérifiés sur tous les blocs jusqu'à 10⁴).")
P("- RACCORD OUVERT : gain maximal ⟹ domination ponctuelle (non démontré) ; ancre ON non compilée ; domination ⟹ RH compilée. Ce fichier ne démontre pas RH.")
P("")
P("## Fichiers")
P("")
P("`e180_zero_contributions_plate_full.png`, `e180_zero_contributions_plate_zoom15.png`, `data/e180_truncated_sums.csv`, `data/e180_gains_support16.csv`, `data/e180_interaction_matrix.csv`, `data/e180_contacts_events.csv`.")
open(os.path.join(HERE, "e180_zero_contributions_plate_output.md"), "w").write("\n".join(o) + "\n")
print("\n".join(LOG)); print(f"durée {DUR:.1f} s")
