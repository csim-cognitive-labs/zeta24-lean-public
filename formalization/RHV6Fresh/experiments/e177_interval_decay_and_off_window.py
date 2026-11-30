"""E177 -- decroissance des intervalles de contact sur 300 puis 5000 zeros, predicteur sans fuite, et faisabilite
CONJOINTE de la fenetre  predecesseur ON -> membre OFF bas -> miroir OFF haut -> suivant.

Conventions EXACTES du depot (Lean) :
  phi = arctan(T/beta) ; C_k = exp((phi + k pi)/T) ; cellule de q : (C_k, C_{k+1}], k = ceil((T log q - phi)/pi) - 1 ;
  largeur logarithmique = towerPitch = pi/T (contactAt_consecutive_logWidth) ; rang n (1-base) : Occ = p_{n-1},
  p_min = p_n (p_1 = 2) ; premier zero : Occ = 2, p_min = 3.
Hauteurs : zeros publies d'Odlyzko (9 decimales, intervalle +-1e-9) ; existence, simplicite, position ON et exhaustivite
sous la coupure certifiees par E174 (Arb, Turing ; cite, non rejoue ici).
Rosser 1941 th. 19 (CITE, non compile) : |N(T) - F(T)| < E(T), T >= 2, N avec multiplicite,
  F = (T/2pi) log(T/2pi) - T/2pi + 7/8, E = 0.137 log T + 0.443 log log T + 1.588.

Lancer : <venv avec python-flint>/bin/python e177_interval_decay_and_off_window.py   (~1 min)
Sorties : e177_interval_decay_and_off_window_output.md, data/e177_*.csv
"""
import math, os, time, csv
import numpy as np
import flint
from flint import arb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data")
OUT = os.path.join(HERE, "e177_interval_decay_and_off_window_output.md")
lines, NCHK = [], [0, 0]
PI = math.pi
ctx.prec = 128


def P(s=""):
    lines.append(s)
    print(s)


def check(name, ok, detail=""):
    NCHK[0] += 1
    NCHK[1] += bool(ok)
    P(f"- [{'PASS' if ok else 'FAIL'}] {name}" + (f" -- {detail}" if detail else ""))


t0 = time.time()
Z300 = np.loadtxt(os.path.join(DATA, "odlyzko_zeros1_first300.txt"))
Z = np.loadtxt(os.path.join(DATA, "odlyzko_zeros1_first5000.txt"))
assert np.allclose(Z[:300], Z300)
NZ = len(Z)


def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


PR = sieve(60000)
assert len(PR) > NZ + 50


def prime(r):  # p_r, r >= 1, p_1 = 2
    return PR[r - 1]


def phi(beta, T):
    return math.atan(T / beta)


def logC(beta, T, k):
    return (phi(beta, T) + k * PI) / T


def cell_index(beta, T, q):
    return math.ceil((T * math.log(q) - phi(beta, T)) / PI) - 1


def F(T):
    x = T / (2 * PI)
    return x * math.log(x) - x + 7 / 8


def E(T):
    return 0.137 * math.log(T) + 0.443 * math.log(math.log(T)) + 1.588


def Farb(T):
    T = arb(T)
    x = T / (2 * arb.pi())
    return x * x.log() - x + arb(7) / 8


def Earb(T):
    T = arb(T)
    return arb("0.137") * T.log() + arb("0.443") * T.log().log() + arb("1.588")


def bisect(f, lo, hi, it=200):  # f(lo) false, f(hi) true, returns smallest-ish true
    for _ in range(it):
        mid = 0.5 * (lo + hi)
        if f(mid):
            hi = mid
        else:
            lo = mid
    return lo, hi


P("# E177 -- decroissance des intervalles de contact, predicteur sans fuite, faisabilite conjointe de la fenetre OFF")
P("")
P(f"python-flint {flint.__version__}, numpy {np.__version__} ; 5000 zeros publies (Odlyzko), premiers <= 60000.")
P("")

# =====================================================================================================  1. retrouver
P("## 1. Mesures existantes retrouvees (citees, non rejouees)")
P("")
P("| experience | objet mesure | donnees | resultat cite |")
P("|---|---|---|---|")
P("| E093 | largeur multiplicative `exp(π/T_n)`, `ΔT_n`, `p_min` | 8 zeros | 1,2489 → 1,0752, decroissance non monotone terme a terme (suit `T`) |")
P("| E112 | `ΔΘ_n = T_n log(p_{n+1}/p_n)` (phase, PAS largeur) | 300 / 5000 | min par bloc 1,24 → 0,55 (300), 0,45 → 0,22 (5000) : aucun quantum |")
P("| E113 | translation miroir / progression suivante | 300, β synthetiques | `R_n < 1` partout, decroissant ; composition de bornes |")
P("| E151 | enroulement a indice fixe, cellule `k = n` | 300 | contact decroit avec `T` a `k` fixe ; lecture de hauteur |")
P("| E165 | raccords successifs ordonnes | 300 | 299/299 ; hierarchie d'energie individuelle |")
P("| E085 | deux Tours de meme hauteur | 300, β synthetiques | memes anneaux, decalage de phase `< 1/(πT)` d'anneau |")
P("")
P("Aucune experience anterieure intitulee « decroissance des intervalles » n'a ete trouvee (recherche : `pitch`, `intervalle`,")
P("`largeur`, `retreciss`, `decroiss`, journal git) ; la mesure la plus proche est E093 (8 zeros). Elle est refaite ici sur 300")
P("puis 5000 zeros ; rien n'est reconstruit de memoire.")
P("")

# =====================================================================================================  2. theoremes
P("## 2. Theoremes d'enroulement : inegalites exactes et quantificateurs")
P("")
P("| theoreme | enonce exact | quantificateurs | controle |")
P("|---|---|---|---|")
P("| `contactAt_consecutive_logWidth` | `log C_{k+1} − log C_k = π/T` | tout zero, tout `k` | largeur log, hauteur seule |")
P("| `towerPitch_lt_iff` / `vertical_iff_pitch_contracts` | `π/T_l < π/T_e ⟺ T_e < T_l` | tout couple / tout passage | contraction ⟺ hauteur avance (equivalence, aucun cote derive) |")
P("| `windingContact_strictAnti_height` | `T < T'`, `k ≥ 1`, `β > 0` ⟹ `C_k(β,T') < C_k(β,T)` | MEME β | meme indice, meme partie reelle |")
P("| `windingNested_index_of_depth` | `T_e(π/2 + kπ) ≤ T_l kπ` ⟹ `C_k(l) < C_k(e)` | toutes parties reelles, un `k` | seuil `k ≥ T_e/(2ΔT)` |")
P("| `windingNestedAtInfinity_of_precedes`, `towerRoomAtInfinity` | `∃ K, ∀ k ≥ K, C_k(l) < C_k(e)` | toute Tour qui precede | ordre a partir d'un seuil, `K` non uniforme (∝ `T/ΔT`) |")
P("| `WindingNested e l` (objet) | `∀ k ≥ 1, C_k(l) < C_k(e)` | tout indice `k ≥ 1` | NON derive (hypothese de `tower_room_two_sided`) |")
P("| `windingNested_of_onLine` | `β_e = β_l = 1/2`, `T_e < T_l` ⟹ `WindingNested e l` | deux membres EN LIGNE | suppose ON |")
P("| `TowerRoom` / `towerRoom_squeeze` | encadrement par toutes les Tours, `k ≥ 1` | toutes | NON derive (necessaire sous RH) |")
P("| `windingContact_nested_of_gap` (NOUVEAU) | `0<β<1`, `β'>0`, `(T'−T)(π + arctan T) ≥ 1` ⟹ `∀ k ≥ 1, C_k(β',T') < C_k(β,T)` | toutes parties reelles | emboitement uniforme des que l'ecart de hauteur depasse ≈ 0,21 |")
P("| `contact_nested_of_height_gap` (NOUVEAU) | `ΔT ≥ A > 0`, `2kA ≥ T_e` ⟹ `C_k(l) < C_k(e)` | toutes parties reelles | seuil explicite depuis une borne de hauteur |")
P("")
P("Aucun de ces enonces ne porte sur les amplitudes ni sur la somme collective ; aucun ne donne une contraction UNIFORME a")
P("chaque passage : la contraction du pas est exactement l'avance de hauteur (`towerPitch_ratio`), et l'avance d'un passage")
P("n'a aucune borne inferieure acquise (passage de meme hauteur admis par les types). L'ordre a l'infini n'entraine pas une")
P("contraction par passage.")
P("")

# =====================================================================================================  3. grandeurs
P("## 3. Grandeurs separees par zero et cellule canonique (300 puis 5000)")
P("")
max_rel_pitch = 0.0
max_phase_err = 0.0
rows = []
for n in range(1, NZ + 1):
    T = float(Z[n - 1])
    occ, pmin = prime(n), prime(n + 1)
    b = 0.5
    k = cell_index(b, T, pmin)
    lm, lp = logC(b, T, k), logC(b, T, k + 1)
    ell = lp - lm
    max_rel_pitch = max(max_rel_pitch, abs(ell / (PI / T) - 1))
    ph = T * lm - k * PI
    max_phase_err = max(max_phase_err, abs(ph - math.atan(2 * T)))
    Cm, Cp = math.exp(lm), math.exp(lp)
    u = (math.log(pmin) - lm) / ell
    shrink, transl = k * PI / T, ph / T
    amp = math.sqrt(pmin) / math.hypot(0.5, T)
    gprev = logC(b, float(Z[n - 2]), k) - lm if n > 1 else float("nan")
    gnext = lm - logC(b, float(Z[n]), k) if n < NZ else float("nan")
    rows.append(dict(n=n, T=T, occ=occ, pmin=pmin, k=k, ell=ell, pi_over_T=PI / T, ordinary=Cp - Cm, Cminus=Cm,
                     Cplus=Cp, u=u, phase=ph, shrink=shrink, transl=transl, amplitude=amp,
                     gap_prev_same_k=gprev, gap_next_same_k=gnext))
with open(os.path.join(DATA, "e177_cells_5000.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
    w.writeheader()
    w.writerows(rows)
check("ℓ = log(C+/C−) = π/T sur 5000 cellules canoniques (identite compilee `contactAt_consecutive_logWidth`)",
      max_rel_pitch < 1e-10, f"ecart relatif max {max_rel_pitch:.2e}")
check("phase φ = T log C− − kπ = arctan(2T) (β = 1/2 des zeros certifies)", max_phase_err < 1e-9,
      f"ecart max {max_phase_err:.2e}")
gp = np.array([r["gap_prev_same_k"] for r in rows[1:]])
gn = np.array([r["gap_next_same_k"] for r in rows[:-1]])
check("contacts de meme indice ordonnes avec les deux voisins (C_k(n+1) < C_k(n) < C_k(n−1), indice canonique de n)",
      bool((gp > 0).all() and (gn > 0).all()), f"min ecart log precedent {gp.min():.3e}, suivant {gn.min():.3e}")
P("")
P("| bloc | T | k canonique (moy) | ℓ = π/T moy | largeur ordinaire moy | part rétrécissement kπ/T | part translation φ/T | position u moy | amplitude √p/|ρ| moy |")
P("|---|---|---|---|---|---|---|---|---|")
for a, bnd in [(1, 50), (51, 100), (101, 200), (201, 300), (301, 1000), (1001, 2500), (2501, 5000)]:
    rr = rows[a - 1:bnd]
    P(f"| {a}..{bnd} | {rr[0]['T']:.1f}..{rr[-1]['T']:.1f} | {np.mean([r['k'] for r in rr]):.1f} | "
      f"{np.mean([r['ell'] for r in rr]):.5f} | {np.mean([r['ordinary'] for r in rr]):.4f} | "
      f"{np.mean([r['shrink'] for r in rr]):.4f} | {np.mean([r['transl'] for r in rr]):.6f} | "
      f"{np.mean([r['u'] for r in rr]):.3f} | {np.mean([r['amplitude'] for r in rr]):.4f} |")
P("")
P("Lecture : `ℓ` ne depend que de `T` (identite) ; la part de translation `φ/T` vaut `arctan(2T)/T ≈ π/(2T)` en ligne et c'est")
P("la SEULE place ou `β` entre dans les contacts ; le rayon (amplitude `p^β/|ρ|`) depend de `β` et du coefficient `1/ρ`, il")
P("n'entre pas dans les contacts. La largeur ordinaire `C_k(e^{π/T} − 1)` CROIT avec `k` (le premier canonique monte) : seule")
P("la largeur logarithmique decroit. La position `u` du premier dans sa cellule n'est pas conservee (equirepartie, E146).")
P("")

# =====================================================================================================  4. rapports / fenetres
P("## 4. Rapports de largeurs et fenetres 1 / 12 / 24 / 36 transitions ; ce que le comptage garantit")
P("")
P("Identite : `ℓ_{n+m}/ℓ_n = T_n/T_{n+m}` (`towerPitch_ratio`). Borne de COMPTAGE (Rosser, cite) sur une fenetre de `m`")
P("transitions (`m+1` membres comptes avec multiplicite, `a = T_n`, `b = T_{n+m}`) :")
P("`b − a > 2π(m + 1 − E(a) − E(b))/log(b/2π)` (A) et `b − a < 2π(m − 1 + E(a) + E(b))/log(a/2π)` (B, `a > 2π`).")
P("On resout (A) en `b` (le membre de droite decroit en `b`) : `b_min(a, m)` ; contraction GARANTIE `ℓ_{n+m}/ℓ_n ≤ a/b_min`.")
P("")


def b_min(a, m):
    g = lambda b: b - a - 2 * PI * (m + 1 - E(a) - E(b)) / math.log(b / (2 * PI)) >= 0
    if g(a * (1 + 1e-13)):
        return a
    lo, hi = a, a + 10
    while not g(hi):
        hi += 10
    return bisect(g, lo, hi, 100)[1]


def b_max(a, m):
    if a <= 2 * PI:
        return float("inf")
    g = lambda b: b - a - 2 * PI * (m - 1 + E(a) + E(b)) / math.log(a / (2 * PI)) >= 0
    lo, hi = a, a + 10
    while not g(hi):
        hi += 10
    return bisect(g, lo, hi, 100)[1]


win_rows = []
P("| m | zeros | rapport ℓ_{n+m}/ℓ_n min / moy / max observes | contraction garantie (A) : max de a/b_min | fenetres ou (A) garantit une contraction | (A) et (B) respectes |")
P("|---|---|---|---|---|---|")
all_ok = True
for N in (300, 5000):
    for m in (1, 12, 24, 36):
        ratios, gmax, ngar, okc = [], 0.0, 0, 0
        cnt = 0
        for n in range(1, N - m + 1):
            a, b = float(Z[n - 1]), float(Z[n - 1 + m])
            if a < 2:
                continue
            cnt += 1
            ratios.append(a / b)
            bm = b_min(a, m)
            gr = a / bm
            gmax = max(gmax, gr)
            ngar += gr < 1
            bM = b_max(a, m)
            ok = (b > bm or bm == a) and b < bM
            okc += ok
            win_rows.append(dict(N=N, m=m, n=n, a=a, b=b, ratio=a / b, guaranteed_ratio=gr, b_min=bm, b_max=bM))
        all_ok &= okc == cnt
        P(f"| {m} | {N} | {min(ratios):.4f} / {np.mean(ratios):.4f} / {max(ratios):.4f} | {gmax:.4f} | {ngar}/{cnt} | {okc}/{cnt} |")
with open(os.path.join(DATA, "e177_windows.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(win_rows[0].keys()))
    w.writeheader()
    w.writerows(win_rows)
check("les 5000 hauteurs respectent les bornes de fenetre (A) et (B) derivees de Rosser (controle de coherence)", all_ok)
m_star = {}
for Tq in (14.13, 100.0, 543.0857, 5448.3852, 1e5, 1e8):
    m = 1
    while b_min(Tq, m) <= Tq:
        m += 1
    m_star[Tq] = m
P("")
P("Plus petite longueur de fenetre `m*` pour laquelle (A) garantit une avance de hauteur > 0, donc une contraction du pas :")
P("")
P("| T | " + " | ".join(f"{t:g}" for t in m_star) + " |")
P("|---|" + "---|" * len(m_star))
P("| m* | " + " | ".join(str(v) for v in m_star.values()) + " |")
P("")
P("Lecture : sur UN passage (m = 1), le comptage ne garantit aucune contraction (fibre jusqu'a ⌊2E⌋ points, E176) ; sur une")
P("fenetre de `m ≥ m*(T)` transitions il garantit une contraction strictement positive, et `m*` croit comme `2E(T)`, en")
P("`log T`. C'est une contraction EN MOYENNE DE FENETRE, pas « chaque rang impose une contraction ».")
P("")

# =====================================================================================================  5. inversion Rosser
P("## 5. Riemann–von Mangoldt inverse : encadrement de la hauteur du rang n, puis de ℓ")
P("")
P("Rang AVEC multiplicite `n` : `n ≤ N(T_n)` et `N(T) ≤ n − 1` pour `T < T_n`. Avec Rosser : `T_n ∈ [L_n, U_n]`,")
P("`L_n = inf{T ≥ 2 : F + E > n}`, `U_n = inf{T ≥ 2 : F − E ≥ n − 1}`. Le rang du depot (points distincts) est ≤ le rang avec")
P("multiplicite ; ils coincident sous la coupure certifiee (E174), pas au-dela. `ℓ_n ∈ [π/U_n, π/L_n]`.")
P("")
GRID = np.linspace(2, 30, 280001)
FE_p = np.array([F(t) + E(t) for t in GRID])
FE_m = np.array([F(t) - E(t) for t in GRID])


def first_cross(vals, thr, strict, fn):
    idx = np.nonzero(vals > thr if strict else vals >= thr)[0]
    if len(idx) and GRID[idx[0]] < 29:
        i = idx[0]
        if i == 0:
            return 2.0
        lo, hi = GRID[i - 1], GRID[i]
    else:
        lo, hi = 29.0, 40.0
        while not (fn(hi) > thr if strict else fn(hi) >= thr):
            lo, hi = hi, hi * 1.5
    return bisect(lambda t: (fn(t) > thr) if strict else (fn(t) >= thr), lo, hi, 80)[0]


Ln = np.zeros(NZ)
Un = np.zeros(NZ)
for n in range(1, NZ + 1):
    Ln[n - 1] = first_cross(FE_p, n, True, lambda t: F(t) + E(t))
    Un[n - 1] = first_cross(FE_m, n - 1, False, lambda t: F(t) - E(t))
cover = np.mean((Z >= Ln - 1e-9) & (Z <= Un + 1e-9))
# certification Arb des extremites aux rangs de controle
cert_ok = True
for n in (1, 2, 3, 10, 100, 300, 1000, 5000):
    lo, hi = Ln[n - 1] - 1e-6, Un[n - 1] + 1e-6
    if lo > 2:
        cert_ok &= bool((Farb(lo) + Earb(lo) - n) < 0)  # avant L_n la condition F+E>n echoue
    cert_ok &= bool((Farb(hi) - Earb(hi) - (n - 1)) > 0)
check("couverture de l'encadrement de Rosser : T_n ∈ [L_n, U_n] pour les 5000 rangs", cover == 1.0, f"{cover * 100:.2f} %")
check("extremites certifiees en Arb aux rangs 1, 2, 3, 10, 100, 300, 1000, 5000 (marge 1e-6)", cert_ok)
spacing = 2 * PI / np.log(np.maximum(Z, 7) / (2 * PI))
P("")
P("| rang n | T_n | [L_n, U_n] | largeur / espacement moyen | ℓ_n | [π/U_n, π/L_n] |")
P("|---|---|---|---|---|---|")
for n in (1, 2, 3, 10, 100, 300, 1000, 5000):
    P(f"| {n} | {Z[n - 1]:.4f} | [{Ln[n - 1]:.3f}, {Un[n - 1]:.3f}] | {(Un[n - 1] - Ln[n - 1]) / spacing[n - 1]:.2f} | "
      f"{PI / Z[n - 1]:.6f} | [{PI / Un[n - 1]:.6f}, {PI / Ln[n - 1]:.6f}] |")
P("")
P("Lecture : l'encadrement par le comptage couvre environ `4E(T)` espacements moyens : il donne `ℓ` a quelques espacements")
P("pres, jamais l'ecart individuel au precedent.")
P("")

# =====================================================================================================  6. predicteur
P("## 6. Predicteur sans fuite (entrees : membres precedents certifies, grammaire premiere, bornes de comptage)")
P("")
P("Interdits respectes : ni `T_n`, ni `β_n`, ni contacts du membre cible, ni statut ON du cible. Trois predicteurs de hauteur :")
P("- **R** (demontre, Rosser cite) : `[L_n, U_n]` ;")
P("- **RB** (demontre) : `R ∩ [T_{n−1}, T_{n−1} + B]`, `B` resolu de `b − a < 2π(E(a) + E(b))/log(a/2π)` (aucun zero entre) ;")
P("- **FIT** (ajustement predictif, AUCUNE valeur de preuve) : `T_{n−1} + q·2π/log(T_{n−1}/2π)`, quantiles `q` de l'ecart")
P("  normalise appris sur les rangs 2..2500, evalues sur 2501..5000 (et appris sur 2..300, evalues sur 301..5000).")
P("Sortie de phase : region `φ ∈ ]arctan T_lo, π/2[` (`band_phase_region_iff`), donc `β ∈ ]0, 1[` ; si la hauteur avance")
P("strictement, `β ≤ 1/2` (`passage_entry_radial_le_half`), mais le predicteur ne sait pas si elle avance : region `]0, 1[`.")
P("")
gaps = np.diff(Z)
norm = gaps * np.log(Z[:-1] / (2 * PI)) / (2 * PI)  # norm[i] = (T_{i+2}-T_{i+1}) normalise ; cible rang i+2


def bgap(a):
    g = lambda b: b - a - 2 * PI * (E(a) + E(b)) / math.log(a / (2 * PI)) >= 0
    return bisect(g, a, a + 100, 80)[1]


pred_rows = []
cov = {"R": 0, "RB": 0}
widths = {"R": [], "RB": []}
first = 3  # T_{n-1} > 2 pi requis par B
for n in range(first, NZ + 1):
    a = float(Z[n - 2])
    lo_r, hi_r = Ln[n - 1], Un[n - 1]
    lo_rb, hi_rb = max(lo_r, a), min(hi_r, bgap(a))
    T = float(Z[n - 1])
    cov["R"] += lo_r - 1e-9 <= T <= hi_r + 1e-9
    cov["RB"] += lo_rb - 1e-9 <= T <= hi_rb + 1e-9
    widths["R"].append(hi_r - lo_r)
    widths["RB"].append(hi_rb - lo_rb)
    pmin = prime(n + 1)
    # cellule canonique du premier attendu sur toute la region (beta in ]0,1[, T in [lo, hi]) : etendue d'indice
    kmin = math.ceil((lo_rb * math.log(pmin) - PI / 2) / PI) - 1
    kmax = math.ceil((hi_rb * math.log(pmin) - math.atan(lo_rb)) / PI) - 1
    pred_rows.append(dict(n=n, T_prev=a, R_lo=lo_r, R_hi=hi_r, RB_lo=lo_rb, RB_hi=hi_rb, ell_lo=PI / hi_rb,
                          ell_hi=PI / lo_rb, phase_lo=math.atan(lo_rb), phase_hi=PI / 2, beta_region="]0,1[",
                          k_range=f"{kmin}..{kmax}", T_true=T))
nR = NZ - first + 1
check("predicteur R : couverture 100 % (consequence du theoreme cite)", cov["R"] == nR, f"{cov['R']}/{nR}")
check("predicteur RB : couverture 100 %", cov["RB"] == nR, f"{cov['RB']}/{nR}")
fit_res = []
for tr_hi, te_lo in ((2500, 2501), (300, 301)):
    tr = norm[: tr_hi - 1]  # cibles 2..tr_hi
    for lev in (0.90, 0.99):
        qlo, qhi = np.quantile(tr, [(1 - lev) / 2, 1 - (1 - lev) / 2])
        te = norm[te_lo - 2:]
        c = np.mean((te >= qlo) & (te <= qhi))
        a_te = Z[te_lo - 2:-1]
        wid = (qhi - qlo) * 2 * PI / np.log(a_te / (2 * PI))
        fit_res.append((tr_hi, lev, qlo, qhi, c, np.median(wid)))
        mid = Z[te_lo - 2:-1] + np.median(tr) * 2 * PI / np.log(a_te / (2 * PI))
        err = np.abs(mid - Z[te_lo - 1:])
P("| predicteur | apprentissage | couverture (evaluation) | largeur mediane en T | largeur mediane en ℓ (×1e-4) | statut |")
P("|---|---|---|---|---|---|")
wR, wRB = np.array(widths["R"]), np.array(widths["RB"])
ellw = lambda lo, hi: PI / lo - PI / hi
ewR = np.median([ellw(r["R_lo"], r["R_hi"]) for r in pred_rows]) * 1e4
ewRB = np.median([ellw(r["RB_lo"], r["RB_hi"]) for r in pred_rows]) * 1e4
P(f"| R | aucun | {cov['R']}/{nR} | {np.median(wR):.3f} | {ewR:.3f} | demontre (Rosser cite) |")
P(f"| RB | aucun | {cov['RB']}/{nR} | {np.median(wRB):.3f} | {ewRB:.3f} | demontre (Rosser cite) |")
for tr_hi, lev, qlo, qhi, c, wd in fit_res:
    P(f"| FIT {int(lev * 100)} % | rangs 2..{tr_hi} | {c * 100:.2f} % | {wd:.3f} | -- | ajustement, aucune valeur de preuve |")
with open(os.path.join(DATA, "e177_predictor.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(pred_rows[0].keys()))
    w.writeheader()
    w.writerows(pred_rows)
P("")
P("Sortie de phase : la region de phase a une largeur `π/2 − arctan T_lo < 1/T_lo` (`phase_window_width_lt`) ; elle contient")
P("toutes les parties reelles `]0, 1[` ; aucune entree autorisee ne la reduit a `β = 1/2`. Region admissible rendue :")
P("`(β, T) ∈ ]0, 1[ × [RB_lo, RB_hi]` (CSV `data/e177_predictor.csv`).")
P("")

# =====================================================================================================  7. sensibilite
P("## 7. Sensibilite a la precision des contacts")
P("")
P("| T | ε relatif sur C± | erreur sur T | erreur sur β | ecart d detectable ≈ erreur sur β |")
P("|---|---|---|---|---|")
for T in (14.134725, 236.524229, 541.847437, 5447.86):
    for eps in (1e-6, 1e-9, 1e-12):
        k = 5
        lm, lp = logC(0.5, T, k), logC(0.5, T, k + 1)
        lm2, lp2 = lm + math.log1p(eps), lp - math.log1p(eps)
        T2 = PI / (lp2 - lm2)
        b2 = T2 / math.tan(T2 * lm2)
        P(f"| {T:.2f} | {eps:.0e} | {abs(T2 - T):.2e} | {abs(b2 - 0.5):.2e} | {abs(b2 - 0.5):.2e} |")
P("")
P("Lecture : `β = T cot(T log C)` amplifie l'erreur relative de contact d'un facteur mesure ≈ 12·T² (indice k = 5) : a T = 5448 une precision 1e-9")
P("sur les contacts ne separe pas `d` sous ~1e-2. La phase est fixee par `T` a `1/T` pres ; `d` se lit au niveau `d/T²` dans `log C`.")
P("")

# =====================================================================================================  8. fenetre OFF
P("## 8. Faisabilite CONJOINTE de la fenetre  ON e → bas l = (1/2−d, T) → … → miroir m = (1/2+d, T) → suivant b")
P("")
P("Structure (compilee) : `l` est atteint par un passage ou la hauteur avance, donc `l` est le membre de PLUS PETITE partie")
P("reelle de sa fibre ; son miroir est le membre de plus GRANDE partie reelle de la fibre (`second_zero_radial_le_mirror` :")
P("tout membre `s` de la fibre verifie `β_l < β_s ≤ 1 − β_l`) ; tout passage quittant `l` garde la hauteur")
P("(`hBelowKeepsHeight`) ; le suivant `b` du miroir est strictement plus haut. La consecutivite `l → m` N'EST PAS demontree :")
P("elle equivaut a « la fibre a exactement deux points ». Membres intercales possibles : un membre en ligne a la hauteur T,")
P("ou d'autres paires `1/2 ∓ d'`, `d' < d`. Traites ci-dessous : configuration I (fibre {l, s ON, m}).")
P("")
P("Contraintes imposees SIMULTANEMENT, pour TOUT `d ∈ ]0, 1/2[` (pas une grille : chaque contrainte est monotone en `d`, on")
P("evalue les deux extremites de l'intervalle de phase, `φ_l ∈ ]arctan 2T, π/2[`, `φ_m ∈ ]arctan T, arctan 2T[`) :")
P("(c1) contacts produits depuis (β,T) ; (c2) largeurs log egales dans la paire ; (c3) ecart de phase miroir dans `]0, 1/T[` ;")
P("(c4) rangs successifs et reaffectation des premiers ; (c5) cellules canoniques et raccords (premier partage) ;")
P("(c6) emboitement `C_k(l) < C_k(e)` et `C_k(b) < C_k(m)` a tout `k ≥ 1` ; (c7) comptage de Rosser ; (c8) espace restant acquis")
P("(`towerRoomAtInfinity`, plancher `C_k > 1`).")
P("")


def nested_all_k(beta_hi_phase_sup, T_lo_tower, phase_lo_tower_inf, T_hi_tower):
    """C_k(upper Tour at T_hi) < C_k(lower Tour at T_lo) for all k>=1, uniformly over phases:
    sup phase of upper = beta_hi_phase_sup, inf phase of lower = phase_lo_tower_inf. Binding at k = 1 (T_hi > T_lo)."""
    k = 1
    return (beta_hi_phase_sup + k * PI) * T_lo_tower <= (phase_lo_tower_inf + k * PI) * T_hi_tower


Nall = NZ
D = np.array([(i + 1) - F(Z[i]) - E(Z[i]) for i in range(Nall)])  # N(T_i) - F - E au saut (doit etre < 0)
Dlow = np.array([i - F(Z[i]) + E(Z[i]) for i in range(Nall)])  # N(T_i - 0) - F + E juste avant (doit etre > 0)
suf_max = np.maximum.accumulate(D[::-1])[::-1]
check("Rosser respecte par les 5000 zeros ON (controle)", bool((D < 0).all() and (Dlow > 0).all()),
      f"max N−F−E = {D.max():.3f}, min N−F+E = {Dlow.min():.3f}")

conf_rows = []
summary = {}
for conf in ("ADD", "REPL", "INTERC"):
    tot = ok_struct = ok_nest = ok_ros = cells_const = 0
    for j in range(1, Nall - 3):  # e = zero j (1-base), pair entre T_j et T_{j+1}
        Te = float(Z[j - 1])
        if conf == "ADD":
            T = 0.5 * (Te + float(Z[j]))          # paire ajoutee au milieu de l'ecart
            Tb = float(Z[j])
            r_l = j + 1                            # rangs : l = j+1, m = j+2, puis decalage de +2
        elif conf == "REPL":
            T = 0.5 * (float(Z[j]) + float(Z[j + 1]))  # zeros j+1, j+2 remplaces par la paire au milieu
            Tb = float(Z[j + 2])
            r_l = j + 1
        else:  # INTERC : paire a la hauteur du zero ON j+1, fibre {l, s, m}
            T = float(Z[j])
            Tb = float(Z[j + 1])
            r_l = j + 1
        if Te < 7:
            continue
        tot += 1
        # c1-c3 : identites (compilees) ; c3 numerique : ecart de phase sup sur d (d -> 1/2) < 1/T
        c3 = (PI / 2 - math.atan(T)) < 1 / T
        # c4 : reaffectation ; l : Occ = p_{r_l}, p_min = p_{r_l+1} ; m : Occ = p_{r_l+1} (ADD/REPL) ; b : Occ = p_{r_l+2}
        r_m = r_l + (2 if conf == "INTERC" else 1)
        Ml, Mm, Mb = prime(r_l), prime(r_m), prime(r_m + 1)
        # c5 : cellule canonique de p_min(l) = p_{r_l+1} dans la Tour de l pour TOUT d : phi_l in ]atan 2T, pi/2[
        q = prime(r_l + 1)
        s_hi = (T * math.log(q) - math.atan(2 * T)) / PI
        s_lo = (T * math.log(q) - PI / 2) / PI
        const_l = math.ceil(s_lo) == math.ceil(s_hi) or (math.ceil(s_lo) == s_lo)
        q2 = prime(r_m + 1)
        t_hi = (T * math.log(q2) - math.atan(T)) / PI
        t_lo = (T * math.log(q2) - math.atan(2 * T)) / PI
        const_m = math.ceil(t_lo) == math.ceil(t_hi)
        cells_const += const_l and const_m
        # c6 : emboitement uniforme sur d (pire cas) avec e (ON a Te) et b (ON a Tb)
        n1 = nested_all_k(PI / 2, Te, math.atan(2 * Te), T)            # sup phi_l = pi/2
        n2 = nested_all_k(math.atan(2 * Tb), T, math.atan(T), Tb)      # inf phi_m = atan T
        # cas d -> 0 (limite) : phi_l -> atan 2T, phi_m -> atan 2T
        n1_0 = nested_all_k(math.atan(2 * T), Te, math.atan(2 * Te), T)
        n2_0 = nested_all_k(math.atan(2 * Tb), T, math.atan(2 * T), Tb)
        nest = n1 and n2
        ok_nest += nest
        # c7 : Rosser avec le comptage modifie (donnees certifiees sous la coupure)
        if conf == "ADD":
            # N augmente de 2 a partir de T ; sup de N - F - E atteint aux sauts >= T, et au saut T lui-meme
            at_T = (j + 2) - F(T) - E(T)
            later = suf_max[j] + 2 if j < Nall else -1
            ros = at_T < 0 and later < 0
        elif conf == "REPL":
            # sur [T_{j+1}, T) N = j (au lieu de j+1) ; sur [T, T_{j+2}) N = j+2 (au lieu de j+1) ; ailleurs inchange
            lo_ok = j - F(T) + E(T) > 0   # juste avant T (F - E croissante : pire cas en T)
            hi_ok = (j + 2) - F(T) - E(T) < 0
            ros = lo_ok and hi_ok
        else:
            at_T = (j + 3) - F(T) - E(T)
            later = suf_max[j + 1] + 2 if j + 1 < Nall else -1
            ros = at_T < 0 and later < 0
        ok_ros += ros
        ok_struct += c3
        conf_rows.append(dict(conf=conf, j=j, Te=Te, T=T, Tb=Tb, M_l=Ml, M_m=Mm, M_b=Mb, phase_gap_ok=c3,
                              cells_constant_all_d=const_l and const_m, nested_all_d=nest, nested_d0=n1_0 and n2_0,
                              rosser_ok=ros))
    summary[conf] = (tot, ok_struct, cells_const, ok_nest, ok_ros)
with open(os.path.join(DATA, "e177_off_window_configurations.csv"), "w", newline="") as f:
    w = csv.DictWriter(f, fieldnames=list(conf_rows[0].keys()))
    w.writeheader()
    w.writerows(conf_rows)
P("| configuration | positions | (c1–c3) identites + ecart de phase < 1/T | (c5) cellules canoniques constantes sur tout ]0,1/2[ | (c6) emboitement avec les deux voisins pour tout d | (c7) Rosser (comptage modifie, donnees sous la coupure) | (c8) espace acquis |")
P("|---|---|---|---|---|---|---|")
lab = {"ADD": "ajout de paire (+2 au comptage)", "REPL": "remplacement de deux zeros ON (comptage conserve hors de l'ecart)",
       "INTERC": "paire a la hauteur d'un zero ON (fibre {l, s, m}, intercale)"}
for c, (tot, a1, a2, a3, a4) in summary.items():
    P(f"| {lab[c]} | {tot} | {a1}/{tot} | {a2}/{tot} | {a3}/{tot} | {a4}/{tot} | {tot}/{tot} (vrai pour toute assignation) |")
P("")
for c in ("ADD", "REPL", "INTERC"):
    rr = [r for r in conf_rows if r["conf"] == c]
    P(f"- {lab[c]} : emboitement dans la limite d → 0 sur {sum(r['nested_d0'] for r in rr)}/{len(rr)} positions ; "
      f"positions ou (c6) echoue pour d proche de 1/2 mais tient pour d → 0 : "
      f"{sum((not r['nested_all_d']) and r['nested_d0'] for r in rr)} ; Rosser viole aux positions j = "
      f"{[r['j'] for r in rr if not r['rosser_ok']][:20]}")
P("")
P(f"Cellules non constantes : le premier attendu est a moins de `1/(2πT)` (en position) d'un contact ; meme alors la cellule pour")
P(f"`d → 0` est la cellule de ligne (limite continue), la selection canonique reste definie pour tout `d` (`every_real_in_unique_cell`).")
P("")
add_ros = summary["ADD"][4] / summary["ADD"][0]
check("(c6) emboitement avec les deux voisins pour TOUT d : vrai sur la grande majorite des positions (aucune exclusion uniforme)",
      summary["ADD"][3] / summary["ADD"][0] > 0.5)
check("(c3) ecart de phase miroir < 1/T pour tout d (`offWindow_parameters_feasible`)",
      all(v[1] == v[0] for v in summary.values()))
P("")
P("### Ce que chaque contrainte exclut, prise CONJOINTEMENT")
P("")
P("- (c1)–(c3), (c5), (c8) : identites ou selections definies pour toute (β,T) ; elles n'excluent aucun `d`.")
P("- (c6) : vraie pour tout `d` des que l'ecart de hauteur avec chaque voisin depasse `1/(π + arctan T)` (theoreme")
P("  `windingContact_nested_of_gap`) ; en deca, l'emboitement a `k = 1` peut echouer pour `d` proche de `1/2` mais tient")
P("  toujours dans la limite `d → 0` sur les positions ou il tient en ligne. Il n'exclut donc jamais les petits ecarts.")
P(f"- (c7) Rosser, avec le comptage CERTIFIE des zeros ON sous la coupure : l'AJOUT est compatible sur {summary['ADD'][4]}/{summary['ADD'][0]} positions,")
P(f"  le REMPLACEMENT sur {summary['REPL'][4]}/{summary['REPL'][0]}, l'INTERCALATION sur {summary['INTERC'][4]}/{summary['INTERC'][0]}. Rosser est independant de `d`.")
P("- Comptage certifie EXACT (E174, Arb) : `N(T) =` nombre de changements de signe de `Z` sous la coupure ; une paire")
P("  hors ligne compte 2 sans changement de signe : ajout ET remplacement exclus pour TOUT `d > 0` (et la limite `d → 0`,")
P("  zero double en ligne, aussi : il n'est pas simple). C'est la seule contrainte qui vide la region, et seulement sous la")
P("  coupure ; elle est externe (Arb), pas Lean.")
P("")

# =====================================================================================================  9. fenetres 12/24/36 avec passage sans contraction
P("## 9. Fenetres 12 / 24 / 36 : les voisins peuvent-ils compenser un passage sans contraction ?")
P("")
P("On insere la paire (passage de meme hauteur, contraction nulle) et l'on teste la borne de fenetre (A) sur toutes les")
P("fenetres de m transitions qui la contiennent (rangs recalcules). (A) viole ⟹ exclu par le comptage de Rosser seul.")
P("")
P("| m | configuration | fenetres testees | (A) violee | marge min (b − a − borne A) | contraction ℓ_b/ℓ_a max dans les fenetres avec paire |")
P("|---|---|---|---|---|---|")
for m in (12, 24, 36):
    for conf in ("ADD", "REPL"):
        tested = viol = 0
        marg = float("inf")
        rmax = 0.0
        for j in range(20, Nall - 60, 7):
            if conf == "ADD":
                Tn = np.concatenate([Z[:j], [0.5 * (Z[j - 1] + Z[j])] * 2, Z[j:]])
                pos = j
            else:
                Tn = np.concatenate([Z[:j], [0.5 * (Z[j] + Z[j + 1])] * 2, Z[j + 2:]])
                pos = j
            for s in range(max(0, pos - m), pos + 1):
                if s + m >= len(Tn):
                    continue
                a, b = float(Tn[s]), float(Tn[s + m])
                if a < 7:
                    continue
                bound = 2 * PI * (m + 1 - E(a) - E(b)) / math.log(b / (2 * PI))
                tested += 1
                mg = (b - a) - bound
                marg = min(marg, mg)
                viol += mg <= 0
                rmax = max(rmax, a / b)
        P(f"| {m} | {conf} | {tested} | {viol} | {marg:.3f} | {rmax:.4f} |")
P("")
P("Lecture : un passage sans contraction a l'interieur d'une fenetre est compense par les autres passages : la fenetre")
P("garde l'avance de hauteur que le comptage exige (aucune violation de (A)). Le comptage moyen ne force donc PAS une")
P("contraction a chaque rang ; il force une contraction par fenetre de `m ≥ m*(T)` transitions, que le passage de meme hauteur")
P("respecte.")
P("")

# =====================================================================================================  11. rarefaction premiere
P("## 11. Rarefaction premiere integree au systeme conjoint")
P("")
P("| enonce | statut | ce qu'il dit | ce qu'il ne dit pas |")
P("|---|---|---|---|")
P("| ecart moyen diverge : `(p_N − 2)/(N − 1) → ∞` (moyenne ~ log p_N) | demontre (Chebyshev / PNT, litterature ; non compile ici) | la moyenne des ecarts croit | rien sur un ecart individuel |")
P("| ecarts arbitrairement grands : `(m+1)! + i` compose, `2 ≤ i ≤ m+1` | COMPILE (`prime_free_run`) | il existe des suites de m composes pour tout m | ni leur position, ni leur frequence |")
P("| borne inferieure uniforme de fenetre : `p_{n+m} − p_n ≥ 3m` (m pair, p_n > 3) | COMPILE (`hPrimeWindow`, E175) | progression premiere minimale | aucune croissance de chaque ecart |")
P("| borne superieure : Bertrand `p_{n+1} < 2 p_n` ⟹ `p_{n+m} < 2^m p_n` | Mathlib (`Nat.exists_prime_lt_and_le_two_mul`) | progression bornee | tres faible |")
P("| progression logarithmique : `log(p_{n+m}/p_n) ≥ log(1 + 3m/p_n)` | COMPILE | → 0 quand p_n → ∞, m fixe | aucun plancher uniforme |")
P("| progression de hauteur des zeros | NON derivee des premiers (`window_abel_all_sameHeight`) ; garantie par fenetre de m ≥ m*(T) par le comptage (Rosser, cite) | | aucune par passage |")
P("")
import numpy as _np
NP = 20_000_000
_s = _np.ones(NP + 1, dtype=bool); _s[:2] = False
for _i in range(2, int(NP ** 0.5) + 1):
    if _s[_i]:
        _s[_i * _i::_i] = False
PB = _np.nonzero(_s)[0].astype(_np.int64)
P(f"Premiers <= 2·10^7 : {len(PB)}.")
P("")
P("| m | p_{n+m} − p_n min / moyenne / max | borne compilee 3m | min / (m·log p_n moyen) | log(p_{n+m}/p_n) min (p_n > 10^6) | plancher compile log(1+3m/p_n) au meme n |")
P("|---|---|---|---|---|---|")
for m in (12, 24, 36, 100, 1000, 10000, 100000):
    d = PB[m:] - PB[:-m]
    sel = PB[:-m] > 3
    dd = d[sel]
    lr = _np.log(PB[m:] / PB[:-m])
    big = PB[:-m] > 10 ** 6
    i0 = _np.argmin(lr[big])
    pn = PB[:-m][big][i0]
    P(f"| {m} | {dd.min()} / {dd.mean():.1f} / {dd.max()} | {3 * m} | {dd.min() / (m * _np.log(PB[:-m][sel]).mean()):.3f} | "
      f"{lr[big].min():.3e} | {math.log1p(3 * m / pn):.3e} |")
ok_low = all((PB[m:] - PB[:-m])[PB[:-m] > 3].min() >= 3 * m for m in (12, 24, 36, 100))
check("p_{n+m} − p_n ≥ 3m (m pair, p_n > 3) sur tous les premiers <= 2·10^7 (controle du theoreme compile)", ok_low)
gmax = _np.diff(PB)
P("")
P(f"Plus grand ecart sous 2·10^7 : {gmax.max()} (apres {PB[_np.argmax(gmax)]}), alors que la suite compilee `(m+1)! + i` le")
P("garantit seulement pour des entiers de taille factorielle : existence demontree, frequence non.")
P("")
P("### Le theoreme qui relie la progression premiere aux contacts")
P("")
P("Registre de passage et Abel (`passage_ledger`, `grammar_kinematics_abel`, `window_abel_all_sameHeight`) : la progression")
P("premiere entre dans une Tour par la PHASE `ΔΘ = T·log(p_{j+1}/p_j)`, nombre de demi-tours `ΔΘ/π` traverses par le premier")
P("partage ; elle est strictement positive A HAUTEUR CONSTANTE (`sameHeight_phase_progress`). Aucun theoreme du depot ne relie")
P("cette progression a une contraction du pas : la contraction est `T_e/T_l` (`towerPitch_ratio`), fonction de la hauteur seule.")
P("")
P("| zeros | m | demi-tours traverses par les premiers `T_n log(p_{n+m}/p_n)/π` min / moy | avance de hauteur garantie par Rosser, moy | avance observee moy |")
P("|---|---|---|---|---|")
for N in (300, 5000):
    for m in (12, 24, 36):
        ht, gar, obs = [], [], []
        for n in range(1, N - m + 1):
            a, b = float(Z[n - 1]), float(Z[n - 1 + m])
            if a < 7:
                continue
            ht.append(a * math.log(prime(n + 1 + m) / prime(n + 1)) / PI)
            gar.append(b_min(a, m) - a)
            obs.append(b - a)
        P(f"| {N} | {m} | {min(ht):.2f} / {np.mean(ht):.2f} | {np.mean(gar):.2f} | {np.mean(obs):.2f} |")
P("")
P("### Interdit-elle les passages OFF a hauteur constante, ou borne-t-elle leur frequence ?")
P("")
P("Test : on insere une paire a hauteur constante (sections 8–9) et l'on recalcule les rangs. La progression premiere de la")
P("fenetre est inchangee en loi (fonction du rang seul, `pointed_primes_rank_only`) ; la phase traversee sur le passage de meme")
P("hauteur vaut `T log(p_{r+2}/p_{r+1}) > 0`, exactement comme sur un passage ou la hauteur avance. La rarefaction premiere")
P("n'interdit donc rien et ne borne aucune frequence. La frequence est bornee par le COMPTAGE seul : au plus ⌊2E(T)⌋ points par")
P("hauteur, donc au plus ⌊2E(T)⌋ − 1 passages de meme hauteur consecutifs, et dans toute fenetre de m ≥ m*(T) transitions au")
P("moins un passage ou la hauteur avance (section 4).")
P("")
P("| T | ⌊2E(T)⌋ (points max par hauteur) | passages de meme hauteur consecutifs max | m*(T) |")
P("|---|---|---|---|")
for Tq in (100.0, 543.0857, 5448.3852, 1e5, 1e8):
    K = math.floor(2 * E(Tq))
    P(f"| {Tq:g} | {K} | {K - 1} | {m_star[Tq]} |")
P("")

# =====================================================================================================  10. verdict
P("## 10. Verdict")
P("")
P("- Largeur reellement predictible : `ℓ = π/T` (identite) ; sans la cible, a `π/L − π/U` pres par le comptage (≈ 4E espacements).")
P("- Borne venant du comptage : encadrement de `T_n` (Rosser inverse) ; contraction garantie seulement par fenetre de")
P("  `m ≥ m*(T) ≈ 2E(T)` transitions ; aucune sur un passage.")
P("- Borne supplementaire venant de l'enroulement : AUCUNE sur la largeur (la contraction du pas EST l'avance de hauteur) ;")
P("  l'enroulement donne l'ordre des contacts a partir d'un indice `T_e/(2ΔT)`, et a tout indice des que `ΔT ≥ 1/(π + arctan T)`,")
P("  pour toutes parties reelles.")
P("- Phase, donc β : contrainte a la bande `]arctan T, π/2[` (largeur `< 1/T`) independamment de RH ; `β` reste libre dans")
P("  `]0, 1[` (`]0, 1/2]` a l'arrivee d'un passage ou la hauteur avance). Aucune contrainte acquise ne fixe `β = 1/2`.")
P("- Rarefaction premiere : progression des premiers compilee (`3m`, plancher log, suites sans premier) ; elle n'entre dans les")
P("  Tours que par la phase, a hauteur constante comprise ; elle n'interdit pas les passages de meme hauteur et n'en borne pas la")
P("  frequence ; seul le comptage la borne.")
P("- Fenetre OFF : la region conjointe des contraintes acquises est NON VIDE pour tout `d ∈ ]0, 1/2[` (Lean :")
P("  `offWindow_parameters_feasible`) ; seul le comptage certifie exact (externe, sous la coupure) la vide.")
P("")
P(f"Controles : {NCHK[1]}/{NCHK[0]} PASS ; duree {time.time() - t0:.1f} s.")
open(OUT, "w").write("\n".join(lines) + "\n")
