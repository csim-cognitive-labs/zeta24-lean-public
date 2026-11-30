"""E176 -- inversion tangentielle autour de 2 et 3 : balayage des cellules, inversion, filtres separes, certification
du premier zero independante de RH, question d'amorce, engagement et transmission, derivation explicite des bornes de Rosser.

Conventions EXACTES du depot (verifiees dans le code Lean) :
  - phase  phi = arctan(T / beta)                                   (towerMotion_phase ; windingContact, TowerWinding.lean)
  - contact C_k = exp((phi + k pi) / T), k entier                   (contactMinusAt z k = C_k, contactPlusAt z k = C_{k+1},
                                                                     Tower/Incidences.lean)
  - cellule d'un reel q > 0 : (C_k, C_{k+1}] (ouverte a gauche, fermee a droite), k = ceil((T log q - phi)/pi) - 1
                                                                    (pivotCoordinate, unicite pivotCoordinate_unique,
                                                                     Direct/PivotCell.lean)
  - pivotCell z = cellule de expectedMinimumPrime z = p_{n(z)+1}, n(z) = nombre de membres superieurs strictement plus bas
                                                                    (Grammar/ExpectedMinimum.lean, PivotCell.lean)
  - occurrence z = p_{n(z)} (ancre canonique, CleanTerminal.lean) ; premier zero : Occ = 2, p_min = 3
  - countedPrime = dernier premier <= C+ (Direct/StateCount.lean) ; « atteint » p <=> p <= C+ (Direct/Reached.lean)
  - aucun objet « authenticContact » n'existe dans le code courant (verifie par grep) ; la Tour n'a que deux contacts au sens
    du maitre, les autres C_k sont des valeurs de la formule (Tower/Incidences.lean, en-tete).

Lancer : <venv avec python-flint>/bin/python e176_tangential_inversion_2_3.py   (python-flint >= 0.7, mpmath, numpy ; ~1 min)
Sorties : e176_tangential_inversion_2_3_output.md, data/e176_*.csv
"""
import math, os, sys, time, csv
import numpy as np
import flint
from flint import arb, acb, ctx

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "e176_tangential_inversion_2_3_output.md")
DATA = os.path.join(HERE, "data")
lines = []
NCHK = [0, 0]


def P(s=""):
    lines.append(s)
    print(s)


def check(name, ok, detail=""):
    NCHK[0] += 1
    NCHK[1] += bool(ok)
    P(f"- [{'PASS' if ok else 'FAIL'}] {name}" + (f" -- {detail}" if detail else ""))


t0 = time.time()
ctx.prec = 160
PI = math.pi
P("# E176 -- inversion tangentielle autour de 2 et 3")
P("")
P(f"python-flint {flint.__version__} ; numpy {np.__version__}. Aucune valeur publiee de hauteur n'est utilisee avant la section 4.")
P("")

# ------------------------------------------------------------------ 0. definitions
P("## 0. Definitions exactes du depot (relevees dans le code)")
P("")
P("| objet | definition Lean | fichier |")
P("|---|---|---|")
P("| phase | `arctan(T/β)` (∈ ]0, π/2[ pour β > 0) | `towerMotion_phase`, `Terminal/TowerWinding.lean` (`windingContact`) |")
P("| contactMinusAt z k | `C_k = exp((φ + kπ)/T)` | `Tower/Incidences.lean` |")
P("| contactPlusAt z k | `C_{k+1}` | `Tower/Incidences.lean` |")
P("| authenticContact | ABSENT du code courant (grep) | -- |")
P("| pivot / cellule | `k = ⌈(T log q − φ)/π⌉ − 1`, cellule `(C_k, C_{k+1}]` | `pivotCoordinate`, `Direct/PivotCell.lean` |")
P("| pivotCell z | cellule de `p_min(z)` | `Direct/PivotCell.lean` |")
P("| Occ (occurrence) | `p_{n(z)}`, n(z) = membres superieurs strictement plus bas | `CleanTerminal.lean` |")
P("| expectedMinimumPrime | `p_{n(z)+1}` | `Grammar/ExpectedMinimum.lean` |")
P("| countedPrime | dernier premier `≤ C⁺` | `Direct/StateCount.lean` |")
P("")
P("Trois relations distinctes, jamais confondues ici :")
P("- PREMIER DANS UNE CELLULE : `C_k < q ≤ C_{k+1}` ; vrai pour tout q > 0 et un unique k ∈ ℤ, pour TOUTE (β, T) (compile :")
P("  `every_real_in_unique_cell`, `Terminal/TangentialInversion.lean`) ;")
P("- PREMIER EGAL A UN CONTACT : `q = C_k` ; une equation, qui fixe β en fonction de T (compile : `contact_eq_iff_radial`) ;")
P("- PREMIER ASSOCIE PAR LE RANG : `Occ = p_{n}`, `p_min = p_{n+1}` ; fonction du rang seul, aucune donnee de Tour.")
P("")

# ------------------------------------------------------------------ 1. balayage
P("## 1. Balayage des cellules k = 0..50 contenant 2 et 3, contacts produits depuis (β, T) seuls")
P("")
BETAS = np.round(np.arange(0.005, 0.9951, 0.005), 6)            # 199 valeurs, beta = 1/2 incluse
TS = np.round(np.arange(0.01, 240.0 + 1e-9, 0.01), 6)              # 24000 valeurs
B, T = np.meshgrid(BETAS, TS, indexing="ij")
PHI = np.arctan(T / B)


def pivot(q):
    pos = (T * math.log(q) - PHI) / PI
    return np.ceil(pos).astype(np.int64) - 1, pos


K2, POS2 = pivot(2.0)
K3, POS3 = pivot(3.0)
NG = B.size
P(f"Grille : β ∈ {{0.005, …, 0.995}} ({len(BETAS)} valeurs), T ∈ {{0.01, …, 240}} (pas 0.01, {len(TS)} valeurs) : {NG} points.")
P("k est LU par la regle du pivot sur les contacts produits depuis (β, T) ; il n'est pas une donnee ajoutee.")
P("")
in2 = (K2 >= 0) & (K2 <= 50)
in3 = (K3 >= 0) & (K3 <= 50)
P(f"- 2 dans une cellule d'indice 0..50 : {in2.sum()} points ({100*in2.mean():.2f} %) ; 3 : {in3.sum()} ({100*in3.mean():.2f} %).")
P(f"- k < 0 (C_0 ≥ q) : 2 -> {(K2 < 0).sum()} points, tous a T < {TS[(K2 < 0).any(axis=0)].max():.2f} ; "
  f"3 -> {(K3 < 0).sum()} points, tous a T < {TS[(K3 < 0).any(axis=0)].max():.2f}.")
P(f"- k > 50 : 2 -> T > {TS[(K2 > 50).any(axis=0)].min():.2f} ; 3 -> T > {TS[(K3 > 50).any(axis=0)].min():.2f}.")
check("chaque point de la grille place 2 et 3 dans exactement une cellule (aucun trou, aucun recouvrement)",
      bool(np.all(POS2 > K2) and np.all(POS2 <= K2 + 1) and np.all(POS3 > K3) and np.all(POS3 <= K3 + 1)))


def g_half(q, Tv):
    return Tv * math.log(q) - math.atan(2 * Tv)


def bisect(f, lo, hi, it=200):
    flo = f(lo)
    for _ in range(it):
        mid = 0.5 * (lo + hi)
        fm = f(mid)
        if (fm > 0) == (flo > 0):
            lo, flo = mid, fm
        else:
            hi = mid
    return 0.5 * (lo + hi)


rows = []
for q in (2, 3):
    KK = K2 if q == 2 else K3
    for k in range(0, 51):
        m = KK == k
        cnt = int(m.sum())
        if cnt == 0:
            continue
        tmin, tmax = float(T[m].min()), float(T[m].max())
        # intervalle exact a beta = 1/2 : k pi < T log q - arctan 2T <= (k+1) pi
        a = bisect(lambda x: g_half(q, x) - k * PI, 1.0, 400.0)
        b = bisect(lambda x: g_half(q, x) - (k + 1) * PI, 1.0, 400.0)
        rows.append((q, k, cnt, round(cnt * 0.005 * 0.01, 4), tmin, tmax, a, b))
with open(os.path.join(DATA, "e176_scan_cells.csv"), "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["q", "k", "grid_points", "area_beta_T", "T_min_over_beta", "T_max_over_beta", "T_low_at_half", "T_high_at_half"])
    w.writerows(rows)
P("")
P("Extrait (liste complete : `data/e176_scan_cells.csv`, 102 lignes) :")
P("")
P("| q | k | points | aire (β·T) | T min (β ∈ ]0,1[) | T max | intervalle exact à β = 1/2 |")
P("|---|---|---|---|---|---|---|")
for r in rows:
    if r[1] in (0, 1, 2, 3, 4, 5, 6, 10, 25, 50):
        P(f"| {r[0]} | {r[1]} | {r[2]} | {r[3]} | {r[4]:.2f} | {r[5]:.2f} | ]{r[6]:.4f}, {r[7]:.4f}] |")
P("")
check("chaque k = 0..50 est realise pour q = 2 et pour q = 3 (102 bandes non vides)", len(rows) == 102)
widths = [abs((r[7] - r[6]) - PI / math.log(r[0])) for r in rows if r[1] >= 3]
check("a β = 1/2, la largeur en T d'une bande tend vers π/log q (bandes regulieres, aucune selection)", max(widths) < 0.2,
      f"ecart max {max(widths):.3e}")
same = (K2 == K3)
P(f"- 2 et 3 dans la MEME cellule : {same.sum()} points ({100*same.mean():.3f} %), tous a T ≤ {T[same].max():.2f} "
  f"(il faut π/T ≥ log(3/2), soit T ≤ π/log 1.5 = {PI/math.log(1.5):.3f}).")
P("")

# ------------------------------------------------------------------ 2. premier egal a un contact
P("## 2. Premier EGAL a un contact : fenetres de hauteur, et les deux premiers a la fois")
P("")
P("`q = C_j` ⟺ `T log q − jπ = arctan(T/β)` ∈ ]0, π/2[ ; alors `β = T·cot(T log q)` (branche fixee par j). β ∈ ]0, 1[ ⟺")
P("`arctan T < T log q − jπ < π/2`. Fenetre de hauteur de largeur ≈ 1/(T² log q) par indice : condition MINCE.")
P("")
win = []
for q in (2, 3):
    lq = math.log(q)
    for j in range(0, 52):
        lo = bisect(lambda x: x * lq - j * PI - math.atan(x), 0.5, 400.0)
        hi = (j * PI + PI / 2) / lq
        if hi > lo and lo <= 240:
            win.append((q, j, lo, hi))
with open(os.path.join(DATA, "e176_prime_contact_windows.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["q", "j", "T_low", "T_high"]); w.writerows(win)
for q in (2, 3):
    W = [x for x in win if x[0] == q]
    meas = sum(min(h, 240) - l for _, _, l, h in W)
    P(f"- q = {q} : {len(W)} fenetres sous T = 240, mesure totale {meas:.4f} (soit {100*meas/240:.3f} % de ]0, 240]) ; "
      f"premieres : " + ", ".join(f"j={j}: ]{l:.4f}, {h:.4f}[" for _, j, l, h in W[:4]))
P("")
P("Les deux premiers a la fois, `2 = C_j`, `3 = C_{j+m}` : `T = mπ/log(3/2)`, puis β depuis la branche de 2 :")
P("")
P("| m | T = mπ/log 1.5 | T log 2 mod π | branche ]0, π/2[ ? | β | β ∈ ]0,1[ ? | |ζ(β + iT)| (boule Arb) |")
P("|---|---|---|---|---|---|---|")
both = []
m = 1
while m * PI / math.log(1.5) <= 240:
    Tm = arb(m) * arb.pi() / (arb(3) / 2).log()
    ph = float((Tm * arb(2).log()).mid()) % PI
    ok = 0 < ph < PI / 2
    if ok:
        bt = Tm / (Tm * arb(2).log()).tan()
        bf = float(bt.mid())
        zv = abs(acb(bt, Tm).zeta())
        both.append((m, float(Tm.mid()), ph, bf, zv))
        P(f"| {m} | {float(Tm.mid()):.6f} | {ph:.6f} | oui | {bf:.6f} | {'oui' if 0 < bf < 1 else 'non'} | {zv.str(6)} |")
    else:
        P(f"| {m} | {float(Tm.mid()):.6f} | {ph:.6f} | non (β < 0) | -- | -- | -- |")
    m += 1
P("")
check("aucune configuration « 2 et 3 tous deux contacts » n'a β ∈ ]0,1[ sous T = 240, et aucune n'est un zero (boule de |ζ| > 0)",
      all(not (0 < b < 1) for _, _, _, b, _ in both) and all(z > 0 for *_, z in both))
n_both_in = sum(1 for _, _, _, b, _ in both if 0 < b < 1)
P(f"Configurations a β ∈ ]0,1[ : {n_both_in} (toutes les branches valides donnent β > 1, hors de la bande) ; |ζ| certifie non nul en chacune.")
P("")

# ------------------------------------------------------------------ 3. inversion
P("## 3. Inversion `T = π/log(C⁺/C⁻)`, `β = T·cot(T log C⁻)` : validite, branche, recontrole de l'indice")
P("")
P("Test d'aller-retour sur des (β, T) ARBITRAIRES de la grille (aucun zero) : contacts produits, puis inversion en Arb.")
rng = np.random.default_rng(176)
worst_T, worst_b, nfail = 0.0, 0.0, 0
for _ in range(400):
    bb = arb(float(rng.uniform(0.01, 0.99)))
    tt = arb(float(rng.uniform(1.0, 240.0)))
    kk = int(rng.integers(0, 51))
    ph = (tt / bb).atan()
    cm = ((ph + kk * arb.pi()) / tt).exp()
    cp = ((ph + (kk + 1) * arb.pi()) / tt).exp()
    Ti = arb.pi() / (cp / cm).log()
    x = Ti * cm.log()
    bi = Ti * x.cos() / x.sin()
    # branche : x - k pi dans ]0, pi/2[
    br = x - kk * arb.pi()
    okb = bool(br > 0) and bool(br < arb.pi() / 2)
    rec = ((((Ti / bi).atan()) + kk * arb.pi()) / Ti).exp()
    okc = bool(abs(rec / cm - 1) < arb(1e-30))  # contact jusqu'a e^160 : ecart RELATIF
    if not (okb and okc and abs(Ti - tt) < arb(1e-30) and abs(bi - bb) < arb(1e-30)):
        nfail += 1
check("400 allers-retours (β, T, k) -> (C_k, C_{k+1}) -> (β, T) exacts en Arb, branche et contact indexe recontroles", nfail == 0)
P("")
P("Pourquoi l'invariance de la cotangente ne suffit pas : `cot(x + jπ) = cot x` rend LE MEME β pour tout decalage d'indice ;")
P("seule l'egalite `C_k = exp((arctan(T/β) + kπ)/T)` avec le k LU fixe le contact. Contre-exemples :")
bb, tt, kk = arb(0.5), arb(30.0), 7
ph = (tt / bb).atan()
cm = ((ph + kk * arb.pi()) / tt).exp()
for dk in (-1, 1):
    rec = ((ph + (kk + dk) * arb.pi()) / tt).exp()
    P(f"- indice {kk}+({dk}) : meme β, meme T, contact reconstruit {rec.str(10)} ≠ {cm.str(10)} (facteur e^({dk}π/T)).")
x_bad = arb(30.0) * arb(math.exp(1.0)).log() + arb.pi() * 3 / 4
P(f"- branche hors ]0, π/2[ (T log C⁻ ≡ 3π/4 mod π) : β = T cot = {(arb(30.0) * x_bad.cos() / x_bad.sin()).str(8)} < 0, invalide.")
P("")
P("Si seul q est ENCADRE (q ∈ (C⁻, C⁺]), C⁻ et C⁺ ne sont pas connus : l'inversion rend une REGION, pas un point.")
P("Exemple du contact attendu grossier : C⁻ ∈ ]Occ, p_min[ = ]2, 3[ et C⁺ ∈ [p_min, p_next[ = [3, 5[ pour la cellule de 3 :")
reg = in3 & (np.exp((PHI + K3 * PI) / T) > 2.0) & (np.exp((PHI + (K3 + 1) * PI) / T) < 5.0)
P(f"  {reg.sum()} points de grille ({100*reg.mean():.2f} %), T de {T[reg].min():.2f} a {T[reg].max():.2f}, β sur tout ]0,1[ "
  f"({np.unique(B[reg]).size}/{len(BETAS)} valeurs).")
P("")

# ------------------------------------------------------------------ 4. filtres et certification
P("## 4. Filtres appliques SEPAREMENT, puis condition analytique et certification independante de RH")
P("")


def Z_ball(t):
    tt = t if isinstance(t, arb) else arb(t)
    s = acb(0.5, tt)
    th = (acb(0.25, tt / 2).lgamma()).imag - tt / 2 * arb.pi().log()
    return (acb(0, th).exp() * s.zeta()).real


def theta(tt):
    return (acb(0.25, tt / 2).lgamma()).imag - tt / 2 * arb.pi().log()


# 4a comptage de Turing (flint)
n14, n15 = arb(14).zeta_nzeros(), arb(15).zeta_nzeros()
P(f"(a) Comptage de Turing (`arb.zeta_nzeros`, multiplicite, bande 0 < Re < 1) : N(14) = {n14}, N(15) = {n15}.")
check("N(14) = 0 et N(15) = 1 (Turing)", n14 == 0 and n15 == 1)

# 4b Backlund independant
P("(b) Methode independante (Backlund, formule exacte de Riemann-von Mangoldt, sans flint.zeta_nzeros) :")
P("    N(T) = θ(T)/π + 1 + S(T) ; si Re ζ(σ + iT) ≠ 0 pour σ ∈ [1/2, 2] (et Re ζ ≥ 2 − ζ(2) > 0 pour σ ≥ 2), alors |S(T)| < 1/2.")


def backlund(Tv, pieces=4000):
    tt = arb(Tv)
    sgn = None
    for i in range(pieces):
        lo, hi = 0.5 + 1.5 * i / pieces, 0.5 + 1.5 * (i + 1) / pieces
        sig = arb((lo + hi) / 2, (hi - lo) / 2)
        re = acb(sig, tt).zeta().real
        s = 1 if re > 0 else (-1 if re < 0 else 0)
        if s == 0 or (sgn is not None and s != sgn):
            return None
        sgn = s
    if sgn != 1:
        return None
    v = theta(tt) / arb.pi() + 1
    lo, hi = float((v - arb(0.5)).upper()), float((v + arb(0.5)).lower())
    ints = [n for n in range(math.floor(lo), math.ceil(hi) + 1) if lo < n < hi]
    return ints, v


bk = {}
for Tv in (14.0, 15.0):
    r = backlund(Tv)
    bk[Tv] = r
    P(f"    T = {Tv} : Re ζ(σ + iT) certifie > 0 sur [1/2, 2] (4000 boules) ; θ/π + 1 = {r[1].str(10)} ; entier compatible : {r[0]}"
      if r else f"    T = {Tv} : non concluant")
check("Backlund : N(14) = 0 et N(15) = 1, independamment de zeta_nzeros", bk[14.0] and bk[14.0][0] == [0] and bk[15.0] and bk[15.0][0] == [1])

# 4c changement de signe et racine
lo, hi = arb(14.1), arb(14.2)
s_lo, s_hi = Z_ball(lo), Z_ball(hi)
check("changement de signe certifie de Z sur [14.1, 14.2]", (s_lo > 0 and s_hi < 0) or (s_lo < 0 and s_hi > 0),
      f"Z(14.1) = {s_lo.str(8)}, Z(14.2) = {s_hi.str(8)}")
a, b = 14.1, 14.2
sa = 1 if s_lo > 0 else -1
for _ in range(110):
    mid = arb((a + b) / 2) if b - a > 1e-15 else None
    if mid is None:
        break
    zm = Z_ball(mid)
    if (zm > 0 and sa > 0) or (zm < 0 and sa < 0):
        a = (a + b) / 2
    elif (zm > 0 and sa < 0) or (zm < 0 and sa > 0):
        b = (a + b) / 2
    else:
        break
T1 = arb((a + b) / 2, (b - a) / 2)
P(f"(c) Racine isolee par changement de signe : T₁ ∈ {T1.str(16)} ; avec N(15) = 1 c'est l'UNIQUE zero de 0 < Im ≤ 15,")
P("    il est simple et sur la ligne (un zero d'ordre impair sur la ligne + total 1 avec multiplicite).")
zf = abs(acb(0.5, 14.134725).zeta())
P(f"(d) Une petite valeur ne certifie rien : |ζ(1/2 + 14.134725 i)| = {zf.str(6)} est une boule NON NULLE (pas une racine) ;")
P("    le certificat est (changement de signe) + (comptage total).")
P("")
# 4bis amorce : les trois premiers zeros, quatre coupures
P("### Amorce certifiee : les trois premiers zeros, separement (certificat EXTERNE, Arb ; aucune preuve Lean)")
P("")
P("Quatre coupures c_0 < c_1 < c_2 < c_3 choisies parmi des candidats ; chacune doit passer (i) Turing (`arb.zeta_nzeros`) et")
P("(ii) Backlund (Re ζ(σ + ic) certifie de signe constant > 0 sur [1/2, 2], puis N(c) = unique entier de ]θ(c)/π + 1/2, θ(c)/π + 3/2[) ;")
P("puis Z change de signe (certifie) sur chacun des trois intervalles [c_{i-1}, c_i].")
P("")
CANDS = [[14.0, 13.5, 13.0], [17.0, 18.0, 16.0, 19.0], [23.0, 22.5, 23.5, 24.0], [28.0, 27.0, 29.0, 27.5]]
cuts = []
for want, cl in enumerate(CANDS):
    got = None
    for c in cl:
        nt = arb(c).zeta_nzeros()
        r = backlund(c)
        if r and r[0] == [want] and nt == want:
            got = (c, nt, r[1]); break
    cuts.append(got)
    if got:
        P(f"- c_{want} = {got[0]} : Turing N = {want} ; Backlund : Re ζ(σ + i·{got[0]}) > 0 sur [1/2, 2] (4000 boules), θ/π + 1 = {got[2].str(10)} -> N = {want}")
    else:
        P(f"- c_{want} : aucun candidat certifie")
check("quatre coupures certifiees, comptage total (bande critique, multiplicite) 0, 1, 2, 3 par DEUX methodes", all(cuts))
roots = []
for i in range(1, 4):
    a, b = cuts[i - 1][0], cuts[i][0]
    za, zb = Z_ball(arb(a)), Z_ball(arb(b))
    sa = 1 if za > 0 else (-1 if za < 0 else 0)
    sb = 1 if zb > 0 else (-1 if zb < 0 else 0)
    ok = sa * sb == -1
    lo, hi = a, b
    while ok and hi - lo > 1e-14:
        md = (lo + hi) / 2
        zm = Z_ball(arb(md))
        sm = 1 if zm > 0 else (-1 if zm < 0 else 0)
        if sm == 0: break
        if sm == sa: lo = md
        else: hi = md
    rt = arb((lo + hi) / 2, (hi - lo) / 2)
    roots.append(rt)
    P(f"- intervalle [{a}, {b}] : Z({a}) = {za.str(8)}, Z({b}) = {zb.str(8)} ; changement de signe {'certifie' if ok else 'NON certifie'} ; "
      f"racine isolee T_{i} ∈ {rt.str(15)}")
    check(f"changement de signe certifie de Z sur [c_{i-1}, c_{i}]", ok)
P("")
P("Lecture (ce que l'egalite comptage total = racines ON etablit, sous c_3 seulement) : N(c_i) − N(c_{i−1}) = 1 et au moins une")
P("racine d'ordre IMPAIR sur la ligne dans ]c_{i−1}, c_i[ ; donc exactement un zero (avec multiplicite) dans la tranche, et c'est")
P("cette racine : elle est SIMPLE et ON ; aucun zero hors ligne avant le premier (N(c_0) = 0 et tranche 1 epuisee) ; aucun ne")
P("s'intercale ; aucun autre zero ne partage leurs hauteurs (un second point de meme hauteur porterait le compte de la tranche a 2).")
P("Ce certificat est EXTERNE (Arb, arrondis sortants) ; il n'est pas une preuve Lean ; il ne dit rien au-dela de c_3 ni de la")
P("transmission ON apres la troisieme racine.")
P("")
P("Zeta 23 (lu, non integre) : `zeta_local_zero_count_explicit` majore N(t, t+1] par 5,4·10⁸·log(|t| + 3) (≈ "
  f"{5.4e8*math.log(17):.2e} en t = 14) : majorant explicite local, inutilisable ici ; la forme quadratique (trace, norme de")
P("Frobenius, indice positif ; `lemmaR_tight_two`) ne produit que des proportions sur [T, 2T] au-dela d'un seuil non explicite : ")
P("aucun certificat local supplementaire pour les trois premiers zeros ; sa proportion asymptotique ne remplace pas ce comptage exact.")
P("")
with open(os.path.join(DATA, "e176_first_three_zeros_certificate.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["i", "cut_low", "cut_high", "N_low", "N_high", "root_ball"])
    for i in range(1, 4):
        w.writerow([i, cuts[i-1][0], cuts[i][0], i - 1, i, roots[i-1].str(20)])

# 4e region entiere T <= 240
NT = arb(240).zeta_nzeros()
M = int(float(NT.mid()))
zz = acb.zeta_zeros(1, M)
ords = [float(z.imag.mid()) for z in zz]
mids = [(ords[i] + ords[i + 1]) / 2 for i in range(M - 1)]
pts = [ords[0] / 2] + mids + [(ords[-1] + 240.0) / 2 if ords[-1] < 240 else ords[-1] + 0.01]
sg = []
for t in pts:
    z = Z_ball(t)
    sg.append(1 if z > 0 else (-1 if z < 0 else 0))
changes = sum(1 for i in range(len(sg) - 1) if sg[i] * sg[i + 1] < 0)
check(f"region T ≤ 240 : N(240) = {M} (Turing) et {changes} changements de signe certifies de Z : tous les zeros de la region "
      "sont sur la ligne et simples", changes == M and 0 not in sg)
P("")

# 4f tableau des filtres
P("### Tableau des filtres (grille du balayage, puis zeros certifies de la region)")
P("")
mask_geo = in2 & in3
mask_cell = mask_geo  # regle du pivot : unique cellule, n'elimine rien
mask_prime = mask_cell & (np.exp((PHI + K3 * PI) / T) > 2.0) & (np.exp((PHI + (K3 + 1) * PI) / T) < 5.0)
zr = []
PR = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
for n, t in enumerate(ords, start=1):
    ph = math.atan(2 * t)
    k3 = math.ceil((t * math.log(3) - ph) / PI) - 1
    k2 = math.ceil((t * math.log(2) - ph) / PI) - 1
    cm = math.exp((ph + k3 * PI) / t)
    cp = math.exp((ph + (k3 + 1) * PI) / t)
    zr.append((n, t, k2, k3, cm, cp, 0 <= k2 <= 50 and 0 <= k3 <= 50, cm > 2 and cp < 5))
with open(os.path.join(DATA, "e176_zeros_filters.csv"), "w", newline="") as f:
    w = csv.writer(f); w.writerow(["n", "T", "k2", "k3", "C_minus_cell3", "C_plus_cell3", "geo_ok", "prime_window_ok"]); w.writerows(zr)
z_geo = sum(1 for r in zr if r[6])
z_pr = sum(1 for r in zr if r[6] and r[7])
P("| contrainte | candidats avant | candidats apres | ce qu'elle elimine reellement | statut Lean |")
P("|---|---|---|---|---|")
P(f"| domaine 0 < β < 1, 0 < T ≤ 240 | -- | {NG} (grille) | -- | -- |")
P(f"| geometrique : 2 et 3 dans des cellules d'indice 0..50 | {NG} | {mask_geo.sum()} | T trop petit (C_0 ≥ q) ou trop grand (k > 50) ; aucune β | "
  "`every_real_in_unique_cell`, `contact_gt_one` [C] |")
P(f"| selection canonique (regle du pivot) | {mask_geo.sum()} | {mask_cell.sum()} | rien : cellule unique pour toute (β, T) | "
  "`pivotCoordinate_unique` [C] |")
P(f"| correspondance premiere (C⁻ > Occ = 2, C⁺ < p_next = 5 pour la cellule de p_min = 3) | {mask_cell.sum()} | {mask_prime.sum()} | "
  "les (β, T) dont la cellule de 3 contient aussi 2 ou atteint 5 ; region 2D restante | rang -> premier [C] ; fenetre : numerique |")
P(f"| ζ(β + iT) = 0 (certifie : Turing + Backlund + changements de signe) | region continue | {M} points (1/2, T_n) | tout hors des zeros | "
  "non compile (Arb, hors Lean) |")
P(f"| ζ = 0 ET correspondance premiere autour de 2 et 3 | {M} zeros | {z_pr} zeros | les zeros dont la cellule de 3 deborde ]2, 5[ | numerique |")
P("")
P(f"Zeros certifies de la region compatibles avec la cellule de 3 dans ]2, 5[ : {z_pr} sur {M} (rangs : "
  + ", ".join(str(r[0]) for r in zr if r[6] and r[7]) + ") : la contrainte autour de 2 et 3 ne distingue PAS le premier zero.")
check("le premier zero satisfait tous les filtres autour de 2 et 3", zr[0][6] and zr[0][7])
check("au moins un autre zero certifie satisfait les memes filtres (aucune selection du premier par 2 et 3)", z_pr >= 2)
P("")

# ------------------------------------------------------------------ 5. amorce et circularite
P("## 5. Question d'amorce")
P("")
P(f"Au premier zero (T₁ certifie ci-dessus, β = 1/2 certifie) : cellule de 3 = k = {zr[0][3]}, C⁻ = {zr[0][4]:.6f}, "
  f"C⁺ = {zr[0][5]:.6f} ; 2 est dans la cellule k = {zr[0][2]}.")
t1 = T1
for q in (2, 3):
    pos = (t1 * arb(q).log() - (2 * t1).atan()) / arb.pi()
    fr = pos - math.floor(float(pos.mid()))
    P(f"- position de {q} dans la Tour du premier zero : {pos.str(10)} (partie fractionnaire {fr.str(6)}, ni 0 ni 1 : {q} n'est PAS un contact).")
for q in (2, 3):
    x = t1 * arb(q).log()
    red = x - math.floor(float((x / arb.pi()).mid())) * arb.pi()
    inwin = bool(red > (t1).atan()) and bool(red < arb.pi() / 2)
    P(f"- a la hauteur T₁, {q} serait un contact pour un β ∈ ]0,1[ ssi T₁ log {q} mod π ∈ ]arctan T₁, π/2[ : "
      f"T₁ log {q} mod π = {red.str(8)} -> {'oui' if inwin else 'non'}.")
P("")
P("Reponse : les contraintes autour de 2 et 3 RECONNAISSENT une cellule compatible ; elles ne SELECTIONNENT pas le premier zero :")
P(f"- {mask_prime.sum()} points (β, T) de la grille et {z_pr} zeros certifies les satisfont ;")
P("- « 3 est le pivot » presuppose que le candidat est de rang 0 (n(z) = 0), donc qu'aucun zero n'est plus bas : c'est le comptage,")
P("  pas la Tour, qui le donne. Utiliser le pivot 3 avant le comptage est CIRCULAIRE (rang suppose) ;")
P("- la selection effective vient uniquement de ζ = 0 ET du comptage certifie (N(14) = 0, N(15) = 1, changement de signe), methodes")
P("  independantes de RH ; la Tour ne fait ensuite que relire (β, T) par l'inversion, exactement (section 3).")
P("")
P("| source de circularite possible | utilisee ici ? |")
P("|---|---|")
P("| rang du zero (pivot 3 = p_{n+1} avec n = 0) | seulement APRES le comptage certifie |")
P("| hauteur publiee | non avant la section 4 (balayage et fenetres sans aucun zero) ; les hauteurs viennent de acb.zeta_zeros |")
P("| statut ON | non suppose : certifie par changement de signe + comptage ; le balayage couvre β ∈ ]0,1[ |")
P("")

# ------------------------------------------------------------------ 6. engagement et transmission
P("## 6. Engagement et transmission : quatre questions separees")
P("")
ph_fr = []
for n, t in enumerate(ords[:M], start=1):
    q = PR[n] if n < len(PR) else None
    if q is None:
        break
    pos = (t * math.log(q) - math.atan(2 * t)) / PI
    ph_fr.append(pos - math.floor(pos))
P("1. EXISTENCE DU PREMIER ON : certifiee (section 4), hors Lean, independante de RH.")
P("2. ENGAGEMENT D'UNE PROPRIETE : les proprietes lues par l'inversion au premier zero sont (β, T) eux-memes ; aucune autre")
P("   grandeur de Tour n'est acquise. Candidates testees sur les zeros certifies de la region :")
P(f"   - position de p_min dans sa cellule (rangs 1..{len(ph_fr)}) : min {min(ph_fr):.3f}, max {max(ph_fr):.3f} : NON conservee ;")
P("   - fenetre de branche ]arctan T, π/2[ : vraie pour TOUT β ∈ ]0,1[ (compile : `radial_lt_one_iff_branch`), ne lit pas β = 1/2 ;")
P("   - β = 1/2 lui-meme : c'est la propriete a transmettre, pas une propriete acquise par la Tour.")
P("3. CONSERVATION : aucune loi de transport (β_e, T_e) -> (β_l, T_l) n'est derivee ; l'inversion de l lit SEULEMENT les contacts")
P("   de l (compile : `inversion_reads_own_contacts`) ; deux racines successives ne sont pas une racine deplacee.")
P("4. EXCLUSION DU PROCHAIN OFF : sous la coupure, par le comptage certifie (E174) ; au-dela, rien (ouvert, but du build).")
P("")

# ------------------------------------------------------------------ 7. Rosser
P("## 7. Bornes attribuees a Rosser : derivation explicite")
P("")
P("Enonce cite (Rosser 1941, theoreme 19 ; litterature, NI Lean NI Arb) : pour T ≥ 2,")
P("|N(T) − F(T)| < E(T), F(T) = (T/2π) log(T/2π) − T/2π + 7/8, E(T) = 0.137 log T + 0.443 log log T + 1.588,")
P("N(T) = nombre de zeros 0 < Re s < 1, 0 < Im s ≤ T, AVEC multiplicite (convention de Rosser ; a une ordonnee de zero, la")
P("valeur moyenne des limites a gauche et a droite ; F et E continues, donc la borne vaut aussi aux limites N(T±0) avec ≤).")
P("")
P("Derivations (aucune autre hypothese ; F'(t) = log(t/2π)/2π croissante pour t > 2π) :")
P("- FIBRE : N(T₀+0) − N(T₀−0) ≤ (F(T₀) + E(T₀)) − (F(T₀) − E(T₀)) = 2E(T₀) : points (avec multiplicite) a la hauteur T₀")
P("  ≤ 2E(T₀), donc ≤ ⌊2E(T₀)⌋ si 2E(T₀) n'est pas entier (inegalite large aux limites). T₀ ≥ 2.")
P("- A (m transitions, m + 1 membres dans [a, b], 2 ≤ a) : m + 1 ≤ N(b+0) − N(a−0) ≤ F(b) − F(a) + E(a) + E(b)")
P("  ≤ (b − a)·log(b/2π)/2π + E(a) + E(b) (b > 2π), d'ou b − a ≥ 2π(m + 1 − E(a) − E(b))/log(b/2π).")
P("- B (aucun zero dans ]a, b[, 2π < a) : 0 = N(b−0) − N(a+0) ≥ F(b) − F(a) − E(a) − E(b) ≥ (b − a)·log(a/2π)/2π − E(a) − E(b),")
P("  d'ou b − a ≤ 2π(E(a) + E(b))/log(a/2π).")
P("")
P("| T | E(T) (boule Arb) | 2E(T) | ⌊2E⌋ certifie | ecart max B a T (b ≈ a) | observe (5000 zeros) |")
P("|---|---|---|---|---|---|")
gaps = np.diff(np.loadtxt(os.path.join(DATA, "odlyzko_zeros1_first5000.txt")))
gz = np.loadtxt(os.path.join(DATA, "odlyzko_zeros1_first5000.txt"))
for Tv in (100, 543.0857, 5448.3852):
    t = arb(Tv)
    E = arb("0.137") * t.log() + arb("0.443") * t.log().log() + arb("1.588")
    fl = math.floor(float((2 * E).lower()))
    okfl = math.floor(float((2 * E).upper())) == fl
    Bb = 2 * arb.pi() * 2 * E / (t / (2 * arb.pi())).log()
    near = (gz > Tv * 0.8) & (gz < Tv)
    obs = gaps[near[:-1]].max() if near[:-1].any() else float("nan")
    P(f"| {Tv} | {E.str(10)} | {(2*E).str(8)} | {fl if okfl else 'indecis'} | {Bb.str(6)} | ecart max sur [0.8T, T] : {obs:.4f} |")
P("")
P("Statuts : borne DEMONTREE = le theoreme de Rosser (cite) et les trois derivations ci-dessus (algebre exacte) ; calcul CERTIFIE =")
P("les colonnes Arb (arrondis sortants, constantes 0.137 / 0.443 / 1.588 lues comme decimales exactes) ; OBSERVE = la derniere colonne.")
P("")

P("## 8. Bilan")
P("")
P(f"{NCHK[1]}/{NCHK[0]} PASS ; duree {time.time()-t0:.0f} s.")
with open(OUT, "w") as f:
    f.write("\n".join(lines) + "\n")
sys.exit(0 if NCHK[0] == NCHK[1] else 1)
