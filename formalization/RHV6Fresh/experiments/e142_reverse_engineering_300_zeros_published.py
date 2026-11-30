#!/usr/bin/env python3
"""
E142 numérique — rétro-ingénierie des 300 premiers zéros (hauteurs publiées d'Odlyzko ; 2026-10-01).

But : chercher dans les données le motif et les formules qui prédisent le membre suivant depuis
l'arithmétique (entiers, premiers, poids Λ), en variables de Tour (φ = arctan(2T), X = T·log q − φ,
relation tangentielle tan(T·log C) = T/β).

Conventions (rangs 1-basés) : membre n de hauteur T_n, Occ = p_n, p_min = p_{n+1}.
Contrôle numérique ; aucune clôture ; aucun zéro n'est supposé hors ligne.
"""
import math, os
import numpy as np
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
D300 = os.path.join(HERE, "data", "odlyzko_zeros1_first300.txt")
OUT = os.path.join(HERE, "e142_reverse_engineering_300_zeros_published_output.md")
G = np.array([float(l) for l in open(D300) if l.strip()][:300])
assert len(G) == 300
NZ = 300
rng = np.random.default_rng(142)

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = np.array(primes_upto(3000)[:302], dtype=float)   # p_1 .. p_302

def Lam(n):
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        m = p
        while m < n: m *= p
        if m == n: return math.log(p)
    return 0.0

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

# ------------------------------------------------------------------ fonctions de la hauteur seule
def theta(t):
    t = np.asarray(t, dtype=float)
    return t/2*np.log(t/(2*np.pi)) - t/2 - np.pi/8 + 1/(48*t) + 7/(5760*t**3)
def theta_inv(y, lo=8.0, hi=600.0):
    for _ in range(80):
        mid = 0.5*(lo+hi)
        if theta(mid) < y: lo = mid
        else: hi = mid
    return 0.5*(lo+hi)
assert abs(float(mp.siegeltheta(100)) - float(theta(100.0))) < 1e-8

def z_main(t, nmax=None):
    """Somme principale : 2 Σ_{n≤N} n^{-1/2} cos(θ(T) − T log n), N = ⌊√(T/2π)⌋ (ou nmax fixé)."""
    t = np.asarray(t, dtype=float)
    N = np.floor(np.sqrt(t/(2*np.pi))).astype(int)
    th = theta(t); z = np.zeros_like(t)
    top = int(N.max()) if nmax is None else nmax
    for n in range(1, top+1):
        mask = (N >= n) if nmax is None else np.ones_like(t, dtype=bool)
        z += np.where(mask, 2*n**-0.5*np.cos(th - t*math.log(n)), 0.0)
    return z
def z_rs(t):
    """Somme principale + premier terme du reste de Riemann–Siegel."""
    t = np.asarray(t, dtype=float)
    a = np.sqrt(t/(2*np.pi)); N = np.floor(a); p = a - N
    den = np.cos(2*np.pi*p)
    den = np.where(np.abs(den) < 1e-9, 1e-9, den)
    psi = np.cos(2*np.pi*(p*p - p - 1/16))/den
    return z_main(t) + (-1.0)**(N-1) * (t/(2*np.pi))**-0.25 * psi

def roots_on_grid(f, lo=10.0, hi=543.0, h=0.004):
    t = np.arange(lo, hi, h); v = f(t)
    idx = np.where(np.sign(v[:-1])*np.sign(v[1:]) < 0)[0]
    r = []
    for i in idx:
        a, b = t[i], t[i+1]; fa = v[i]
        for _ in range(40):
            m = 0.5*(a+b); fm = float(f(np.array([m]))[0])
            if fa*fm <= 0: b = m
            else: a, fa = m, fm
        r.append(0.5*(a+b))
    return np.array(r)

spacing = 2*np.pi/np.log(G/(2*np.pi))        # espacement moyen local
P("# E142 numérique — rétro-ingénierie des 300 premiers zéros")
P()
P("Données : 300 hauteurs publiées (Odlyzko), premiers p_1..p_301. Variables de Tour : φ = arctan(2T), "
  "X_T(q) = T·log q − φ. Toutes les hauteurs des données sont en ligne : le résidu de changement lu vaut 0 "
  "sur les 299 passages ; la question est ce qui le prédit.")
P()

# ------------------------------------------------------------------ 1. balayage aveugle
P("## 1. Balayage aveugle : grammaire première et Tour contre le pas de hauteur")
P()
phi = np.arctan(2*G)
pn, pn1 = PR[:300], PR[1:301]
Xocc = G*np.log(pn) - phi
Xmin = G*np.log(pn1) - phi
s_norm = np.diff(G)/spacing[:-1]                       # pas de hauteur normalisé, passages 1..299
gram_res = theta(G)/np.pi + 1 - (np.arange(1, 301) - 0.5)   # écart au rang
feats = {
    "écart g_n = p_{n+1} − p_n": (pn1 - pn)[:299],
    "g_n mod 6": ((pn1 - pn) % 6)[:299],
    "log(p_{n+1}/p_n)": np.log(pn1/pn)[:299],
    "T_n·log(p_{n+1}/p_n)": (G*np.log(pn1/pn))[:299],
    "u = frac(X(p_min)/π)": np.mod(Xmin/np.pi, 1)[:299],
    "cos X(p_min)": np.cos(Xmin)[:299],
    "sin X(p_min)": np.sin(Xmin)[:299],
    "cos X(Occ)": np.cos(Xocc)[:299],
    "sin X(Occ)": np.sin(Xocc)[:299],
}
def perm_p(a, b, n=2000):
    r0 = abs(np.corrcoef(a, b)[0, 1]); c = 0
    for _ in range(n):
        if abs(np.corrcoef(a, rng.permutation(b))[0, 1]) >= r0: c += 1
    return np.corrcoef(a, b)[0, 1], (c+1)/(n+1)
P("| variable (départ) | corr. avec le pas normalisé ΔT/esp. | p (permutation) | corr. avec l'écart au rang de l'arrivée | p |")
P("|---|---|---|---|---|")
for k, v in feats.items():
    r1, p1 = perm_p(v, s_norm); r2, p2 = perm_p(v, gram_res[1:])
    P(f"| {k} | {r1:+.3f} | {p1:.3f} | {r2:+.3f} | {p2:.3f} |")
P()
P("Lecture : seuil 0,05 corrigé pour 18 tests = 0,003.")
P()

# ------------------------------------------------------------------ 2. loi du rang
P("## 2. Formule 1 — le rang donne la hauteur (terme n = 1)")
P()
That = np.array([theta_inv((n - 1.5)*np.pi) for n in range(1, 301)])
e1 = (G - That)/spacing
P("Formule : θ(T̂_n) = (n − 3/2)·π, θ(T) = (T/2)·log(T/2π) − T/2 − π/8 + 1/(48T). C'est le changement de signe du seul "
  "terme n = 1 de la somme, 2·cos θ(T).")
P()
P(f"- erreur (T_n − T̂_n) en espacements moyens : moyenne {e1.mean():+.3f}, écart-type {e1.std():.3f}, max |.| {np.abs(e1).max():.3f}")
P(f"- |écart au rang| < 1/2 (loi de Gram) : {(np.abs(gram_res) < 0.5).sum()}/300 ; < 1 : {(np.abs(gram_res) < 1).sum()}/300")
P()

# ------------------------------------------------------------------ 3. formule tangentielle exacte
P("## 3. Formule 2 — relation tangentielle des hauteurs (entiers ≤ √(T/2π))")
P()
P("Avec C_N(T) = Σ_{n≤N} n^{-1/2}·cos(T log n), S_N(T) = Σ_{n≤N} n^{-1/2}·sin(T log n), N = ⌊√(T/2π)⌋ :")
P()
P("    membre en ligne à la hauteur T  ⟺  C_N·cos θ(T) + S_N·sin θ(T) + reste = 0  ⟺  tan θ(T) = −C_N(T)/S_N(T) (au reste près)")
P()
P("En variables de Tour : T·log n = X_T(n) + φ(T), tan φ = 2T ; la somme est Σ n^{-1/2}·cos(X_T(n) − κ(T)), κ = θ − φ. "
  "Pour T ≤ 542, N ≤ 9 : seuls les entiers 1..9 (premiers 2, 3, 5, 7) entrent.")
P()
P("| termes retenus | racines trouvées dans [10, 543] | appariées aux 300 | erreur médiane (esp.) | erreur max (esp.) |")
P("|---|---|---|---|---|")
def report(name, f):
    r = roots_on_grid(f)
    if len(r) == NZ:
        e = np.abs(r - G)/spacing; ok = NZ
    else:
        j = np.clip(np.searchsorted(r, G), 1, len(r)-1)
        near = np.where(np.abs(r[j]-G) < np.abs(r[j-1]-G), r[j], r[j-1])
        e = np.abs(near - G)/spacing; ok = int((e < 0.5).sum())
    P(f"| {name} | {len(r)} | {ok} | {np.median(e):.2e} | {e.max():.2e} |")
    return r
for m in (1, 2, 3, 5, 7):
    report(f"n ≤ {m} (troncature fixe)", lambda t, m=m: z_main(t, nmax=m))
report("n ≤ N(T), sans reste", z_main)
r_rs = report("n ≤ N(T) + premier terme du reste", z_rs)
P()
if len(r_rs) == NZ:
    succ_err = np.abs(r_rs[1:] - G[1:])
    P(f"Prédicteur du successeur (hauteur) : depuis T_n, la racine suivante de la formule 2 avec reste. "
      f"299/299 passages, erreur absolue médiane {np.median(succ_err):.2e}, max {succ_err.max():.2e}.")
P()

# ------------------------------------------------------------------ 4. loi des poids (Landau)
P("## 4. Formule 3 — les poids exacts Λ(x) dans les positions (moyenne sur les membres)")
P()
Lnorm = G[-1]/(2*np.pi*NZ)
P("Motif détecté : pour x entier fixé, la moyenne sur les 300 membres de cos(T_n·log x) n'est pas nulle quand x est une "
  "puissance de premier. Formule (Landau, 1911, littérature) : Σ_{T_n ≤ T} x^{ρ_n} = −(T/2π)·Λ(x) + O(log T), soit en ligne")
P()
P(f"    moyenne_n cos(T_n log x) ≈ −(T/(2π·N))·Λ(x)/√x,   T/(2π·N) = {Lnorm:.4f},   moyenne_n sin(T_n log x) ≈ 0")
P()
P("| x | Λ(x) | cos mesuré | cos prédit | sin mesuré |")
P("|---|---|---|---|---|")
xs = list(range(2, 41)); meas = []; pred = []
for x in xs:
    c = float(np.mean(np.cos(G*math.log(x)))); s = float(np.mean(np.sin(G*math.log(x))))
    pr = -Lnorm*Lam(x)/math.sqrt(x); meas.append(c); pred.append(pr)
    if x <= 17 or Lam(x) > 0:
        P(f"| {x} | {Lam(x):.3f} | {c:+.4f} | {pr:+.4f} | {s:+.4f} |")
meas = np.array(meas); pred = np.array(pred)
isp = pred != 0
P()
P(f"- corrélation mesuré/prédit sur x = 2..40 : {np.corrcoef(meas, pred)[0,1]:+.3f}")
P(f"- puissances de premiers ({isp.sum()}) : moyenne mesurée {meas[isp].mean():+.4f}, prédite {pred[isp].mean():+.4f}")
P(f"- autres entiers ({(~isp).sum()}) : moyenne mesurée {meas[~isp].mean():+.4f}, écart-type {meas[~isp].std():.4f} "
  f"(bruit attendu 1/√(2N) = {1/math.sqrt(2*NZ):.4f})")
sinX = np.array([np.mean(np.sin(G*math.log(x) - phi)) for x in (2, 3, 4, 5, 7)])
P(f"- en variables de Tour, moyenne de sin X_n(x) pour x = 2, 3, 4, 5, 7 : " + ", ".join(f"{v:+.3f}" for v in sinX)
  + " (cos(T log x) = −sin X à 1/(2T) près : les puissances de premiers sont décalées vers le milieu de cellule)")
Rocc = abs(np.mean(np.exp(1j*Xocc))); Rmin = abs(np.mean(np.exp(1j*Xmin)))
P(f"- position de l'occurrence propre : longueur résultante de e^(iX_n(p_n)) = {Rocc:.3f} (p ≈ {math.exp(-NZ*Rocc**2):.2f}), "
  f"de e^(iX_n(p_(n+1))) = {Rmin:.3f} (p ≈ {math.exp(-NZ*Rmin**2):.2f})")
P()

# ------------------------------------------------------------------ 5. prédicteur du régime
P("## 5. Prédicteur du changement : comptage contre changements de signe")
P()
P("D̂ sur un intervalle de hauteurs = (nombre de membres comptés par le principe de l'argument) − (changements de signe "
  "de la fonction réelle sur la ligne). Aucune lecture de β : le comptage lit la fonction sur un contour, les changements "
  "de signe lisent la formule 2. Intervalles choisis sans les zéros : points de Gram θ(g_m) = m·π.")
P()
mp.mp.dps = 15
def S_arg(t, steps=160):
    """(1/π)·arg ζ(1/2 + it) par variation continue depuis σ = 4."""
    sig = 0.5 + 3.5*(np.linspace(1, 0, steps+1)**2)
    tot = 0.0; prev = mp.zeta(mp.mpc(sig[0], t)); a0 = float(mp.arg(prev))
    for s in sig[1:]:
        cur = mp.zeta(mp.mpc(s, t)); tot += float(mp.arg(cur/prev)); prev = cur
    return (a0 + tot)/math.pi
gram = [theta_inv(m*np.pi) for m in range(-1, 400)]
gram = [g for g in gram if g < 543.5]
Nc = []
for g in gram:
    val = 1 + float(theta(g))/math.pi + S_arg(g)
    assert abs(val - round(val)) < 0.05, (g, val)
    Nc.append(int(round(val)))
tgrid = np.arange(9.0, 543.6, 0.01)
zex = np.array([float(mp.siegelz(t)) for t in tgrid])
sc_t = tgrid[:-1][np.sign(zex[:-1])*np.sign(zex[1:]) < 0]
dN = np.diff(Nc)
sc = np.array([int(((sc_t >= a) & (sc_t < b)).sum()) for a, b in zip(gram[:-1], gram[1:])])
Dhat = dN - sc
P(f"- intervalles de Gram : {len(dN)} ; membres comptés : {int(dN.sum())} ; changements de signe : {int(sc.sum())}")
P(f"- intervalles à 1 membre : {(dN == 1).sum()}, à 0 : {(dN == 0).sum()}, à 2 : {(dN == 2).sum()}, à ≥ 3 : {(dN >= 3).sum()}")
P(f"- D̂ = 0 sur {(Dhat == 0).sum()}/{len(Dhat)} intervalles ; max |D̂| = {int(np.abs(Dhat).max())}")
bad = [i-1 for i in range(len(dN)) if dN[i] != 1]
P(f"- intervalles où la loi de Gram manque (indice m de [g_m, g_(m+1))) : {bad[:14]}{' …' if len(bad) > 14 else ''} ; "
  f"D̂ y vaut {sorted(set(int(Dhat[i+1]) for i in bad)) if bad else []}")
P()
# contrôle : fonction fixe sans premiers (zéros 1/2 ± i, 1/4 ± 2i, 3/4 ± 2i), réelle sur la ligne
def W(s): return ((s-0.5)**2 + 1)*((s-0.25)**2 + 4)*((s-0.75)**2 + 4)
tw = np.arange(0.2, 3.0, 0.001)
wl = np.array([W(complex(0.5, t)).real for t in tw])
assert max(abs(W(complex(0.5, t)).imag) for t in tw) < 1e-9
def count_W(t0, t1):
    zs = [complex(0.5, 1), complex(0.25, 2), complex(0.75, 2)]
    return sum(1 for z in zs if t0 < z.imag <= t1)
for a, b in ((0.5, 1.5), (1.5, 2.5)):
    c = int((np.sign(wl[:-1])*np.sign(wl[1:]) < 0)[(tw[:-1] >= a) & (tw[:-1] < b)].sum())
    P(f"- contrôle, fonction fixe sans premiers, hauteurs ]{a}, {b}] : membres {count_W(a, b)}, changements de signe {c}, D̂ = {count_W(a, b) - c}")
P()

# ------------------------------------------------------------------ 6. bilan
P("## 6. Bilan")
P()
P("| formule | lit | prédit | portée |")
P("|---|---|---|---|")
P("| 1. θ(T̂_n) = (n − 3/2)π | le rang seul | la hauteur à une fraction d'espacement | approchée ; c'est le terme n = 1 |")
P("| 2. tan θ(T) = −C_N(T)/S_N(T) + reste | les entiers ≤ √(T/2π), donc les premiers ≤ √(T/2π) | la hauteur du successeur en ligne | exacte au reste près ; une seule équation réelle : elle ne peut produire que des membres en ligne |")
P("| 3. moyenne cos(T_n log x) = −c·Λ(x)/√x | le poids exact Λ(x) | le biais des positions des puissances de premiers | collective (moyenne sur les membres), pas un membre isolé |")
P("| 4. D̂ = comptage − changements de signe | la fonction sur un contour et sur la ligne | le résidu de changement, sans lire β | exacte pour toute fonction réelle sur la ligne (elle se déclenche dans le contrôle) ; nulle sur les 300 intervalles ; nulle à toute hauteur ⟹ cible |")
P()
P("Ce que les données ne montrent pas : une formule qui donne D̂ = 0 à toute hauteur. La formule 2 localise chaque membre "
  "en ligne ; qu'elle les localise tous est l'égalité du comptage et des changements de signe, vérifiée ici intervalle par "
  "intervalle, non démontrée en général.")

open(OUT, "w").write("\n".join(out) + "\n")
