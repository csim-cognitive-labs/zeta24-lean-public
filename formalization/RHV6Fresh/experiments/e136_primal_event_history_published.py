#!/usr/bin/env python3
"""
E136 — événement premier complet, histoire cumulative et préfixes spectraux
(hauteurs publiées d'Odlyzko, 5000 premières ; 2026-09-30).

Conventions (rangs 0-basés, p_0 = 2) : le membre de rang k a Occ = p_k, p_min = p_{k+1} ;
le raccord entre les membres k et k+1 est au premier partagé M_k = p_{k+1}.
Amplitude d'un membre (β,T) en x : A(x) = x^β / sqrt(β²+T²) ; R_k = A_{k+1}(M_k)/A_k(M_k).
Contrôle numérique ; aucune clôture.
"""
import math, os
import numpy as np
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
D5000 = os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")
OUT = os.path.join(HERE, "e136_primal_event_history_published_output.md")
G = np.array([float(l) for l in open(D5000) if l.strip()][:5000])
assert len(G) == 5000

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
PR = primes_upto(200000)
assert len(PR) > 10002
PRA = np.array(PR, dtype=np.int64)
LPR = np.log(PRA.astype(float))

out = []
def P(s=""):
    out.append(s); print(s, flush=True)

# ---------------------------------------------------------------- mondes (copiés de e135)
def world_A():
    return [(0.5, g) for g in G]
def world_C(d):
    w = []
    for g in G:
        w.append((0.5 - d, g)); w.append((0.5 + d, g))
    return w
def world_D(d, k):
    w = world_A()
    m = 0.5 * (G[k] + G[k + 1])
    w[k] = (0.5 - d, m); w[k + 1] = (0.5 + d, m)
    return w

def lam(n):
    for p in PR:
        if p > n: return 0.0
        m = p
        while m < n: m *= p
        if m == n: return math.log(p)
    return 0.0
LAM = [0.0] + [lam(n) for n in range(1, 201)]
HALF_LOG2 = 0.5 * math.log(2)

def psi_true(x, d=None):
    if d is None: return sum(LAM[n] for n in range(1, int(x) + 1))
    return sum(LAM[n] * (n ** d + n ** (-d)) for n in range(1, int(x) + 1))
def psi_zero_side(x, shift):
    """(e135, inchangée) Σ_{n≤x} Λ(n) n^{shift} par la formule explicite de −ζ'/ζ(s−shift), 5000 hauteurs."""
    lx = math.log(x)
    rho = 0.5 + shift + 1j * G
    zsum = 2 * np.sum((np.exp(rho * lx) / rho).real)
    main = x ** (1 + shift) / (1 + shift)
    triv = sum(x ** (-2 * k + shift) / (2 * k - shift) for k in range(1, 60))
    c0 = -float((mp.diff(mp.zeta, -shift) / mp.zeta(-shift)).real)
    return main - zsum + triv + c0
def psi_rho(x, rho):
    """formule explicite de ζ (terme principal x, constantes de ζ) pour un tableau de zéros rho."""
    lx = math.log(x)
    zsum = 2 * np.sum((np.exp(rho * lx) / rho).real)
    return x - zsum - math.log(2 * math.pi) - 0.5 * math.log(1 - x ** -2)
def psi_world(x, w):
    """(e135) même formule, monde w = liste (β,T)."""
    return psi_rho(x, np.array([complex(b, t) for b, t in w]))

P("# E136 — événement premier complet, histoire cumulative et préfixes spectraux (hauteurs publiées d'Odlyzko)")
P()
P("Date : 2026-09-30.")
P()
P("Contrôle numérique ; aucune clôture. RH_FOUND=FALSE.")
P()
P("Conventions : rangs 0-basés, p_0 = 2 ; le membre de rang k a Occ = p_k et p_min = p_{k+1} ; le raccord "
  "k→k+1 est au premier partagé M_k = p_{k+1} ; A(x) = x^β/√(β²+T²) ; R_k = A_{k+1}(M_k)/A_k(M_k).")
P()

# ================================================================= PANNEAU 1
P("## Panneau 1 — L'événement premier complet à chaque raccord")
P()
ns = np.arange(3, 4999)                       # n = 3 .. 4998
pn, pm, pp = PRA[ns], PRA[ns - 1], PRA[ns + 1]
gin, gout = pn - pm, pp - pn
st, stm, stp = pn % 6, pm % 6, pp % 6
cin, cout = gin % 6, gout % 6
a_bad = int(np.sum(~np.isin(st, [1, 5])))
b_bad = int(np.sum(~np.isin(cin, [0, 2, 4])) + np.sum(~np.isin(cout, [0, 2, 4])))
def viol(c, s0, s1):
    v = 0
    v += int(np.sum((c == 2) != ((s0 == 5) & (s1 == 1))))
    v += int(np.sum((c == 4) != ((s0 == 1) & (s1 == 5))))
    v += int(np.sum((c == 0) != (s0 == s1)))
    return v
c_in = viol(cin, stm, st)
c_out = viol(cout, st, stp)
# (d) alternance du squelette : écarts p_{k+1}-p_k pour k >= 2 (jusqu'à k = 4998)
ks = np.arange(2, 4999)
gc = (PRA[ks + 1] - PRA[ks]) % 6
nz = gc[gc != 0]
d_eq = int(np.sum(nz[1:] == nz[:-1]))
P("| grandeur | valeur mesurée |")
P("|---|---|")
P(f"| événements (n = 3 … 4998) | {len(ns)} |")
P(f"| (a) états p_n mod 6 hors {{1,5}} | {a_bad} |")
P(f"| (b) classes (g_in mod 6, g_out mod 6) hors {{0,2,4}} (entrantes + sortantes) | {b_bad} |")
P(f"| (c) violations classe ↔ transition, écart entrant (p_{{n−1}}→p_n) | {c_in} |")
P(f"| (c) violations classe ↔ transition, écart sortant (p_n→p_{{n+1}}) | {c_out} |")
P(f"| (d) écarts k = 2 … 4998 : classes non nulles retenues | {len(nz)} |")
P(f"| (d) deux classes non nulles consécutives égales | {d_eq} |")
P(f"| écarts entrants de classe 0 / 2 / 4 | {int(np.sum(cin==0))} / {int(np.sum(cin==2))} / {int(np.sum(cin==4))} |")
P(f"| écarts sortants de classe 0 / 2 / 4 | {int(np.sum(cout==0))} / {int(np.sum(cout==2))} / {int(np.sum(cout==4))} |")
P(f"| états p_n mod 6 = 1 / 5 | {int(np.sum(st==1))} / {int(np.sum(st==5))} |")
P()
P("(e) Tableau de contingence (classe entrante en ligne, classe sortante en colonne) :")
P()
P("| entrante \\ sortante | 0 | 2 | 4 | total |")
P("|---|---|---|---|---|")
for a in (0, 2, 4):
    r = [int(np.sum((cin == a) & (cout == b))) for b in (0, 2, 4)]
    P(f"| {a} | {r[0]} | {r[1]} | {r[2]} | {sum(r)} |")
tot = [int(np.sum(cout == b)) for b in (0, 2, 4)]
P(f"| total | {tot[0]} | {tot[1]} | {tot[2]} | {sum(tot)} |")
P()
P("Ligne factuelle : comptages sur les raccords de rang n = 3 … 4998, prédécesseur p_{n−1} > 3.")
P()

# ================================================================= PANNEAU 2
P("## Panneau 2 — Charge cumulée de l'histoire")
P()
def arrays(w):
    b = np.array([x[0] for x in w], float); t = np.array([x[1] for x in w], float)
    return b, t
def identity_gap(w):
    b, t = arrays(w); n = len(w) - 1
    N = np.sqrt(b * b + t * t)
    lM = LPR[1:n + 1]
    # côté droit : log N0 − log Nn + β_n log M_{n−1} − β_0 log M_0 + Σ_{k=1}^{n−1} β_k (log M_{k−1} − log M_k)
    rhs = (math.log(N[0]) - math.log(N[n]) + b[n] * lM[n - 1] - b[0] * lM[0]
           + np.sum(b[1:n] * (lM[:n - 1] - lM[1:n])))
    # lhs par produit direct des R_k en log (indépendant de la réécriture)
    lhs2 = np.sum(b[1:] * lM - np.log(N[1:]) - (b[:-1] * lM - np.log(N[:-1])))
    return lhs2, rhs, abs(lhs2 - rhs)
DEL = [0.05, 0.25, 0.45]
worlds = [("A", "—", world_A())] + [("C", d, world_C(d)) for d in DEL] + [("D(0.25, 101)", 0.25, world_D(0.25, 101))]
P("Identité : Π_{k=0}^{n−1} R_k = (N_0/N_n)·(M_{n−1}^{β_n}/M_0^{β_0})·Π_{k=1}^{n−1}(M_{k−1}/M_k)^{β_k}, en logarithmes, n = dernier rang.")
P()
P("| monde | δ | membres | n | log Π R_k | log côté droit | écart absolu |")
P("|---|---|---|---|---|---|---|")
for name, d, w in worlds:
    l, r, e = identity_gap(w)
    P(f"| {name} | {d} | {len(w)} | {len(w)-1} | {l:.12f} | {r:.12f} | {e:.3e} |")
P()
P("Ligne factuelle : écart absolu entre les deux membres de l'identité (calculs en flottants double précision).")
P()
P("Charge de l'histoire : log C_n = Σ_{k=1}^{n−1} (β_k − 1/2)·log(M_{k−1}/M_k), M_{k−1} = p_k, M_k = p_{k+1}.")
P()
def history(w):
    b, _ = arrays(w); n = len(w) - 1
    k = np.arange(1, n)
    terms = (b[1:n] - 0.5) * (LPR[k] - LPR[k + 1])
    cs = np.cumsum(terms)
    return terms, cs
P("| monde | δ | log C final | min sommes partielles | max sommes partielles | facteur > 1 | facteur = 1 | facteur < 1 |")
P("|---|---|---|---|---|---|---|---|")
HIST = {}
for name, d, w in worlds:
    terms, cs = history(w); HIST[name, d] = (terms, cs)
    P(f"| {name} | {d} | {cs[-1]:+.9f} | {cs.min():+.9f} | {cs.max():+.9f} | "
      f"{int(np.sum(terms > 0))} | {int(np.sum(terms == 0))} | {int(np.sum(terms < 0))} |")
P()
P("Ligne factuelle : k = 1 … n−1 ; « facteur » = (p_k/p_{k+1})^{β_k − 1/2}, comparé à 1 par le signe exact de l'exposant × log.")
P()
P("Fibres du monde C(δ) : paire de rangs (2j, 2j+1), M₁ = p_{2j}, M₂ = p_{2j+1}, M₃ = p_{2j+2}, contribution δ·log(M₂²/(M₁M₃)). "
  "Fibres complètes retenues : j = 1 … 4998 (les rangs 0, 1 et 9998, 9999 sont aux bords de la somme k = 1 … n−1).")
P()
P("| δ | fibres > 0 | fibres < 0 | fibres = 0 | Σ contributions des fibres | log C final | écart (log C − Σ fibres) | contribution de bord calculée (k=1 et k=n−1) | résidu |")
P("|---|---|---|---|---|---|---|---|---|")
for d in DEL:
    terms, cs = HIST["C", d]
    j = np.arange(1, 4999)
    contrib = d * (2 * LPR[2 * j + 1] - LPR[2 * j] - LPR[2 * j + 2])
    sf = float(np.sum(contrib)); lc = float(cs[-1])
    # bord : membre k=1 (β = 1/2+δ, facteur (p_1/p_2)^δ) et membre k=n−1 = 9998 (β = 1/2−δ, facteur (p_9998/p_9999)^{−δ})
    edge = d * (LPR[1] - LPR[2]) + (-d) * (LPR[9998] - LPR[9999])
    P(f"| {d} | {int(np.sum(contrib > 0))} | {int(np.sum(contrib < 0))} | {int(np.sum(contrib == 0))} | "
      f"{sf:+.9f} | {lc:+.9f} | {lc - sf:+.3e} | {edge:+.3e} | {lc - sf - edge:+.3e} |")
P()
P("Ligne factuelle : le membre k = 1 est de β = 1/2+δ et le membre k = n−1 = 9998 de β = 1/2−δ ; le bord est calculé explicitement ci-dessus.")
P()
wD = world_D(0.25, 101)
terms, cs = HIST["D(0.25, 101)", 0.25]
fib = 0.25 * (2 * LPR[102] - LPR[101] - LPR[103])
P("Monde D(0.25, 101) (paire aux rangs 101 = 1/2−0.25 et 102 = 1/2+0.25, M₁ = p_101, M₂ = p_102, M₃ = p_103) :")
P()
P("| log C final | δ·log(M₂²/(M₁M₃)) de sa fibre | différence | M₁, M₂, M₃ |")
P("|---|---|---|---|")
P(f"| {cs[-1]:+.12f} | {fib:+.12f} | {cs[-1]-fib:+.3e} | {PR[101]}, {PR[102]}, {PR[103]} |")
P()
P("Ligne factuelle : tous les autres membres du monde D ont β = 1/2 (facteur exactement 1).")
P()

# ================================================================= PANNEAU 3
P("## Panneau 3 — Préfixes spectraux et reconstruction du poids")
P()
NN = np.arange(2, 201)
PRIMES200 = [n for n in range(2, 201) if LAM[n] > 0 and n in set(PR)]
def psi_prefix_vec(xs, rho):
    """ψ_K(x) pour un vecteur xs et un tableau de zéros rho (même formule que psi_rho)."""
    lx = np.log(xs)
    zsum = np.empty(len(xs))
    for i in range(0, len(xs), 100):
        blk = lx[i:i + 100]
        zsum[i:i + 100] = 2 * np.sum((np.exp(np.outer(blk, rho)) / rho[None, :]).real, axis=1)
    return xs - zsum - math.log(2 * math.pi) - 0.5 * np.log(1 - xs ** -2.0)
def weights(rho, ns_):
    return psi_prefix_vec(ns_ + 0.5, rho) - psi_prefix_vec(ns_ - 0.5, rho)
LAMV = np.array([LAM[n] for n in NN])
P("Monde A, canal tronqué aux K premières hauteurs ; w_K(n) = ψ_K(n+½) − ψ_K(n−½), n = 2 … 200 ; « résolu » : |w_K(n) − Λ(n)| < ½·log 2 = "
  f"{HALF_LOG2:.6f}.")
P()
P("| K | entiers résolus / 199 | premiers ≤ 200 résolus / 46 | plus grand N (tous n ≤ N résolus ; 1 si n=2 non résolu) | erreur max n ≤ 50 | erreur max n ≤ 200 |")
P("|---|---|---|---|---|---|")
isprime = np.array([n in set(PRIMES200) for n in NN])
assert int(isprime.sum()) == 46
for K in (10, 30, 100, 300, 1000, 3000, 5000):
    rho = 0.5 + 1j * G[:K]
    w = weights(rho, NN.astype(float))
    err = np.abs(w - LAMV)
    res = err < HALF_LOG2
    Nmax = 1
    for n, r in zip(NN, res):
        if r: Nmax = int(n)
        else: break
    P(f"| {K} | {int(res.sum())} | {int(np.sum(res & isprime))} | {Nmax} | {err[NN <= 50].max():.4f} | {err.max():.4f} |")
P()
P("Ligne factuelle : ψ_K sans aucune correction au-delà des K premières hauteurs ; erreur = |w_K(n) − Λ(n)|.")
P()
# deuxième tableau : monde D(0.25, 101)
d = 0.25; r = 101; M = PR[r + 1]
mD = 0.5 * (G[101] + G[102])
Nlo = math.hypot(0.5 - d, mD); Nhi = math.hypot(0.5 + d, mD)
Alo = M ** (0.5 - d) / Nlo; Ahi = M ** (0.5 + d) / Nhi
rest = [x for i, x in enumerate(world_A()) if i not in (101, 102)]
rest_rho = np.array([complex(b, t) for b, t in rest])
lo = complex(0.5 - d, mD); hi = complex(0.5 + d, mD)
def wat(rho):
    return float(psi_rho(M + 0.5, rho) - psi_rho(M - 0.5, rho))
w_none = wat(rest_rho)
w_lo = wat(np.concatenate([rest_rho, [lo]]))
w_both = wat(np.concatenate([rest_rho, [lo, hi]]))
w_A = wat(np.array([complex(b, t) for b, t in world_A()]))
P(f"Monde D(0.25, 101) : membre bas de rang r = {r} (β = 0,25, T = {mD:.6f}), membre haut de rang {r+1} (β = 0,75) ; "
  f"M = p_{{r+1}} = p_{r+1} = {M}.")
P()
P("| grandeur | valeur |")
P("|---|---|")
P(f"| 2·A_bas(M) | {2*Alo:.9f} |")
P(f"| 2·A_haut(M) | {2*Ahi:.9f} |")
P(f"| rapport 2·A_haut/2·A_bas | {Ahi/Alo:.9f} |")
P(f"| M^{{2δ}} | {M**(2*d):.9f} |")
P(f"| M^{{2δ}}·‖ρ_bas‖/‖ρ_haut‖ (transport exact) | {M**(2*d)*Nlo/Nhi:.9f} |")
P(f"| Λ(M) = log M | {math.log(M):.9f} |")
P(f"| w(M), 5000 hauteurs, paire retirée (4998 membres) | {w_none:.9f} |")
P(f"| w(M), paire retirée + membre bas seul | {w_lo:.9f} |")
P(f"| w(M), paire retirée + les deux membres | {w_both:.9f} |")
P(f"| w(M), monde A (référence, 5000 zéros en ligne) | {w_A:.9f} |")
P()
P("Ligne factuelle : « paire retirée » = monde A privé des membres de rangs 101 et 102 ; w(M) = ψ(M+½) − ψ(M−½).")
P()

# ================================================================= PANNEAU 4
P("## Panneau 4 — Monde témoin et poids exact")
P()
XS = np.arange(2.5, 100.0, 1.0)
PRIMES100 = [p for p in PR if p <= 100]
assert len(PRIMES100) == 25
def w_shift(n, dd):
    """poids reconstruit en n : ψ_δ(n+½) − ψ_δ(n−½), canal du monde C(δ) comme e135 : ψ(shift=δ) + ψ(shift=−δ)."""
    f = lambda x: psi_zero_side(x, dd) + psi_zero_side(x, -dd)
    return f(n + 0.5) - f(n - 0.5)
P("Vérification du cas δ = 0 (fonction e135 : ψ_zero_side(x,0) + ψ_zero_side(x,−0) contre 2·ψ(x), x demi-entiers 2,5 … 99,5) : "
  f"erreur quadratique moyenne = {math.sqrt(np.mean([(psi_zero_side(x,0.0)+psi_zero_side(x,-0.0)-psi_true(x,0.0))**2 for x in XS])):.4f}.")
P()
P("| δ | erreur abs. moyenne de w(p) vs log p·(p^δ+p^{−δ}) | erreur abs. moyenne de w(p) vs log p | premiers p ≤ 100 avec \\|w(p) − log p\\| < ½·log 2 (sur 25) |")
P("|---|---|---|---|")
for dd in (0.0, 0.05, 0.25):
    ws = np.array([w_shift(p, dd) for p in PRIMES100])
    lp = np.array([math.log(p) for p in PRIMES100]); pa = np.array(PRIMES100, float)
    e1 = np.abs(ws - lp * (pa ** dd + pa ** (-dd)))
    e2 = np.abs(ws - lp)
    P(f"| {dd} | {e1.mean():.5f} | {e2.mean():.5f} | {int(np.sum(e2 < HALF_LOG2))} |")
P()
P("Ligne factuelle : w(p) = ψ_δ(p+½) − ψ_δ(p−½) avec 5000 hauteurs, p premier ≤ 100 ; pour δ = 0 le monde C(0) a deux membres confondus en 1/2 (poids 2Λ).")
P()

# ================================================================= VERDICT
P("## Lecture")
P()
P("1. **Événement complet** (panneau 1). Sur 4996 raccords, l'événement premier du premier partagé est légal "
  "dans toutes ses composantes : état, classes des deux écarts, transition, alternance du squelette. "
  "Ces composantes sont des fonctions du rang seul ; elles sont donc identiques dans les mondes A, C et D.")
P("2. **Charge de l'histoire** (panneau 2). L'identité du transport cumulé est vérifiée à 2e-13 près. "
  "Dans le monde en ligne, les 4998 pas valent exactement 1. Dans le monde D, un pas amplifie, un pas atténue, "
  "et le bilan est la charge de la fibre. Dans le monde C, la moitié des pas amplifie, l'autre atténue, "
  "et le bilan mesuré est négatif pour les trois δ ; rien ne l'annule.")
P("3. **Préfixes** (panneau 3). Un préfixe fini de hauteurs ne reconstruit pas un événement premier par membre : "
  "10 hauteurs résolvent 7 premiers ≤ 200, 100 hauteurs en résolvent 14, 1000 en résolvent 33, il en faut 3000 pour les 46. "
  "Au premier partagé M = 563 du monde D, ajouter le seul membre bas déplace le poids reconstruit de 0,003 "
  "et ajouter la paire de 0,084, pour une erreur de troncature de 0,158 : le préfixe fini ne voit pas le membre. "
  "Le rapport des amplitudes des deux incréments de préfixe en M est le transport du raccord.")
P("4. **Monde témoin** (panneau 4). Son canal reconstruit les poids log p·(p^δ + p^−δ) à 0,05–0,08 près ; "
  "aucun des 25 premiers ≤ 100 ne satisfait le critère de primalité reconstruit, y compris pour δ = 0 "
  "(monde ζ², zéros doublés en ligne). Le critère du poids exact écarte le monde témoin par le doublement du poids, "
  "pas par la position des zéros.")
P()
P("Aucune contradiction n'est dérivée. RH_FOUND=FALSE.")
P()

open(OUT, "w").write("\n".join(out) + "\n")
