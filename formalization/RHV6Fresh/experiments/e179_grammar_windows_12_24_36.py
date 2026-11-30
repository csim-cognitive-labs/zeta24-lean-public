"""E179 : chaîne grammaire -> sollicitations de fenêtre -> phases relatives -> interactions collectives, sur fenêtres de
12, 24, 36 événements FIXÉES avant mesure (directive complémentaire de l'auteur, 2026-10-06, point 7).
Support fixé = les 300 premiers nombres premiers (2..1987) ; fenêtres = blocs consécutifs d'événements premiers
[12k, 12k+12), [24k, 24k+24), [36k, 36k+36) à partir du rang 2 (p = 5, premiers > 3) ; aucune sélection rétrospective.
Pour chaque fenêtre : mot grammatical (classes 0/2/4 et états), magnitudes m_r = floor(g_r/6), transitions AA/BB/AB/BA,
sollicitation totale L = log(p_b/p_a) et par canal, phases relatives (T_1 - T_j) L, contributions de la fenêtre aux
interactions I_n (somme des points du support dans la fenêtre), énergie propre et gain par fenêtre, écarts de hauteur et
intervalles W_n = pi/T_n des 15 premiers membres, stabilité en augmentant la queue spectrale (K = 15, 100, 300, 5000).
Canal : brut (psi_0 milieu des sauts), contributions normalisées par sqrt(x) ; zéros publiés d'Odlyzko (beta = 1/2, m = 1)."""
import os, math, time
import numpy as np
t0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
T = np.array([float(l) for l in open(os.path.join(HERE, "data", "odlyzko_zeros1_first5000.txt")) if l.strip()])
LOG2PI = math.log(2 * math.pi)
out = []
def P(s=""): out.append(s)
def primes_upto(N):
    sv = np.ones(N + 1, dtype=bool); sv[:2] = False
    for i in range(2, int(N ** 0.5) + 1):
        if sv[i]: sv[i * i::i] = False
    return np.nonzero(sv)[0]
PR = primes_upto(2100)
LAM = np.zeros(2101)
for p in PR:
    v = p
    while v <= 2100: LAM[v] = math.log(p); v *= p
CUM = np.cumsum(LAM)
def raw_remainder(x): return (CUM[x] - LAM[x] / 2) - (x - LOG2PI - 0.5 * math.log(1 - x ** -2.0))
NSUP = 300
xs = PR[:NSUP].astype(float)
R = np.array([raw_remainder(int(x)) / math.sqrt(x) for x in xs])
def contribs(K):
    rho = 0.5 + 1j * T[:K]
    xr = np.exp(np.outer(rho, np.log(xs)))
    return -2 * (xr / rho[:, None]).real / np.sqrt(xs)[None, :]
# grammaire des événements r (p_r -> p_{r+1}), r = 0..NSUP-2
g = np.diff(PR[:NSUP]); L = np.log(PR[1:NSUP] / PR[:NSUP - 1])
cls = g % 6; mag = g // 6
state = np.where(PR[:NSUP] % 6 == 1, 'B', np.where(PR[:NSUP] % 6 == 5, 'A', '-'))
def trans(r):
    if cls[r] == 2: return 'AB'
    if cls[r] == 4: return 'BA'
    if cls[r] == 0: return state[r] + state[r]
    return '??'
P("E179 — fenêtres de 12, 24, 36 événements premiers, support fixé = 300 premiers, canal brut normalisé")
P(f"vérification grammaire : classes observées sur r >= 2 (p > 3) : {sorted(set(cls[2:].tolist()))} ; alternance des changements consécutifs violée : "
  f"{sum(1 for r in range(2, NSUP-2) if cls[r] != 0 and cls[r+1] != 0 and cls[r] == cls[r+1])} fois ; g = 6m + a vérifié : {bool(np.all(g == 6*mag + cls))}")
P()
Ks = [15, 100, 300, 5000]
C = {K: contribs(K) for K in Ks}
for W in (12, 24, 36):
    P(f"=== fenêtres de {W} événements (r = a .. a+{W}-1, a = 2 + {W}k), premiers > 3 ===")
    P(f"{'a':>3} {'p_a->p_b':>12} {'mot (classes)':>{W+2}} {'#0':>3} {'#2':>3} {'#4':>3} {'AA':>3} {'BB':>3} {'|AB-BA|':>7} {'sum m':>5} {'L=log(pb/pa)':>12} {'L0':>8} {'L2':>8} {'L4':>8} {'3W/pa':>8} {'L>=log(1+3W/pa)':>15}")
    a = 2; rows = []
    while a + W <= NSUP - 1:
        idx = range(a, a + W)
        word = ''.join(str(cls[r]) for r in idx)
        n0 = sum(1 for r in idx if cls[r] == 0); n2 = sum(1 for r in idx if cls[r] == 2); n4 = sum(1 for r in idx if cls[r] == 4)
        nAA = sum(1 for r in idx if trans(r) == 'AA'); nBB = sum(1 for r in idx if trans(r) == 'BB')
        Ltot = L[a:a+W].sum(); L0 = sum(L[r] for r in idx if cls[r] == 0); L2 = sum(L[r] for r in idx if cls[r] == 2); L4 = sum(L[r] for r in idx if cls[r] == 4)
        fl = math.log(1 + 3 * W / PR[a])
        rows.append((a, Ltot))
        if len(rows) <= 8 or a + 2*W > NSUP - 1:
            P(f"{a:>3} {str(PR[a])+'->'+str(PR[a+W]):>12} {word:>{W+2}} {n0:>3} {n2:>3} {n4:>3} {nAA:>3} {nBB:>3} {abs(n2-n4):>7} {mag[a:a+W].sum():>5} {Ltot:>12.5f} {L0:>8.5f} {L2:>8.5f} {L4:>8.5f} {fl:>8.5f} {str(Ltot >= fl - 1e-12):>15}")
        a += W
    P(f"... {len(rows)} fenêtres ; plancher log(1+3W/p_a) satisfait sur {sum(1 for a, Lt in rows if Lt >= math.log(1 + 3*W/PR[a]) - 1e-12)}/{len(rows)} ; |#AB-#BA| <= 1 sur toutes : "
      f"{all(abs(sum(1 for r in range(a, a+W) if cls[r]==2) - sum(1 for r in range(a, a+W) if cls[r]==4)) <= 1 for a, _ in rows)}")
    P()
    # phases relatives et contributions aux interactions, premières fenêtres, 15 membres
    P(f"-- phases relatives (T_1 - T_j) L et (T_1 + T_j) L sur la fenêtre, j = 2..6 ; contributions de la fenêtre à I_1 et à E_1 (points du support i = a+1 .. a+W, K = 300)")
    P(f"{'a':>3} {'L':>8} " + " ".join(f"{f'dphi(1,{j})':>10}" for j in range(2, 7)) + " " + " ".join(f"{f'sphi(1,{j})':>10}" for j in range(2, 4)) + f" {'E_1|win':>9} {'I_1|win':>9} {'D_1|win':>9}")
    C300 = C[300]; cum300 = np.cumsum(C300, axis=0)
    for a, Ltot in rows[:8]:
        pts = slice(a + 1, a + W + 1)   # abscisses p_{a+1} .. p_{a+W}
        r1 = (R - cum300[0])[pts]; c1 = C300[0][pts]
        E1w = (c1 ** 2).sum(); I1w = (r1 * c1).sum(); D1w = E1w + 2 * I1w
        P(f"{a:>3} {Ltot:>8.5f} " + " ".join(f"{(T[0]-T[j-1])*Ltot:>10.4f}" for j in range(2, 7)) + " " + " ".join(f"{(T[0]+T[j-1])*Ltot:>10.3f}" for j in range(2, 4)) + f" {E1w:>9.5f} {I1w:>9.5f} {D1w:>9.5f}")
    P()
    # stabilité par queue spectrale : I_n restreint à la fenêtre pour n=1..3, K croissant (I_n exact ne dépend pas de K ; la part <Q_{n,N},c_n> en dépend)
    P(f"-- stabilité en queue spectrale : <Q_(n,N), c_n>|fenêtre pour n = 1, 2, 3 et N = 15, 100, 300, 5000 (I_n|fenêtre exact en dernière colonne), 4 premières fenêtres")
    P(f"{'a':>3} {'n':>2} " + " ".join(f"{'N='+str(K):>10}" for K in Ks) + f" {'I_n|win':>10}")
    for a, _ in rows[:4]:
        pts = slice(a + 1, a + W + 1)
        for n in (1, 2, 3):
            vals = []
            for K in Ks:
                cum = np.cumsum(C[K], axis=0)
                Q = cum[K - 1] - cum[n - 1]
                vals.append((Q[pts] * C[K][n - 1][pts]).sum())
            In = ((R - np.cumsum(C[5000], axis=0)[n - 1])[pts] * C[5000][n - 1][pts]).sum()
            P(f"{a:>3} {n:>2} " + " ".join(f"{v:>10.5f}" for v in vals) + f" {In:>10.5f}")
    P()
P("=== 15 premiers membres : hauteur, écart de hauteur, intervalle W_n = pi/T_n, contraction W_(n+1)/W_n, amplitude ON A_n = 2/sqrt(1/4+T_n^2), E_n, I_n, D_n sur le support (K = 300)")
C300 = C[300]; cum = np.cumsum(C300, axis=0)
P(f"{'n':>3} {'T_n':>10} {'T_(n+1)-T_n':>12} {'W_n':>9} {'W_(n+1)/W_n':>11} {'A_n':>9} {'E_n':>9} {'I_n':>9} {'D_n':>9}")
for n in range(1, 16):
    k = n - 1
    rn = R - cum[k]
    P(f"{n:>3} {T[k]:>10.4f} {T[k+1]-T[k]:>12.4f} {math.pi/T[k]:>9.5f} {T[k]/T[k+1]:>11.5f} {2/math.sqrt(0.25+T[k]**2):>9.5f} {(C300[k]**2).sum():>9.5f} {(rn*C300[k]).sum():>9.5f} {(C300[k]**2).sum()+2*(rn*C300[k]).sum():>9.5f}")
P()
P("LIMITES : supports et fenêtres fixés avant calcul ; zéros publiés (ON, simples) comme membres canoniques ; queue au-delà du 5000e zéro")
P("absente ; les planchers de fenêtre et le verrou des canaux sont des faits compilés, le reste est observation ; aucune hauteur n'est")
P("contrainte par les premiers (identité d'Abel à hauteur constante compilée) ; rien ici n'est ajouté comme hypothèse.")
P(f"durée {time.time()-t0:.1f} s")
open(os.path.join(HERE, "e179_grammar_windows_12_24_36_output.md"), "w").write("```\n" + "\n".join(out) + "\n```\n")
print("\n".join(out))
