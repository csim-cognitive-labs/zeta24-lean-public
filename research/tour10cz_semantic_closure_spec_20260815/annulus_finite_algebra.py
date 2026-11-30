"""Tour 10CZ — recherche de la SOURCE de la couronne.

Question finale (formulation utilisateur) :

    rho vrai zero  =>  exists C_rho > 0, forall N >= M :
        C^-1 <= || Q_N(rho) / Q_M(rho) || <= C

avec la couronne obtenue d'une loi PREMIERE/Chebyshev deja independante
de la position horizontale de rho.

Candidat designe par le document maitre : RIG-125 / RIG-126 / RIG-127,
les QUATRE MATRICES DE TRANSITION dans la base de Hadamard (commun, differentiel).

On teste :
  E1  les quatre matrices ont bien commun->commun = 1/2            (RIG-126)
  E2  leur norme d'operateur                                       (bornitude ?)
  E3  les produits COMPOSABLES telescopent-ils en une seule matrice ?
  E4  sur la vraie suite des premiers, la norme du produit de bloc
      est-elle constante en N  =>  COURONNE COTE PREMIER, sans rho
  E5  ecart exact avec || Q_N/Q_M || = (p_N/p_M)^(-d)
"""

import numpy as np
from sympy import prime

np.set_printoptions(precision=6, suppress=True)

# ---------------------------------------------------------------- base
# Espace d'etat : coordonnees (e_1, e_5) pour les etats 1 et 5 mod 6.
# Transition s->t = matrice elementaire E[t,s] (colonne = source).
def elem(s, t):
    """Transition de l'etat s vers l'etat t, en base d'etat."""
    idx = {1: 0, 5: 1}
    M = np.zeros((2, 2))
    M[idx[t], idx[s]] = 1.0
    return M

# Changement de base exact de Hadamard : commun / differentiel (RIG-124).
H = np.array([[1.0, 1.0], [1.0, -1.0]]) / np.sqrt(2.0)
Hinv = H  # Hadamard normalisee est involutive

LABELS = [(1, 1), (1, 5), (5, 1), (5, 5)]
TAU = {(s, t): H @ elem(s, t) @ Hinv for (s, t) in LABELS}

print("=" * 70)
print("E1 — composante commun->commun des quatre transitions   (RIG-126)")
print("=" * 70)
for (s, t) in LABELS:
    M = TAU[(s, t)]
    print(f"tau{s}{t}  commun->commun = {M[0, 0]:+.6f}   matrice =\n{M}\n")

cc = [TAU[k][0, 0] for k in LABELS]
print(f"toutes egales a 1/2 ? {all(abs(c - 0.5) < 1e-12 for c in cc)}")

print()
print("=" * 70)
print("E2 — norme d'operateur de chaque transition")
print("=" * 70)
for k in LABELS:
    print(f"tau{k[0]}{k[1]}   ||.||_2 = {np.linalg.norm(TAU[k], 2):.12f}")

print()
print("=" * 70)
print("E3 — les produits COMPOSABLES telescopent-ils ?")
print("=" * 70)
ok = True
for (s, t) in LABELS:
    for (t2, u) in LABELS:
        if t2 != t:
            continue  # non composable : la cible doit etre la source suivante
        prod = TAU[(t, u)] @ TAU[(s, t)]
        target = TAU[(s, u)]
        same = np.allclose(prod, target, atol=1e-12)
        ok &= same
        print(f"tau{t}{u} . tau{s}{t}  ==  tau{s}{u} ?  {same}")
print(f"\nTELESCOPAGE EXACT SUR TOUS LES CHEMINS COMPOSABLES : {ok}")

print()
print("=" * 70)
print("E4 — sur la VRAIE suite des premiers : norme du produit de bloc")
print("=" * 70)

NP = 400
primes = [int(prime(i)) for i in range(3, NP + 3)]      # on demarre apres 2 et 3
states = [p % 6 for p in primes]
print(f"premiers utilises : {primes[0]} .. {primes[-1]}  ({len(primes)})")
print(f"etats distincts   : {sorted(set(states))}")

def block_product(M, N):
    """Produit des transitions sur [M, N), en base commun/differentiel."""
    P = np.eye(2)
    for n in range(M, N):
        P = TAU[(states[n], states[n + 1])] @ P
    return P

print()
print(f"{'M':>4} {'N':>5} {'||prod||_2':>14} {'sigma_M sigma_N':>17} {'egal a tau(sM->sN) ?':>22}")
norms = []
for M in (0, 1, 7, 40):
    for N in (M + 1, M + 5, M + 50, M + 200, M + 380):
        if N >= len(states):
            continue
        P = block_product(M, N)
        nrm = np.linalg.norm(P, 2)
        norms.append(nrm)
        sM = 1 if states[M] == 1 else -1
        sN = 1 if states[N] == 1 else -1
        same = np.allclose(P, TAU[(states[M], states[N])], atol=1e-10)
        print(f"{M:>4} {N:>5} {nrm:>14.12f} {sM * sN:>17} {str(same):>22}")

print()
print(f"norme CONSTANTE sur tous les blocs ? {max(norms) - min(norms) < 1e-10}")
print(f"valeur commune = {norms[0]:.12f}")

print()
print("=" * 70)
print("E5 — ecart exact avec le transport de tour  ||Q_N/Q_M|| = (p_N/p_M)^(-d)")
print("=" * 70)
M0 = 0
print(f"{'d':>8} " + " ".join(f"{'N=' + str(N):>14}" for N in (10, 50, 100, 200, 380)))
for d in (0.0, 0.01, 0.05, 0.2, -0.05, -0.2):
    row = []
    for N in (10, 50, 100, 200, 380):
        ratio = (primes[N] / primes[M0]) ** (-d)
        row.append(f"{ratio:>14.6f}")
    print(f"{d:>8.2f} " + " ".join(row))

print()
print("cote premier   : norme de bloc CONSTANTE  = 1, pour tout N, sans mention de rho")
print("cote tour      : (p_N/p_M)^(-d), bornee ssi d = 0")
print("l'ecart est EXACTEMENT le facteur radial ; la phase et le signe sont deja")
print("dans l'algebre finie.")

print()
print("=" * 70)
print("E6 — le transport de tour FACTORISE-t-il par l'algebre finie ?")
print("=" * 70)
print("Deux blocs de MEME classe d'holonomie grammaticale (memes etats aux bouts)")
print("doivent recevoir la MEME valeur si le transport factorise par l'algebre.")
print()

from collections import defaultdict
classes = defaultdict(list)
for M in range(0, 120):
    for N in range(M + 1, min(M + 120, len(states))):
        classes[(states[M], states[N])].append((M, N))

for d in (0.0, 0.01, 0.05, 0.2):
    print(f"d = {d:+.2f}")
    for cls, blocks in sorted(classes.items()):
        vals = [(primes[N] / primes[M]) ** (-d) for (M, N) in blocks]
        spread = max(vals) - min(vals)
        print(f"   classe tau{cls[0]}{cls[1]}  ({len(blocks):>5} blocs)"
              f"   min={min(vals):.6f}  max={max(vals):.6f}  ETALEMENT={spread:.6f}")
    print()

print("LECTURE : etalement = 0 pour tout d <=> le transport factorise par l'algebre finie.")
print("L'etalement est donc une mesure EXACTE du defaut de factorisation, et il vaut 0")
print("exactement quand d = 0.")

print()
print("=" * 70)
print("E7 — les quatre matrices sont-elles des ISOMETRIES PARTIELLES ?")
print("=" * 70)
v = np.array([1.0, 1.0]) / np.sqrt(2.0)   # commun
w = np.array([1.0, -1.0]) / np.sqrt(2.0)  # differentiel
named = {(1, 1): ("v v^T", np.outer(v, v)), (1, 5): ("w v^T", np.outer(w, v)),
         (5, 1): ("v w^T", np.outer(v, w)), (5, 5): ("w w^T", np.outer(w, w))}
for k in LABELS:
    name, Mx = named[k]
    match = np.allclose(TAU[k], Mx, atol=1e-12) or np.allclose(TAU[k], -Mx, atol=1e-12)
    T = TAU[k]
    idem = np.allclose(T @ T, T, atol=1e-12)
    print(f"tau{k[0]}{k[1]} = +/- {name} ? {match}    idempotente ? {idem}"
          f"    rang = {np.linalg.matrix_rank(T)}")
print()
print("=> l'algebre finie est celle des UNITES MATRICIELLES de rang 1 dans la base")
print("   orthonormee (commun, differentiel). Toutes de norme 1 : c'est la RAISON")
print("   structurelle de la couronne C = 1, et elle ne mentionne jamais rho.")
