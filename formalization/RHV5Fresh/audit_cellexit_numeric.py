# Test numérique de PCellExitLaw sous la sélection canonique k*(z) = cellule de la Tour de z contenant p_n.
# Convention: le n-ième zéro (n>=1) reçoit l'ancre p_n (rang 1-based) ; on teste aussi 0-based.
import mpmath as mp
from sympy import prime
mp.mp.dps = 30
beta = mp.mpf(1)/2
N = 120
gam = [mp.im(mp.zetazero(n)) for n in range(1, N+2)]
def phase(T): return mp.atan(T/beta)
def kstar(T, p):  # cellule contenant p : floor((T log p - phi)/pi)
    return int(mp.floor((T*mp.log(p) - phase(T))/mp.pi))
def logC(T, k): return (phase(T) + k*mp.pi)/T
for offset,label in ((0,"1-based (p_n)"),(-1,"0-based (p_{n} = prime(n))")):
    fails=[]; 
    for n in range(1, N+1):
        Ta, Tb = gam[n-1], gam[n]
        pa, pb = prime(n+offset+1), prime(n+offset+2)
        ka, kb = kstar(Ta,pa), kstar(Tb,pb)
        exit_ok = logC(Ta, ka+1) < logC(Tb, kb)      # PCellExit: C+_a < C-_b
        if not exit_ok: fails.append((n, pa, pb, float(Ta), float(mp.log(pb/pa)), float(mp.pi/Ta)))
    print(f"== convention {label}: PCellExit échoue pour {len(fails)}/{N} passages consécutifs")
    for f in fails[:8]: print("   n=%d p_n=%d p_{n+1}=%d T=%.2f log(p'/p)=%.4f pi/T=%.4f" % f)
