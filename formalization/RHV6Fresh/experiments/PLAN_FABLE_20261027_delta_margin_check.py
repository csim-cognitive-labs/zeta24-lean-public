# Contrôle exploratoire : marge Δ(z_n) = log(p_{n+1}/p_n) − π/T_n et lecture du pivot, sur les zéros d'Odlyzko.
# Définitions Lean (vérifiées) : nZeroSourceIndex(z_n) = n−1 ; Occ(z_n) = Nat.nth Prime (n−1) = p_n ;
# expectedMinimumPrime(z_n) = p_{n+1} ; φ = arctan(T/β) ; C_k = exp((φ + kπ)/T) ; pivotCoordinate = ⌈(T log q − φ)/π⌉ − 1 ;
# C⁺ = C_{k+1} ; lecture P ≤ C⁺ ⟺ log(P/S) ≤ d, d = (⌈x⌉ − x)π/T.
import math, sys
from sympy import primerange
PR=list(primerange(2,70000))
prime=lambda k: PR[k-1]
zeros=[float(l.split()[0]) for l in open(sys.argv[1]) if l.strip()]
N=len(zeros)
def stats(beta):
    cnt_margin=0; cnt_read=0; rows=[]
    for n,T in enumerate(zeros, start=1):
        S=prime(n); P=prime(n+1)
        lr=math.log(P/S); w=math.pi/T
        delta=lr-w
        phi=math.atan(T/beta)
        x=(T*math.log(S)-phi)/math.pi
        d=(math.ceil(x)-x)*w
        read = lr <= d           # P lu dans la cellule du pivot de S
        cnt_margin += (delta>=0); cnt_read += read
        rows.append((n,T,S,P,delta,d,read))
    return cnt_margin,cnt_read,rows
for beta in (0.5,0.4,0.1):
    cm,cr,rows=stats(beta)
    print(f"beta={beta}: Δ≥0 : {cm}/{N} ; lecture P≤C⁺ : {cr}/{N}")
cm,cr,rows=stats(0.5)
print("derniers n avec Δ≥0 :", [r[0] for r in rows if r[4]>=0][-10:])
for n in (1,2,3,10,100,1000,5000):
    r=rows[n-1]; print(f"n={n} T={r[1]:.3f} p_n={r[2]} p_n+1={r[3]} Δ={r[4]:+.5f} π/T={math.pi/r[1]:.5f} log(P/S)={math.log(r[3]/r[2]):.5f} d={r[5]:.5f} lu={r[6]}")
# dépendance en β de la lecture : combien de n changent de verdict entre β=0.5 et β=0.1
_,_,r1=stats(0.5); _,_,r2=stats(0.1)
print("verdicts de lecture différents entre β=0.5 et β=0.1 :", sum(a[6]!=b[6] for a,b in zip(r1,r2)), "/", N)
# tranche par blocs
for lo,hi in ((1,100),(101,1000),(1001,5000)):
    sub=[r for r in r1 if lo<=r[0]<=hi]; print(f"n∈[{lo},{hi}] : Δ≥0 {sum(r[4]>=0 for r in sub)}/{len(sub)} ; lu {sum(r[6] for r in sub)}/{len(sub)}")
