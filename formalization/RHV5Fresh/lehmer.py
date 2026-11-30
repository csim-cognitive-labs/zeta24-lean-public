import mpmath as mp
from sympy import prime
mp.mp.dps=20; beta=mp.mpf(1)/2
def phi(T): return mp.atan(T/beta)
def k(T,p): return int(mp.floor((T*mp.log(p)-phi(T))/mp.pi))
# locate the Lehmer pair near 7005.06 / 7005.10
n=6700
while True:
    g=mp.im(mp.zetazero(n))
    if g>7004: break
    n+=1
cands=[]
for m in range(n, n+8):
    cands.append((m, mp.im(mp.zetazero(m))))
for (m,g) in cands: print(m, float(g))
# find the consecutive pair with smallest gap
best=min(range(len(cands)-1), key=lambda i: cands[i+1][1]-cands[i][1])
(m,Ta),(m2,Tb)=cands[best],cands[best+1]
p,q=prime(m),prime(m2)
print(f"\nLehmer pair: n={m} T_a={float(Ta):.4f}  n+1={m2} T_b={float(Tb):.4f}  gap={float(Tb-Ta):.4f}")
print(f"anchors p_n={p} p_n+1={q}; height term (Tb-Ta)*log(q)/pi = {float((Tb-Ta)*mp.log(q)/mp.pi):.4f}")
print(f"on-line progression k_b-k_a = {k(Tb,q)-k(Ta,p)};  same-height progression (T_b:=T_a) = {k(Ta,q)-k(Ta,p)}")
Cp=mp.exp((phi(Ta)+(k(Ta,p)+1)*mp.pi)/Ta)
print(f"C+(a)={float(Cp):.3f}  p_n+1={q}  exit(p_n+1 > C+): {q>Cp}")
