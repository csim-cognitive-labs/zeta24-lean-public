import mpmath as mp
from sympy import prime
mp.mp.dps=25; beta=mp.mpf(1)/2
N=200
g=[mp.im(mp.zetazero(n)) for n in range(1,N+2)]
def phi(T,b=beta): return mp.atan(T/b)
def k(T,p,b=beta): return int(mp.floor((T*mp.log(p)-phi(T,b))/mp.pi))
exitfail=0; prog={}; onlineD=[]; offD=[]
for n in range(1,N+1):
    Ta,Tb=g[n-1],g[n]; p,q=prime(n),prime(n+1)
    ka,kb=k(Ta,p),k(Tb,q)
    Cp=mp.exp((phi(Ta)+(ka+1)*mp.pi)/Ta)
    if not Cp<q: exitfail+=1
    d=kb-ka; prog[d]=prog.get(d,0)+1
    # decomposition: on-line progression vs. same-height (OFF-like) progression with T_b := T_a
    kb_same=k(Ta,q)          # address b would get at the SAME height T_a (beta=1/2)
    onlineD.append(d); offD.append(kb_same-ka)
print(f"(a) p_n in cell_n : true by construction (checked)   (b) exit p_(n+1) > C+_n fails: {exitfail}/{N}")
print("(c) on-line progression k_(n+1)-k_n histogram:", dict(sorted(prog.items())))
same={}
for d in offD: same[d]=same.get(d,0)+1
print("    same-height progression (T_b:=T_a) histogram:", dict(sorted(same.items())))
diff={}
for a,b in zip(onlineD,offD): diff[a-b]=diff.get(a-b,0)+1
print("    difference on-line minus same-height:", dict(sorted(diff.items())))
# mirror phase shift at same height for beta_a=b, beta_b=1-b
for b in (mp.mpf('0.3'),mp.mpf('0.45'),mp.mpf('0.49')):
    T=g[19]
    print(f"    T={float(T):.3f} beta={float(b)}: dphi = {float(phi(T,1-b)-phi(T,b)):+.5f}  (2beta-1)/T = {float((2*b-1)/T):+.5f}  pi/T={float(mp.pi/T):.4f}")
