#!/usr/bin/env python3
"""Fenêtre de visibilité d'un zéro OFF synthétique dans le reste lissé des premiers.
R(x) = Σ_{n<x} Λ(n)(1−n/x) − x/2 − log(2π)·(−1)... (fond) ; formule explicite lissée :
R(x) = −Σ_ρ x^ρ/(ρ(ρ+1)) (zéros non triviaux, paires conjuguées) + termes triviaux O(1/x²).
Contrôle : R_arith(x) (premiers) vs R_spec(x) (5000 zéros ON d'Odlyzko).
Puis, pour un quartet OFF synthétique {β±iT, 1−β±iT} (contrefactuel, non certifié) remplaçant
un zéro authentique de hauteur T : terme Q(x) et seuil x₀ où |Q| dépasse |R_arith| durablement.
"""
import numpy as np, sys, math, time
t0=time.time()
XMAX=int(float(sys.argv[1])) if len(sys.argv)>1 else 10**7
zeros=np.loadtxt('experiments/data/odlyzko_zeros1_first5000.txt')
# sieve Λ
N=XMAX+1
lam=np.zeros(N)
isp=np.ones(N,dtype=bool); isp[:2]=False
for i in range(2,int(N**0.5)+1):
    if isp[i]: isp[i*i::i]=False
primes=np.nonzero(isp)[0]
for p in primes:
    lp=math.log(p); q=p
    while q<N:
        lam[q]=lp; q*=p
cumL=np.cumsum(lam)            # Σ_{n≤x} Λ(n)
cumnL=np.cumsum(lam*np.arange(N))  # Σ_{n≤x} nΛ(n)
log2pi=math.log(2*math.pi)
# ζ'/ζ(0)=log 2π ; ζ'/ζ(−1) = ζ'(−1)/ζ(−1), ζ(−1)=−1/12, ζ'(−1)=1/12−log A, log A=0.2487544770
zpz_m1=(1/12-0.2487544770)/(-1/12)
def R_arith(x):
    m=int(math.ceil(x))-1  # n<x  <=> n ≤ ceil(x)-1
    A=cumL[m]-cumnL[m]/x
    triv=sum(-(x**(-2*k))/((2*k)*(2*k-1)) for k in range(1,6))  # −Σ x^{−2k}/((2k)(2k−1)) (zéros triviaux)
    return A-(x/2-log2pi+zpz_m1/x+triv)
rho=0.5+1j*zeros
coef=1/(rho*(rho+1))
def R_spec(x):
    return -2*np.real(np.sum(coef*np.exp(rho*math.log(x))))
us=np.linspace(math.log(10),math.log(XMAX),400)
xs=np.exp(us)
ra=np.array([R_arith(x) for x in xs]); rs=np.array([R_spec(x) for x in xs])
print(f"XMAX={XMAX} primes={len(primes)} zeros={len(zeros)} t={time.time()-t0:.1f}s")
print("contrôle formule explicite lissée : max|R_arith−R_spec|/sqrt(x) sur la grille =",
      f"{np.max(np.abs(ra-rs)/np.sqrt(xs)):.4f}", " ; max|R_arith|/sqrt(x) =", f"{np.max(np.abs(ra)/np.sqrt(xs)):.4f}")
for k in (0,10,100,399):
    print(f"  x={xs[k]:.3e}  R_arith={ra[k]:.4f}  R_spec(5000 zéros)={rs[k]:.4f}")
# quartet OFF synthétique à la hauteur du zéro de rang n0 : remplace ρ_n0 par β+iT et ajoute le miroir
print("\nQuartet OFF synthétique (contrefactuel) : terme Q(x) = −2Re[x^ρ/(ρ(ρ+1)) + x^ρ*/(ρ*(ρ*+1))] − (terme ON retiré)")
print("Enveloppe miroir  x^(1−β)/|ρ*(ρ*+1)|  et seuil x0 = (ratio)·… où enveloppe ≥ 3·max|R_arith| local")
for n0 in (10,100,1000):
    T=zeros[n0-1]
    for beta in (0.45,0.40,0.30,0.10):
        r1=beta+1j*T; r2=1-beta+1j*T
        env=xs**(1-beta)/abs(r2*(r2+1))
        on=xs**0.5/abs(r1*(r1+1))*0+ xs**0.5/abs((0.5+1j*T)*(1.5+1j*T))
        # seuil : premier x de la grille où env ≥ 3·|R_arith| et reste vrai ensuite sur la grille
        ok=env>=3*np.abs(ra)
        idx=None
        for i in range(len(xs)):
            if ok[i:].all(): idx=i; break
        # extrapolation analytique : |R| ~ c·sqrt(x) avec c=max|R_arith|/sqrt(x) → x0 = (3c|ρ*(ρ*+1)|)^(1/(1/2−β))
        c=np.max(np.abs(ra)/np.sqrt(xs))
        x0=(3*c*abs(r2*(r2+1)))**(1/(0.5-beta))
        print(f"  n0={n0:4d} T={T:9.3f} β={beta:.2f} : |Q_miroir|/|terme ON retiré| à x=1e7 = {env[-1]/on[-1]:.3g} ; "
              f"seuil sur grille x≤{XMAX:.0e} : {('x≥%.3e'%xs[idx]) if idx is not None else 'jamais'} ; "
              f"seuil extrapolé x0≈10^{math.log10(x0):.1f}")
print(f"t={time.time()-t0:.1f}s")
