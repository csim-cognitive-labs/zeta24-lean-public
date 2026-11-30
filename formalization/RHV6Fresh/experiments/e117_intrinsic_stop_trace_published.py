#!/usr/bin/env python3
"""E117 — STOP intrinsèque : phase A (trace aveugle depuis (β,T)), phase B (critères sans cible),
phase C (révélation). 300 zéros Odlyzko publiés, β=1/2 (seule vérité ON ; aucun zéro OFF réel)."""
import math, os, bisect
import numpy as np
HERE=os.path.dirname(os.path.abspath(__file__))
pub=[float(l) for l in open(os.path.join(HERE,"data","odlyzko_zeros1_first300.txt")) if l.strip()]
def sieve(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PR=sieve(400000)
def pi(x): return bisect.bisect_right(PR,x)
def trace(beta,T,kmax):
    phi=math.atan(T/beta); rows=[]
    C=lambda k: math.exp((phi+k*math.pi)/T)
    for k in range(0,kmax):
        a,b=C(k),C(k+1); rows.append((k,a,b,pi(a),pi(b)))
    return phi,rows
# critères sans cible, exprimés sur la trace seule (k,C_k,C_{k+1},π(C_k),π(C_{k+1}),T)
crit={
 "K1 première cellule contenant un premier (ΔN>=1)":      lambda r,T:[x[0] for x in r if x[4]-x[3]>=1][:1],
 "K2 première cellule avec ΔN>=2":                        lambda r,T:[x[0] for x in r if x[4]-x[3]>=2][:1],
 "K3 largeur arithmétique C_{k+1}-C_k >= 1":              lambda r,T:[x[0] for x in r if x[2]-x[1]>=1][:1],
 "K4 largeur arithmétique >= log C (cellule >= écart moyen)":lambda r,T:[x[0] for x in r if x[2]-x[1]>=math.log(x[2])][:1],
 "K5 π(C_{k+1}) >= T/(2π)·log(T/2π e) [comptage lisse, sans rang]":
      lambda r,T:[x[0] for x in r if x[4]>=T/(2*math.pi)*math.log(T/(2*math.pi*math.e))+7/8][:1],
}
tot={k:0 for k in crit}; uniq={k:0 for k in crit}
rows_out=[]
for j,T in enumerate(pub,1):
    pmin=PR[j]; phi=math.atan(T/.5)
    kp=math.ceil((T*math.log(pmin)-phi)/math.pi)-1          # révélation seulement (phase C)
    kmax=kp+40
    _,r=trace(.5,T,kmax)
    for name,f in crit.items():
        ks=f(r,T)
        if ks and ks[0]==kp: tot[name]+=1
print("Phase C — 300 zéros, k_stop == k_pivot :")
for n,v in tot.items(): print(f"  {n}: {v}/300")
# écart du meilleur critère lisse
import statistics
d=[]
for j,T in enumerate(pub,1):
    ph=math.atan(T/.5); kp=math.ceil((T*math.log(PR[j])-ph)/math.pi)-1
    _,r=trace(.5,T,kp+40)
    ks=crit["K5 π(C_{k+1}) >= T/(2π)·log(T/2π e) [comptage lisse, sans rang]"](r,T)
    d.append(ks[0]-kp if ks else None)
print("K5 : k_stop-k_pivot, histogramme", {x:d.count(x) for x in sorted(set(d),key=lambda v:(v is None,v))})

# K6 : comptage lisse exact N_lisse(T)=θ(T)/π+1 (Riemann–Siegel θ), stop = première k avec π(C_{k+1}) > N_lisse
def theta(T): return T/2*math.log(T/(2*math.pi))-T/2-math.pi/8+1/(48*T)
res={}
for j,T in enumerate(pub,1):
    ph=math.atan(T/.5); kp=math.ceil((T*math.log(PR[j])-ph)/math.pi)-1
    _,r=trace(.5,T,kp+40); Ns=theta(T)/math.pi+1
    ks=[x[0] for x in r if x[4]>Ns][:1]
    res[j]=(ks[0]-kp if ks else None, j-Ns)
print("K6 lisse θ/π+1 : histogramme k_stop-k_pivot", {x:sum(1 for v in res.values() if v[0]==x) for x in sorted({v[0] for v in res.values()})})
print("K6 : N(T)-N_lisse = S(T) : min %.3f max %.3f ; k_stop==k_pivot ssi floor(N_lisse)==N(T)-? "%(min(v[1] for v in res.values()),max(v[1] for v in res.values())))

# K7 : décalage d'un cran (π(C_{k+1}) > N_lisse+1) — isole le résidu S(T)
h={}
for j,T in enumerate(pub,1):
    ph=math.atan(T/.5); kp=math.ceil((T*math.log(PR[j])-ph)/math.pi)-1
    _,r=trace(.5,T,kp+40); Ns=theta(T)/math.pi+1
    ks=[x[0] for x in r if x[4]>Ns+1][:1]; h[j]=ks[0]-kp
print("K7 lisse+1 : histogramme k_stop-k_pivot", {x:list(h.values()).count(x) for x in sorted(set(h.values()))})
