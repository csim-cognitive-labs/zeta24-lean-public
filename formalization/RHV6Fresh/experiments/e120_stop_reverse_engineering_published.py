#!/usr/bin/env python3
"""E120 — ingénierie inverse du STOP, 300 zéros sur la ligne uniquement (β=1/2).
Phase A (aveugle) : trajectoire T_z=(k,C_k,N_k,ΔN_k,P_k) depuis k=0, produite depuis (β,T) seul ; PR[j], pmin, rang, pivot masqués.
Phase B : règles candidates PRÉDÉCLARÉES sur la trajectoire cumulée (aucune n'utilise j).
Phase C : révélation du pivot ; puis relevé, à la cellule terminale, de toutes les quantités géométriques et de leurs rapports."""
import math,os,bisect,statistics as st
HERE=os.path.dirname(os.path.abspath(__file__))
pub=[float(l) for l in open(os.path.join(HERE,"data","odlyzko_zeros1_first300.txt")) if l.strip()]
def sieve(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PRIMES=sieve(400000)
piF=lambda x: bisect.bisect_right(PRIMES,x)
def trajectory(beta,T,kmax):                      # PHASE A : (β,T) seul
    phi=math.atan(T/beta); out=[]; prev=None
    for k in range(kmax+1):
        C=math.exp((phi+k*math.pi)/T); N=piF(C)
        out.append(dict(k=k,C=C,N=N,dN=0 if prev is None else N-prev,P=PRIMES[N-1] if N else None)); prev=N
    return phi,out
theta=lambda T: T/2*math.log(T/(2*math.pi))-T/2-math.pi/8+1/(48*T)
# PHASE B : règles sur la trajectoire cumulée (T,φ,k,logC,N_k,D_k) — sans rang, sans premier cible
def first(tr,pred):
    r=[x['k'] for x in tr if pred(x)]; return r[0] if r else None
RULES={
 "R1 N_{k+1} > N_lisse(T)  [N_lisse=θ/π+1]":        lambda tr,T,phi,x: tr[x['k']+1]['N']>theta(T)/math.pi+1,
 "R2 N_{k+1} > N_lisse(T)+1":                        lambda tr,T,phi,x: tr[x['k']+1]['N']>theta(T)/math.pi+2,
 "R3 D_k/k >= 1/2 (premiers franchis par demi-tour)": lambda tr,T,phi,x: x['k']>0 and (x['N']-tr[0]['N'])/x['k']>=0.5,
 "R4 N_k >= T/π·(1/2)·log C_k (loi de Rayon-Rotation)":lambda tr,T,phi,x: x['N']>=T/math.pi*0.5*math.log(x['C']),
 "R5 N_k·log C_k >= C_k (Chebyshev, cellule saturée)": lambda tr,T,phi,x: x['N']*math.log(x['C'])>=x['C'],
}
data=[]
for j,T in enumerate(pub,1):
    phi,tr=trajectory(.5,T,int(T*math.log(T*T)/math.pi)+200) if False else (None,None)
    # borne de parcours : au-delà du plus grand pivot possible (sans le connaître) : log C <= log(T^2)  ⇒ k <= (T·2logT)/π
    phi,tr=trajectory(.5,T,int(2*T*math.log(T)/math.pi)+5)
    ks={n:first(tr,lambda x,f=f: x['k']+1<len(tr) and f(tr,T,phi,x)) for n,f in RULES.items()}
    data.append((j,T,phi,tr,ks))
# PHASE C : révélation
print("PHASE C — k_candidate == k_pivot (pivot historique révélé maintenant)")
piv=lambda j,T,phi: math.ceil((T*math.log(PRIMES[j])-phi)/math.pi)-1
for n in RULES:
    print(f"  {n}: {sum(1 for j,T,phi,tr,ks in data if ks[n]==piv(j,T,phi))}/300")
# Ingénierie inverse : relevé à la cellule terminale
rows=[]
for j,T,phi,tr,ks in data:
    k=piv(j,T,phi); a,b=tr[k],tr[k+1]; Ns=theta(T)/math.pi+1
    rows.append(dict(j=j,T=T,k=k,C0=tr[0]['C'],Cm=a['C'],Cp=b['C'],Nm=a['N'],Np=b['N'],dN=b['N']-a['N'],P=b['P'],pmin=PRIMES[j],
        S=j-Ns, prim_cross_per_halfturn=(b['N']-tr[0]['N'])/max(k,1)))
f=lambda name,vals: print(f"  {name}: min {min(vals):.4g}  médiane {st.median(vals):.4g}  max {max(vals):.4g}")
print("INGÉNIERIE INVERSE — cellule terminale (300 zéros)")
f("ΔN dans la cellule terminale", [r['dN'] for r in rows])
print("  N_{k+1}-j (avance du comptage premiers sur le rang) :",{d:sum(1 for r in rows if r['Np']-r['j']==d) for d in sorted({r['Np']-r['j'] for r in rows})})
print("  N_k -j  (comptage sous C⁻ moins rang)               :",{d:sum(1 for r in rows if r['Nm']-r['j']==d) for d in sorted({r['Nm']-r['j'] for r in rows})})
print("  pmin == P_{k+1} (dernier premier franchi à C⁺) :",sum(1 for r in rows if r['pmin']==r['P']),"/300 ; pmin dans ]C⁻,C⁺] :",sum(1 for r in rows if r['Cm']<r['pmin']<=r['Cp']),"/300")
f("log C⁺ / log(T·log²T/2π)", [math.log(r['Cp'])/math.log(r['T']*math.log(r['T'])**2/(2*math.pi)) for r in rows])
f("k·π/(T log C⁻) (=1-φ/(T logC))", [r['k']*math.pi/(r['T']*math.log(r['Cm'])) for r in rows])
f("(N_k-N_0)/k premiers par demi-tour au stop", [r['prim_cross_per_halfturn'] for r in rows])
f("S(T)=j-N_lisse", [r['S'] for r in rows])
ok=[r for r in rows if r['dN']==1]; 
print("  cellule terminale à ΔN=1 :",len(ok),"/300 ; ΔN>=2 :",300-len(ok))
# la règle « N franchit le rang » est-elle expliquée par S(T) ? j - (N_lisse) vs décalage de R2
mis=[(r['S'],ks['R2 N_{k+1} > N_lisse(T)+1']-r['k']) for r,(j,T,phi,tr,ks) in zip(rows,data) if ks['R2 N_{k+1} > N_lisse(T)+1']!=r['k']]
print("  R2 : erreurs",len(mis),"; S(T) des erreurs :",[round(s,2) for s,_ in mis])
print("  R2 : S(T) des succès : min %.2f max %.2f"%(min(r['S'] for r,(j,T,phi,tr,ks) in zip(rows,data) if ks['R2 N_{k+1} > N_lisse(T)+1']==r['k']),max(r['S'] for r,(j,T,phi,tr,ks) in zip(rows,data) if ks['R2 N_{k+1} > N_lisse(T)+1']==r['k'])))
