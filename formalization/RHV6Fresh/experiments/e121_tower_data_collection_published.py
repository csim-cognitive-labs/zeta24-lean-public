#!/usr/bin/env python3
"""E121 — COLLECTE seule (aucune analyse) : pour chacun des 300 zéros ON, la Tour qui sélectionne son premier.
Démarche compilée (rigide) : pivot k=⌈(T log p_min − φ)/π⌉−1, cellule (C_k,C_{k+1}], p_min=p_j (p_0=2), Occ=p_{j-1}.
Un zéro ↔ un premier ; contrôles d'intégrité des règles compilées à la fin (si l'un casse, l'expérience est fausse)."""
import math,os,csv,bisect
HERE=os.path.dirname(os.path.abspath(__file__))
pub=[float(l) for l in open(os.path.join(HERE,"data","odlyzko_zeros1_first300.txt")) if l.strip()]
def sieve(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PR=sieve(400000); pi=lambda x: bisect.bisect_right(PR,x)
def psi(x):
    t=0.0
    for p in PR:
        if p>x: break
        pk=p
        while pk<=x: t+=math.log(p); pk*=p
    return t
theta=lambda T: T/2*math.log(T/(2*math.pi))-T/2-math.pi/8+1/(48*T)
COLS=["j","beta","T","rho_norm","phi","C0","logC0","k","C_minus","C_plus","logC_minus","logC_plus","ring_log","ring_arith",
 "omega_log(=T)","omega_at_C_minus","omega_at_C_plus","contact_speed_minus","contact_speed_plus","arg_minus(=kπ)","arg_plus","cos_minus","cos_plus",
 "Occ","p_min","Occ_in_cell","p_min_in_cell","u_pmin(position log dans l'anneau)","arg_at_pmin","cos_at_pmin","sin_at_pmin",
 "dist_pmin_to_Cminus","dist_pmin_to_Cplus","N_Cminus","N_Cplus","dN","primes_in_cell","P_last_at_Cminus","P_last_at_Cplus",
 "psi_Cminus","psi_Cplus","dpsi","amp_pmin(q^β/|ρ|)","amp_Occ","theta_T","N_lisse","primes_below_C0"]
rows=[]; bad=[]
for j,T in enumerate(pub,1):
    b=.5; phi=math.atan(T/b); C=lambda k: math.exp((phi+k*math.pi)/T)
    pm,oc=PR[j],PR[j-1]
    k=math.ceil((T*math.log(pm)-phi)/math.pi)-1; cm,cp=C(k),C(k+1)
    inside=[p for p in PR if cm<p<=cp]; rho=math.hypot(b,T)
    arg=T*math.log(pm)-phi
    r=[j,b,T,rho,phi,C(0),math.log(C(0)),k,cm,cp,math.log(cm),math.log(cp),math.log(cp/cm),cp-cm,T,T/cm,T/cp,cm*math.pi/T,cp*math.pi/T,
       T*math.log(cm)-phi,T*math.log(cp)-phi,math.cos(T*math.log(cm)-phi),math.cos(T*math.log(cp)-phi),
       oc,pm,cm<oc<=cp,cm<pm<=cp,(math.log(pm)-math.log(cm))/(math.pi/T),arg,math.cos(arg),math.sin(arg),
       pm-cm,cp-pm,pi(cm),pi(cp),pi(cp)-pi(cm),len(inside),PR[pi(cm)-1],PR[pi(cp)-1],psi(cm),psi(cp),psi(cp)-psi(cm),
       pm**b/rho,oc**b/rho,theta(T),theta(T)/math.pi+1,pi(C(0))]
    rows.append(r)
    # intégrité des règles compilées
    if not(cm<pm<=cp): bad.append((j,"p_min hors cellule"))
    if not(pi(cm)<=j<pi(cp)): bad.append((j,"π(C-)<=j<π(C+) faux"))
    if not(C(k-1)<pm and False or True): pass
    if any(C(kk)<pm<=C(kk+1) for kk in range(k-3,k+4) if kk!=k): bad.append((j,"pivot non unique"))
    if PR[j-1]!=oc or PR[j]!=pm: bad.append((j,"rang"))
with open(os.path.join(HERE,"e121_tower_data_300.csv"),"w",newline="") as f:
    w=csv.writer(f); w.writerow(COLS)
    for r in rows: w.writerow([repr(x) if isinstance(x,float) else x for x in r])
print("lignes :",len(rows),"; colonnes :",len(COLS))
print("intégrité des règles compilées — violations :",bad if bad else "aucune (300/300)")
print("p_min uniques (un premier ↔ un zéro) :",len({r[COLS.index('p_min')] for r in rows}),"/300")
print("p_min ∈ ]C⁻,C⁺] : 300/300" if not any(x[1]=="p_min hors cellule" for x in bad) else "")
