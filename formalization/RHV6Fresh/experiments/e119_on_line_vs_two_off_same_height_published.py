#!/usr/bin/env python3
"""E119 — 300 zéros ON (T publiés Odlyzko, β=1/2) puis deux OFF de MÊME hauteur (β, 1-β) aux mêmes 300 T.
Capture par Tour : φ, C_0, k_stop (pivot avant), C-, C+, largeur d'anneau, vitesse de rotation T (rad par unité de log q),
vitesse de contact, amplitude q^β/|ρ| aux deux raccords, J.  AUCUN zéro OFF réel : formules évaluées (CLAUDE.md §4).
Convention : p_0=2 ; Occ(Z_j)=p_{j-1}, p_min(Z_j)=p_j."""
import math,os,csv
HERE=os.path.dirname(os.path.abspath(__file__))
pub=[float(l) for l in open(os.path.join(HERE,"data","odlyzko_zeros1_first300.txt")) if l.strip()]
def sieve(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PR=sieve(60000)
def tower(b,T,q):
    phi=math.atan(T/b); C=lambda k: math.exp((phi+k*math.pi)/T)
    k=math.ceil((T*math.log(q)-phi)/math.pi)-1
    cm,cp=C(k),C(k+1)
    assert cm<q<=cp*(1+1e-12)
    rho=math.hypot(b,T)
    return dict(beta=b,T=T,phi=phi,C0=C(0),q=q,k=k,Cminus=cm,Cplus=cp,ring_log=math.log(cp/cm),
                ring_arith=cp-cm,omega_log=T,omega_at_contact=T/cm,contact_speed=cm*math.pi/T,
                cos_check=math.cos(T*math.log(cm)-phi)*(-1)**k,amp=q**b/rho)
FIELDS=["beta","T","phi","C0","q","k","Cminus","Cplus","ring_log","ring_arith","omega_log","omega_at_contact","contact_speed","cos_check","amp"]
def dump(name,rows):
    with open(os.path.join(HERE,name),"w",newline="") as f:
        w=csv.writer(f); w.writerow(["j","tower"]+FIELDS)
        for j,tag,d in rows: w.writerow([j,tag]+[repr(d[x]) for x in FIELDS])
# ---- ON : 300 zéros, chacun sa Tour sur p_min(Z_j)=p_j
on=[(j,"ON",tower(.5,pub[j-1],PR[j])) for j in range(1,301)]
dump("e119_on_towers.csv",on)
print("ON 300 zéros : cos_check min",min(d["cos_check"] for _,_,d in on),"; k min/max",min(d['k'] for _,_,d in on),max(d['k'] for _,_,d in on))
# ---- ON passages consécutifs (Z_j -> Z_{j+1}) : J = (Tl-Te)·log(p_{n_e+2}/p_{n_e+1}), n_e = j-1
Jon=[(pub[j]-pub[j-1])*math.log(PR[j+1]/PR[j]) for j in range(1,300)]
print("ON passages : J>0 sur",sum(1 for x in Jon if x>0),"/299 ; J min %.4f max %.4f"%(min(Jon),max(Jon)))
# ---- OFF même hauteur : e=(β,T), l=(1-β,T) ; e: p_min=p_j ; l: Occ(l)=p_j, p_min(l)=p_{j+1}
for b in (0.4,0.2):
    rows=[];stat=dict(sameOcc=0,samePmin=0,dk0=0,dk1=0,J0=0,ampEq2=0,dCmin=[],cont=0)
    for j in range(1,300):
        T=pub[j-1]
        e_occ=tower(b,T,PR[j]); l_occ=tower(1-b,T,PR[j]); e_pm=e_occ; l_pm=tower(1-b,T,PR[j+1])
        rows+= [(j,"OFF_e_at_pmin(e)",e_occ),(j,"OFF_l_at_Occ(l)",l_occ),(j,"OFF_l_at_pmin(l)",l_pm)]
        stat["sameOcc"]+= e_occ["k"]==l_occ["k"]           # raccord Occ(l)=p_min(e) lu par les deux grilles
        d=l_occ["k"]-e_occ["k"]; stat["dk0"]+=d==0; stat["dk1"]+=d==1
        stat["J0"]+= abs((T-T)*math.log(PR[j+1]/PR[j]))==0   # Te=Tl
        stat["dCmin"].append(min(abs(e_occ["Cminus"]-l_occ["Cminus"]),abs(e_occ["Cplus"]-l_occ["Cplus"])))
        # amplitude aux deux raccords q1=p_j, q2=p_{j+1} : rapport ‖e‖/‖l‖ = q^{b-(1-b)} (même |ρ|)
        r1=PR[j]**(2*b-1); r2=PR[j+1]**(2*b-1)
        stat["ampEq2"]+= abs(r1-1)<1e-12 and abs(r2-1)<1e-12
    dump(f"e119_off_beta{b}_towers.csv",rows)
    print(f"OFF β={b}/{1-b} (299 passages nuls) : mêmes cellules au raccord Occ(l)=p_min(e) : {stat['sameOcc']}/299 ; Δk∈{{0:{stat['dk0']},1:{stat['dk1']}}} ; "
          f"J=0 : {stat['J0']}/299 ; min|ΔC contact| = {min(stat['dCmin']):.3e} (>0 partout : {all(x>0 for x in stat['dCmin'])}) ; "
          f"rapport d'amplitude = 1 aux 2 raccords : {stat['ampEq2']}/299 ; Δφ max {max(abs(math.atan(T/b)-math.atan(T/(1-b))) for T in pub):.4f} ; ω identique (T commun) : oui")
