#!/usr/bin/env python3
"""E130 — holonomie du quartet OFF (ρ, ρ*, ρ̄*, ρ̄) : transports H (β→1−β) et V (T→−T), produit autour du cycle HVHV.
État z=(β,T) ; A_z(M)=M^β/‖ρ‖ ; x_z(M)=(T log M−φ)/π, φ=arctan(T/β) (impaire en T) ; u=x−(⌈x⌉−1).
Transport énergétique = rapport A_suivant/A_courant ; transport de phase = Δx. Holonomie = produit / somme sur le cycle.
Résultat à lire, pas à embellir : voir sortie."""
import math,random,os
H=os.path.dirname(os.path.abspath(__file__));out=[];P=lambda t="":(print(t),out.append(t))
A=lambda b,T,M:M**b/math.hypot(b,T)
X=lambda b,T,M:(T*math.log(M)-math.atan2(T,b))/math.pi
def U(x):k=math.ceil(x)-1;return x-k
Hm=lambda s:(1-s[0],s[1]);Vm=lambda s:(s[0],-s[1])
def cycle(b,T,M):
    s=(b,T);path=[s]
    for f in(Hm,Vm,Hm,Vm):s=f(s);path.append(s)
    hol=1.0;dx=0.0;ratios=[];dxs=[]
    for a,c in zip(path,path[1:]):
        r=A(*c,M)/A(*a,M);d=X(*c,M)-X(*a,M);hol*=r;dx+=d;ratios.append(r);dxs.append(d)
    return path,hol,dx,ratios,dxs
random.seed(130);mh=0;md=0;n=0;mv=0;mu=0;nu=0
for _ in range(20000):
    b=random.uniform(.01,.499);T=random.uniform(2,2000);M=random.choice([2,3,5,7,11,101,1009,10007])
    p,h,d,r,dd=cycle(b,T,M);mh=max(mh,abs(h-1));md=max(md,abs(d));n+=1
    mv=max(mv,abs(r[1]-1),abs(r[3]-1))          # V conserve l'énergie
    x=X(b,T,M);xv=X(b,-T,M)
    if abs(xv+x)>1e-9:mu+=1                       # V : x -> -x
    nu+=1
p,h,d,r,dd=cycle(.3,14.1347,101)
P("# E130 — holonomie du quartet OFF\n")
P(f"- {n} quartets tirés (β∈]0,½[, T∈[2,2000], M premier ou 2..10007).")
P(f"- |holonomie énergétique − 1| max = {mh:.3e} ; |holonomie de phase| max = {md:.3e}  (bruit flottant : cocycle exact).")
P(f"- V conserve l'énergie : |ratio_V − 1| max = {mv:.3e} ; V envoie x → −x (écarts > 1e-9 : {mu}/{nu}).")
P(f"- Exemple β=.3, T=14.1347, M=101 : ratios H haut={r[0]:.6f}, H bas={r[2]:.6f} (inverse du haut, produit={r[0]*r[2]:.12f} : l'arête basse est parcourue en sens inverse), V={r[1]:.3f},{r[3]:.3f}.")
P(f"  Δx par arête : {[round(v,6) for v in dd]} ; somme={sum(dd):.2e}.")
P("- ON (β=½) : H=Id, ratios H = 1 exactement ; le cycle se réduit à V,V.")
P("\n## Lecture")
P("- Tout transport défini comme rapport (ou différence) d'une fonction d'état est un cobord : son holonomie est 1 (0) identiquement, pour OFF comme pour ON. C'est une identité, pas un résultat : le produit télescope.")
P("- V conserve ‖ρ‖ et envoie φ→−φ, T→−T : contact T log C − φ = kπ invariant (k→−k). Les deux arêtes verticales sont conjuguées, l'arête H basse, parcourue en sens inverse, a le rapport inverse de la haute (A(β)/A(1−β) contre A(1−β)/A(β)) : c'est ce qui fait télescoper le cycle, et aucune donnée nouvelle n'apparaît en bas.")
P("- L'énergie horizontale du quartet est celle de E127 ; la moitié inférieure la répète. Une holonomie non triviale exigerait un transport qui ne soit pas un rapport d'états (dépendant du chemin), donc une donnée que ni le raccord ni la formule explicite ne fournissent.")
P("- Orientation : V existe pour ON (ρ, ρ̄ — explicitSum_index_has_opposite_height) ; le flux −∞ n'est pas propre à OFF. Ce que OFF ajoute est H, déjà épuisé (E127/E128, towerRaccord_reverses_of_sameHeight).")
open(os.path.join(H,"e130_quartet_holonomy_published_output.md"),"w").write("\n".join(out)+"\n")
