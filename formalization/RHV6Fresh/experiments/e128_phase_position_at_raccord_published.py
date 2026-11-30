#!/usr/bin/env python3
"""E128 — la position/phase de M dans les cellules de e et de l est-elle une loi sensible à β qui sépare ON et horizontal ?
x_z(M)=(T_z log M − φ_z)/π, φ=arctan(T/β) (contacts: T log C − φ = kπ). u_z=x_z−k_z ∈ ]0,1].
Données E121 (299 passages ON publiés). Horizontal: T_l=T_e, β_e<β_l : Δx=−(φ_l−φ_e)/π.
Résultat attendu à lire, pas à embellir : voir sortie."""
import csv,math,os,statistics as s
from collections import Counter
H=os.path.dirname(os.path.abspath(__file__))
R=list(csv.DictReader(open(os.path.join(H,"e121_tower_data_300.csv"))))
T=[float(r["T"]) for r in R];ph=[float(r["phi"]) for r in R];pm=[int(r["p_min"]) for r in R]
out=[];P=lambda t="":(print(t),out.append(t))
def u(Tz,phi,M):
    x=(Tz*math.log(M)-phi)/math.pi;k=math.ceil(x)-1;return x-k,k
ue=[];ul=[];dk=[];du=[];dx=[]
for i in range(299):
    M=pm[i];a,ka=u(T[i],ph[i],M);b,kb=u(T[i+1],ph[i+1],M)
    ue.append(a);ul.append(b);dk.append(kb-ka);du.append(b-a)
    dx.append(((T[i+1]*math.log(M)-ph[i+1])-(T[i]*math.log(M)-ph[i]))/math.pi)
P("# E128 — position de M dans les cellules de e et de l (299 passages ON)\n")
P(f"- Δk=k_l−k_e : {dict(sorted(Counter(dk).items()))}")
P(f"- u_e : min {min(ue):.4f} méd {s.median(ue):.4f} max {max(ue):.4f} ; u_l : min {min(ul):.4f} méd {s.median(ul):.4f} max {max(ul):.4f}")
P(f"- Δu=u_l−u_e : <0 sur {sum(x<0 for x in du)}, >0 sur {sum(x>0 for x in du)}, min {min(du):.3f} méd {s.median(du):.4f} max {max(du):.3f}  ⇒ AUCUN signe imposé : la position relative n'est pas une loi.")
P(f"- Δx=x_l(M)−x_e(M) (avance de phase continue) : min {min(dx):.4f} méd {s.median(dx):.4f} max {max(dx):.4f} ; Δx>0 partout : {all(x>0 for x in dx)}")
P("\n## Horizontal (T_l=T_e, β_e<β_l) : Δx=(φ_e−φ_l)/π")
bad=0;tot=0;mn=1e9
for Tt in (2,5,14.1347,100,1000,1e5):
    for be,bl in((.4,.6),(.1,.9),(.5,.51),(.01,.99)):
        d=(math.atan(Tt/be)-math.atan(Tt/bl))/math.pi;tot+=1;bad+=d<=0;mn=min(mn,d)
P(f"- Δx>0 sur {tot-bad}/{tot} cas horizontaux ; plus petit Δx = {mn:.3e} (φ décroît avec β).")
P("\n## Lecture")
P("- Δx>0 dans les DEUX branches (vertical ET horizontal) : l'avance de phase en M ne détecte pas le mouvement. Elle est réfutée comme loi sensible à β.")
P("- β n'entre dans la phase que par φ=arctan(T/β), effet O(Δβ/T) sans le facteur log M ; l'énergie A=M^β/‖ρ‖ est le seul champ local où Δβ est multiplié par log M — c'est pourquoi le raccord seul détecte le mouvement.")
P("- Aucune identité locale des champs du raccord ne peut donc imposer T_l>T_e : ils sont tous réalisés au même T (towerRaccord_reverses_of_sameHeight). L'information doit être non locale.")
open(os.path.join(H,"e128_phase_position_at_raccord_published_output.md"),"w").write("\n".join(out)+"\n")
