#!/usr/bin/env python3
"""E129 — stabilité spectrale ON→OFF de la formule explicite (zéros ON publiés E121, 300 zéros).
ψ0(x)=x − Σ_ρ x^ρ/ρ − log2π − ½log(1−x^-2). S_H(x)=Σ_{|γ|≤H}x^ρ/ρ (sommation symétrique en paires ρ,ρ̄).
Partie 1 : la substitution locale d'un quadruplet OFF (ρ,ρ̄,1−ρ̄,1−ρ) à la paire ON (ρ,ρ̄) ajoute une fonction FINIE fixe :
           D_H est constant en H dès que H≥T : « le défaut persiste » est trivial, ce n'est PAS un test de compensation.
Partie 2 : plancher de bruit réel R_H=ψ0−ψ_H (zéros ON seuls) selon H.
Partie 3 : δ minimal pour que le quadruplet injecté dépasse le plancher (critère sup-norme, grossier), selon T_inj et X."""
import csv,math,os,cmath
H0=os.path.dirname(os.path.abspath(__file__))
G=[float(r["T"]) for r in csv.DictReader(open(os.path.join(H0,"e121_tower_data_300.csv")))]
out=[];P=lambda t="":(print(t),out.append(t))
def sieve(n):
    s=bytearray([1])*(n+1);s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]:s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
X=3000;pr=sieve(X)
jumps=sorted({p**k:math.log(p) for p in pr for k in range(1,20) if p**k<=X}.items())
def psi0(x):
    v=sum(l for m,l in jumps if m<x)+sum(l for m,l in jumps if m==x)/2
    return v
xs=[m+.5 for m in range(2,X)]           # entre les sauts
ps=[psi0(x) for x in xs]
def term(x,rho):return x**rho/rho
def S(x,gs):return sum(2*term(x,complex(.5,g)).real for g in gs)
def base(x):return x-math.log(2*math.pi)-.5*math.log(1-x**-2)
def resid(x,psi,gs):return psi-(base(x)-S(x,gs))
P("# E129 — stabilité spectrale ON→OFF (formule explicite, zéros publiés)\n")
P("## 2. Plancher de bruit R_H=ψ0−ψ_H (zéros ON seuls), x∈[2.5,3000)")
floor={}
sub=range(0,len(xs),7)
for Hn in (50,100,200,300):
    r=[resid(xs[i],ps[i],G[:Hn]) for i in sub]
    floor[Hn]=max(abs(v) for v in r);rms=(sum(v*v for v in r)/len(r))**.5
    P(f"- H={Hn} zéros (T≤{G[Hn-1]:.1f}) : max|R|={floor[Hn]:.3f}  rms={rms:.3f}")
def quad(x,beta,g):
    b=beta;return sum(2*term(x,z).real for z in (complex(b,g),complex(1-b,g)))
def D(x,beta,g):return quad(x,beta,g)-2*term(x,complex(.5,g)).real
P("\n## 1. D_H(x)=S^OFF_H−S^ON_H : indépendance vis-à-vis de H (injection j=20, δ=0.1)")
j=20;g=G[j-1];sam=[m+.5 for m in (50,500,2000)]
for Hn in (50,100,200,300):
    Sp=lambda x:S(x,G[:Hn])-2*term(x,complex(.5,g)).real+quad(x,.6,g)
    P(f"- H={Hn} : D(50.5)={Sp(50.5)-S(50.5,G[:Hn]):.12f} D(500.5)={Sp(500.5)-S(500.5,G[:Hn]):.12f} D(2000.5)={Sp(2000.5)-S(2000.5,G[:Hn]):.12f}")
P("  ⇒ identique pour tout H≥T_inj (fonction finie fixe) : la persistance est triviale.")
P("\n## 3. δ minimal visible au-dessus du plancher (max|D|>max|R_300|), x∈[2.5,X)")
for jj in (10,50,100,200):
    g=G[jj-1];res=[]
    for Xc in (100,1000,3000):
        idx=[i for i,x in enumerate(xs) if x<Xc][::3]
        fl=max(abs(resid(xs[i],ps[i],G)) for i in idx)
        dmin=None
        for k in range(1,400):
            d=k*0.00125
            if max(abs(D(xs[i],.5+d,g)) for i in idx)>fl:dmin=d;break
        res.append(f"X={Xc}: plancher {fl:.2f}, δ_visible={'>0.5' if dmin is None else f'{dmin:.4f}'}")
    P(f"- γ_inj={g:.2f} : "+" ; ".join(res))
P("\n## Lecture")
P("- Partie 1 : aucun résultat sur la compensation — la substitution locale ne se compense pas parce qu'elle n'est pas compensée par construction ; la vraie question (existence d'un AUTRE ensemble de zéros donnant le même ψ) est tranchée par l'unicité de −ζ'/ζ, pas par cette expérience.")
P("- Partie 3 : la visibilité d'un OFF dans ψ est gouvernée par le plancher (queue en x log²(xH)/H) ; c'est l'équivalence classique RH ⟺ ψ(x)−x=O(x^{1/2+ε}), de force RH. Aucune obstruction nouvelle.")
open(os.path.join(H0,"e129_spectral_stability_on_off_published_output.md"),"w").write("\n".join(out)+"\n")
