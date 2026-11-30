"""E087 — la collision V ∧ L et l'écart des hauteurs, sur zéros publiés (Odlyzko, 300 premiers).

Conventions du code compilé : n(z_j) = j−1 (zéros comptés depuis 0), Occ(z) = p_{n(z)}, p_min(z) =
p_{n(z)+1}, p_0 = 2 ; φ = arctan(T/β) ; pc(z, q) = ⌈(T log q − φ)/π⌉ − 1 ; seconde Tour de w sur
p_min(w) ; V(z,w) : C^w_{k} < p_min(z) ⟺ pc(w, p_min z) = pc(w, p_min w) ;
L(z,w) : Occ(w) ≤ C^w_{k} ⟺ pc(w, Occ w) < pc(w, p_min w).

Deux situations, toutes deux sur la droite (β = 1/2) :
  (A) paire (z_j, z_j) — le miroir est le membre lui-même : V théorème, L lecture ;
  (B) paire (z_j, z_{j+1}) — deux zéros consécutifs de la droite, ΔT > 0 : V et L lectures.
Cette paire (B) n'est jamais un zéro hors ligne ; elle sert seulement à vérifier numériquement
`pair_exclusive_of_height_lt` (V ∧ L = 0 attendu quel que soit ΔT) et à mesurer V, L séparément.
"""
import math
zs=[float(l.strip()) for l in open('experiments/data/odlyzko_zeros1_first5000.txt') if l.strip()][:301]
def primes(n):
    ps=[];k=2
    while len(ps)<n:
        if all(k%p for p in ps if p*p<=k): ps.append(k)
        k+=1
    return ps
P=primes(400)
def pc(T,beta,q): return math.ceil((T*math.log(q)-math.atan(T/beta))/math.pi)-1
N=300
A_L=0; B_V=0; B_L=0; B_VL=0; A_first=None
for j in range(1,N+1):
    T=zs[j-1]; n=j-1; occ=P[n]; pmin=P[n+1]
    # (A) self pair
    L=pc(T,0.5,occ)<pc(T,0.5,pmin)
    if L: A_L+=1
    elif A_first is None: A_first=j
    # (B) consecutive on-line pair (z_j, z_{j+1}); w = z_{j+1}: Occ(w)=p_{n+1}, p_min(w)=p_{n+2}
    Tw=zs[j]; occw=P[n+1]; pminw=P[n+2]
    V=pc(Tw,0.5,pmin)==pc(Tw,0.5,pminw)
    Lw=pc(Tw,0.5,occw)<pc(Tw,0.5,pminw)
    B_V+=V; B_L+=Lw; B_VL+=(V and Lw)
out=f"""# E087 — collision et écart des hauteurs (300 zéros publiés)

(A) paire (z, z), β = 1/2 : V = 300/300 (théorème self_pair_verification) ; L (Occ dans un anneau
strictement sous celui de p_min) = {A_L}/300 ; premier échec de L au zéro n° {A_first}.

(B) paire (z_j, z_{{j+1}}) consécutifs sur la droite, ΔT > 0 : V = {B_V}/300 ; L = {B_L}/300 ;
V ∧ L = {B_VL}/300 (théorème pair_exclusive_of_height_lt : 0 attendu).

Lecture : la collision V ∧ L est absente avec ΔT > 0 comme avec ΔT = 0 (E086 : 0/300) ; elle ne
dépend pas de l'écart des hauteurs. Sur la droite, la « relation » V ∧ L de la paire (z, z) n'est
pas réalisée dès que Occ(z) et p_min(z) partagent un anneau, ce qui est le cas courant quand
T·log(p_{{n+1}}/p_n) < π.
"""
open('experiments/e087_pair_height_gap_published_output.md','w').write(out); print(out)
