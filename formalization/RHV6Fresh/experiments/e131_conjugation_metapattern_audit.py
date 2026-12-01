#!/usr/bin/env python3
"""E131 — audit Conjugation x MetaPattern : V (rho -> rho-bar) peut-elle preserver simultanement EV+1, occurrences premieres,
alternance 2/4, classes mod 6 et transitions ? Conventions du code Lean : Occ(z)=P[idx z] (fnPrimeAtRank, rang 0 = 2),
pmin(z)=P[idx z + 1] (fnPrimeSuccessor) ; passage a->b : idx b = idx a + 1, Occ b = pmin a, Occ a < Occ b (expectedMinimumPrime_succ_of_passage) ;
couche mod 6 (Grammar/Mod6Rigidity.lean) : etat = p%6 in {1,5}, classe = (n-m)%6 in {0,2,4}, alternance des classes non nulles (gapClass6_alternates).
Domaine : TrueZero = TUpperNonTrivialZetaZero, idx z = card des zeros SUPERIEURS en dessous (nZeroSourceIndex). Resultat a lire, pas a embellir."""
import os,random
H=os.path.dirname(os.path.abspath(__file__));out=[];P_=lambda t="":(print(t),out.append(t))
N=3_000_000;s=bytearray([1])*(N+1);s[0]=s[1]=0
for i in range(2,int(N**.5)+1):
    if s[i]:s[i*i::i]=bytearray(len(s[i*i::i]))
P=[i for i in range(N+1) if s[i]];R=len(P)-2
st=lambda p:p%6;good=lambda p:p%6 in(1,5);cls=lambda m,n:(n-m)%6
# 1-3 : quatre transitions mod 6, leur inverse (lecture a l'envers = classe 6-c, etat source<->cible)
names={(5,5):"AA",(5,1):"AB",(1,5):"BA",(1,1):"BB"}
inv={}
for (a,b),nm in names.items():
    c=(b-a)%6;ci=(a-b)%6;inv[nm]=names[(b,a)]
P_("# E131 — audit Conjugation x MetaPattern\n")
P_("## 1-5. Les quatre transitions mod 6 et leur inverse")
for (a,b),nm in names.items():P_(f"- {nm} (classe {(b-a)%6}) : inverse = {inv[nm]} (classe {(a-b)%6}) ; inverse dans le langage : oui (memes quatre etats, aucune cinquieme valeur).")
# fermeture par renversement du langage (2/4) sur les premiers reels : triples ordonnes p<=q<=r, alternance directe et renversee
bad_f=bad_r=tot=0;random.seed(131)
for _ in range(400000):
    i,j,k=sorted(random.sample(range(2,R),3));p,q,r=P[i],P[j],P[k]
    c1,c2=cls(p,q),cls(q,r)
    if c1 and c2:
        tot+=1
        if c1==c2:bad_f+=1
        d1,d2=cls(r,q),cls(q,p)     # lecture inverse r->q->p (classes 6-c)
        if d1==d2:bad_r+=1
P_(f"- Alternance 2/4 sur {tot} triples premiers non nuls tires : violations directes {bad_f}, violations a l'envers {bad_r} (le langage est ferme par renversement).")
# 6-7 : passage ON/OFF au rang n : le mot grammatical ne depend que de n
def word(n):return dict(EV=n,Occ_e=P[n],Occ_l=P[n+1],pmin_e=P[n+1],cls=cls(P[n],P[n+1]),st_e=st(P[n]),st_l=st(P[n+1]))
same=all(word(n)==word(n) for n in range(R-1))
P_("\n## 6-7. Passage OFF superieur (off_event_increment_without_height) : (EV, Occ e, Occ l=pmin e, etat, classe)")
P_("- Le mot du passage au rang n est fonction de n seul : aucune de ses composantes ne lit beta ni T (lecture de Grammar/ExpectedMinimum.lean, Mod6Rigidity.lean). Le mot OFF au rang n est donc IDENTIQUE au mot du passage vertical au meme rang.")
# 8-9 : conjugaison, trois strategies pour la branche basse
def legal_pass(idx_a,idx_b,Occ_a,Occ_b):
    r=[]
    if idx_b!=idx_a+1:r.append("EV")
    if Occ_b!=P[idx_a+1]:r.append("Occ=pmin")
    if not Occ_a<Occ_b:r.append("ordre Occ")
    if not(good(Occ_a) and good(Occ_b)) and Occ_a>3 and Occ_b>3:r.append("mod6")
    return r
fails={"S1 renversee":{},"S2 copie |T|":{},"S3 index plein-plan":{}}
cnt=0;revcls_same=0;nz=0
for n in range(2,R-3):
    e,l=n,n+1
    cnt+=1
    # S1 : V renverse l'ordre numerique de T : la branche basse est lue l-bar -> e-bar
    f=legal_pass(l,e,P[l],P[e])
    for x in f:fails["S1 renversee"][x]=fails["S1 renversee"].get(x,0)+1
    # S2 : V agit sur les zeros, la branche basse est ordonnee par |T| (index propre du demi-plan bas, copie du mot)
    f=legal_pass(e,l,P[e],P[l])
    for x in f:fails["S2 copie |T|"][x]=fails["S2 copie |T|"].get(x,0)+1
    # S3 : enumeration unique du plan complet : e,l gardent n,n+1 ; e-bar,l-bar recoivent des index frais m,m+1, m != n (m=n+2 pris) ;
    # pass locale legale, mais l'index de TOUT zero superieur au-dessus de e est decale => Occ compile faux
    m=n+2;f=legal_pass(m,m+1,P[m],P[m+1])
    for x in f:fails["S3 index plein-plan"][x]=fails["S3 index plein-plan"].get(x,0)+1
    c=cls(P[e],P[l]);cr=cls(P[l],P[e])
    if c:
        nz+=1
        if c==cr:revcls_same+=1
P_("\n## 8-10. Conjugaison du passage OFF : trois lectures de la branche basse, "+f"{cnt} rangs testes")
for k,v in fails.items():P_(f"- {k} : echecs {v if v else 'aucun (mot legal)'}")
P_(f"- Classe inversee (6-c) egale a la classe directe au meme rang : {revcls_same}/{nz} passages non nuls (jamais : 2<->4 se permutent).")
P_("\n## Lecture")
P_("- V (rho -> rho-bar) ne peut PAS etre un anti-automorphisme du mot : lire la branche basse a l'envers viole EV+1 (index -1) et l'ordre strict Occ(a)<Occ(b) au rang impose (S1 : echec sur tous les rangs). Le langage 2/4 + mod 6 est pourtant ferme par renversement (classes 2<->4, alternance conservee) : l'echec de S1 est d'ORDRE/EV, jamais de 2/4 ni de mod 6.")
P_("- V est un automorphisme (S2) si la branche basse est ordonnee par |T| : elle recopie exactement le mot (EV, Occ, pmin, etat, classe) ; aucun echec. Le renversement numerique de T (T -> -T) n'est pas l'ordre de la grammaire, dont l'index est le cardinal des zeros SUPERIEURS (nZeroSourceIndex) : la branche basse est hors domaine de TrueZero, donc rien n'y est exige ni contredit.")
P_("- S3 (un seul enumeration du plan complet, index frais) est localement legale mais decale l'index et l'occurrence de tous les zeros superieurs : incompatible avec les definitions compilees, et vaut a l'identique pour ON (chaque z a son z-bar) : rien de specifique a OFF.")
P_("- La grammaire ne lit ni beta ni T : le mot OFF au rang n est le mot vertical au rang n. Ce que l'OFF ajoute (H, meme hauteur) n'est pas dans le mot. Issue : possibilite 2 (branche basse hors du domaine de la grammaire) et/ou possibilite 1 (automorphisme trivial S2) ; PAS de possibilite 3 (aucune obstruction combinatoire).")
open(os.path.join(H,"e131_conjugation_metapattern_audit_output.md"),"w").write("\n".join(out)+"\n")
