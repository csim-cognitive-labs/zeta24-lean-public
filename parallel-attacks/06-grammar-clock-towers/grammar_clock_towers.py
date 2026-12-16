#!/usr/bin/env python3
"""Attaque 6/6: horloge grammaire premiers (dwell/age/mot ecarts) vs Tours contacts/porteurs.
Question: l'age/dwell au raccord p contraint-il la somme des Tours S(p)=sum_i c_i(a,p,b)
au-dela de la geometrie des ecarts (g1=p-a,g2=b-p,log p) ?
c_i ne depend que du triplet (a,p,b) et de gamma_i: tout effet de l'histoire
(age, dwell, mot) doit etre medie par la distribution des ecarts. Tests:
1) correlation partielle age->S a (g1,g2) fixes (effets fixes) + log p, permutation intra-strate.
2) R2 hors-echantillon: geometrie seule vs geometrie+grammaire.
3) Controle Markov: chaines d'etats markoviennes + ecarts reechantillonnes par transition;
   horloge (hazard par age) et distribution de S a ecarts donnes comparees au reel.
Aucun push, aucune claim RH."""
import math, json
import numpy as np, mpmath as mp
rng=np.random.default_rng(20261216)
mp.mp.dps=15
NMAX=500000
s=bytearray(b"\x01")*(NMAX+1); s[0:2]=b"\x00\x00"
for i in range(2,int(NMAX**.5)+1):
    if s[i]: s[i*i::i]=b"\x00"*len(s[i*i::i])
PR=np.array([i for i,v in enumerate(s) if v],dtype=np.int64)
PR=PR[PR>3]  # etats mod6 in {1,5}
state=(PR%6==5).astype(int)  # 0->1,1->5
# age: longueur du run courant incluant p
age=np.ones(len(PR),dtype=int)
for i in range(1,len(PR)):
    age[i]=age[i-1]+1 if state[i]==state[i-1] else 1
# raccords: indices 2..len-3 (histoire >=2 transitions, b existe)
idx=np.arange(2,len(PR)-1)
a=PR[idx-1].astype(float); p=PR[idx].astype(float); b=PR[idx+1].astype(float)
g1=p-a; g2=b-p; logp=np.log(p)
st=state[idx]; ag=age[idx].astype(float)
prev_switch=(state[idx]!=state[idx-1]).astype(float)
prev2_switch=(state[idx-1]!=state[idx-2]).astype(float)
dwell_prev=np.where(age[idx-1]>0,age[idx-1],1).astype(float)  # age au raccord precedent
gap_prev=(PR[idx-1]-PR[idx-2]).astype(float)
# Tours: 200 premieres, c_i=2 Re J(1/2+i gamma, a,p,b)
gam=np.array([float(mp.im(mp.zetazero(n))) for n in range(1,201)])
def tower_sum(a,p,b,gam):
    out=np.zeros(len(p))
    for k in range(0,len(p),20000):
        aa,pp,bb=a[k:k+20000,None],p[k:k+20000,None],b[k:k+20000,None]
        rho=0.5+1j*gam[None,:]
        C=((bb-pp)*np.exp(rho*np.log(aa))+(pp-aa)*np.exp(rho*np.log(bb)))/(bb-aa)-np.exp(rho*np.log(pp))
        out[k:k+20000]=(2*np.real(C/(rho*(rho-1)))).sum(axis=1)
    return out
S=tower_sum(a,p,b,gam)
S50=tower_sum(a,p,b,gam[:50])
print(f"raccords={len(p)} S200 mean={S.mean():.5f} sd={S.std():.5f} switch={prev_switch.mean():.4f}")

def ols_r2(X,y):
    beta,*_=np.linalg.lstsq(X,y,rcond=None); r=y-X@beta
    return 1-r.var()/y.var(),beta,r
def design_geo():
    return np.column_stack([np.ones(len(p)),logp,1/logp,g1,g2,g1*g2/(g1+g2),np.log(g1),np.log(g2)])
def design_gram():
    return np.column_stack([st,np.minimum(ag,6),prev_switch,prev2_switch,gap_prev,np.minimum(dwell_prev,6)])
Xg,Xr=design_geo(),np.column_stack([design_geo(),design_gram()])
# split chronologique 50/50 (hors echantillon en adresse)
perm=rng.permutation(len(p)); h=len(p)//2; tr,te=perm[:h],perm[h:]
# cible normalisee par l'echelle geometrique du raccord
hgeo=g1*g2/(g1+g2); Sn=S*np.sqrt(p)/hgeo
res={}
for tname,y in [('S',S),('S_norm',Sn)]:
    for name,X in [('geo',Xg),('geo+gram',Xr),('gram_seule',np.column_stack([np.ones(len(p)),design_gram()]))]:
        _,beta,_=ols_r2(X[tr],y[tr]); r=y[te]-X[te]@beta
        res[f'{tname}:{name}']=dict(r2_oos=float(1-r.var()/y[te].var()))
print(res)
# 1) effets fixes (g1,g2) exacts, strates >=200 raccords: S ~ strate + logp, puis age
key={}
keys=list(zip(g1.astype(int),g2.astype(int)))
from collections import Counter
cnt=Counter(keys); keep=np.array([cnt[k]>=200 for k in keys])
def demean(v,keys,keep):
    out=np.zeros(keep.sum()); kk=[k for k,m in zip(keys,keep) if m]; vv=v[keep]
    df={}
    for i,k in enumerate(kk): df.setdefault(k,[]).append(i)
    for k,ii in df.items(): out[ii]=vv[ii]-vv[ii].mean()
    return out,df
Sd,df=demean(S,keys,keep); Ld,_=demean(logp,keys,keep); Ad,_=demean(np.minimum(ag,6),keys,keep)
Pd,_=demean(prev_switch,keys,keep)
def partial(y,x,z):
    # residus apres z
    ry=y-z*(y@z)/(z@z); rx=x-z*(x@z)/(z@z)
    return float(rx@ry/np.sqrt((rx@rx)*(ry@ry)))
pc_age=partial(Sd,Ad,Ld); pc_prev=None  # prev_switch determine par g1 mod 6: variance intra-strate nulle
n=int(keep.sum())
# permutation age intra-strate (g1,g2)
agk=np.minimum(ag,6)[keep]; strata=list(df.values())
null=[]
for _ in range(1000):
    perm=agk.copy()
    for ii in strata: perm[ii]=rng.permutation(perm[ii])
    # demean permute (meme moyenne par strate)
    pd_=perm.copy()
    for ii in strata: pd_[ii]-=perm[ii].mean()
    null.append(partial(Sd,pd_,Ld))
null=np.array(null)
print(f"FE n={n} strates={len(df)} partial_age={pc_age:.5f} perm_sd={null.std():.5f} "
      f"p_perm={float((np.abs(null)>=abs(pc_age)).mean()):.3f} partial_prevswitch=determine_par_g1_mod6 "
      f"se_theorique~{1/math.sqrt(n):.5f}")
# correlation brute age-S (sans controle) pour montrer la mediation
raw=float(np.corrcoef(np.minimum(ag,6),S)[0,1])
raw_g=float(np.corrcoef(g2,S)[0,1])
print(f"corr brute age-S={raw:.4f} g2-S={raw_g:.4f}")
# 3) controle Markov: matrice transition reelle, ecarts reechantillonnes par type de transition
trans={}
for u in (0,1):
    for v in (0,1):
        m=(state[:-1]==u)&(state[1:]==v); trans[(u,v)]=np.diff(PR)[m].astype(float)
P=np.array([[float(((state[:-1]==u)&(state[1:]==v)).sum()) for v in (0,1)] for u in (0,1)])
P=P/P.sum(axis=1,keepdims=True)
def hazard(states):
    ag_=np.ones(len(states),int)
    for i in range(1,len(states)): ag_[i]=ag_[i-1]+1 if states[i]==states[i-1] else 1
    sw=(states[1:]!=states[:-1])
    return [float(sw[ag_[:-1]==k].mean()) for k in (1,2,3,4)],ag_
hz_real,_=hazard(state)
# simulation Markov meme longueur, adresses reconstruites par ecarts reechantillonnes
M=len(PR); sim_state=np.zeros(M,int); sim_gap=np.zeros(M-1)
pool={(u,v):rng.choice(trans[(u,v)],size=M) for u in (0,1) for v in (0,1)}
ptr={(u,v):0 for u in (0,1) for v in (0,1)}
draws=rng.random(M-1); cur=0
for i in range(M-1):
    nxt=int(draws[i]>P[cur,0]); sim_state[i+1]=nxt
    sim_gap[i]=pool[(cur,nxt)][ptr[(cur,nxt)]]; ptr[(cur,nxt)]+=1; cur=nxt
hz_markov,sim_age=hazard(sim_state)
sim_pos=np.concatenate([[PR[0]],PR[0]+np.cumsum(sim_gap)])
si=np.arange(2,M-1)
S_sim=tower_sum(sim_pos[si-1],sim_pos[si],sim_pos[si+1],gam)
print(f"hazard reel age1-4={[round(x,4) for x in hz_real]} markov={[round(x,4) for x in hz_markov]}")
print(f"S reel sd={S.std():.5f} S markov sd={S_sim.std():.5f} mean reel={S.mean():.5f} markov={S_sim.mean():.5f}")
# Var(S | g1,g2) reel vs markov: residu apres effets fixes strates communes
def fe_resid_sd(g1_,g2_,S_):
    kk=list(zip(g1_.astype(int),g2_.astype(int))); c=Counter(kk)
    keep_=np.array([c[k]>=200 for k in kk]); d,_=demean(S_,kk,keep_)
    return float(d.std()),int(keep_.sum())
print("FE resid sd reel",fe_resid_sd(g1,g2,S),"markov",fe_resid_sd(sim_gap[si-1],sim_gap[si],S_sim))
out=dict(n_junctions=int(len(p)),switch_rate=float(prev_switch.mean()),
  S200_mean=float(S.mean()),S200_sd=float(S.std()),S50_sd=float(S50.std()),
  r2_oos=res,corr_raw_age_S=raw,corr_raw_g2_S=raw_g,
  fe=dict(n=n,n_strata=len(df),partial_age=pc_age,partial_prev_switch=pc_prev,
          perm_sd=float(null.std()),p_perm=float((np.abs(null)>=abs(pc_age)).mean())),
  hazard_real=hz_real,hazard_markov=hz_markov,
  markov=dict(S_sd=float(S_sim.std()),S_mean=float(S_sim.mean()),
              fe_resid_sd=fe_resid_sd(sim_gap[si-1],sim_gap[si],S_sim)[0],
              fe_resid_sd_real=fe_resid_sd(g1,g2,S)[0]),
  transition_matrix=P.tolist())
json.dump(out,open('results.json','w'),indent=1)
print(json.dumps(out,indent=1))
