#!/usr/bin/env python3
"""E385 — table TabICL à 2 001 049 lignes (une par rang n ; zéro z_n ↔ p_n). Colonnes exactes, aucune estimation :
grammaire (états de transition 11/15/51/55 codés 0..3, états précédents, bilans A,B, longueur de séjour), écarts (g_n,g_{n+1} normalisés),
géométrie de la Tour de z_n (phase φ=arctan(T/β), β=1/2) lue sur p_{n+1}, p_{n+2} : position fractionnaire u,v dans l'anneau, parité de l'indice d'anneau,
largeur w=T·log(p_{n+2}/p_{n+1})/π, L_n. Colonnes de CONTRÔLE : mêmes colonnes avec T_{n+2} (décalage de rang) et T permuté (witness)."""
import numpy as np, pathlib, json
HERE=pathlib.Path(__file__).resolve().parent; D=np.load(HERE/'series'/'rank_series.npz'); T=D['T']; p=D['p'].astype(np.int64); N=len(p)-3
n=np.arange(1,N+1); lp=np.log(p.astype(float)); m6=p%6
st=np.zeros(len(p),dtype=np.int8); a=m6[:-1]; b=m6[1:]; st[1:]=np.where((a==1)&(b==1),0,np.where((a==1)&(b==5),1,np.where((a==5)&(b==1),2,3)))   # transition p_{k-1}→p_k
A=np.cumsum((st==0).astype(np.int32)-(st==3)); B=np.cumsum((st==1).astype(np.int32)-(st==2))
flip=((st==1)|(st==2)); last=np.maximum.accumulate(np.where(flip,np.arange(len(p)),0)); dwell=np.arange(len(p))-last
def cell(Tv,idx_p):
    phi=np.arctan(Tv/0.5); x=(Tv*np.log(p[idx_p].astype(float))-phi)/np.pi; k=np.ceil(x)-1; return x-np.floor(x),(k%2),k
cols={}
i=n   # indices 0-based : zéro z_n est T[n], premier p_n est p[n] (même 0-based)
cols['rank']=n.astype(np.float32); cols['T']=T[i].astype(np.float32); cols['logp']=lp[i].astype(np.float32)
cols['g0']=((p[i+1]-p[i])/lp[i]).astype(np.float32); cols['g1']=((p[i+2]-p[i+1])/lp[i]).astype(np.float32)
cols['s_prev2']=st[i-1]; cols['s_prev1']=st[i]; cols['A']=A[i].astype(np.float32); cols['B']=B[i].astype(np.int8); cols['dwell']=np.minimum(dwell[i],64).astype(np.float32)
cols['s_next']=st[i+1]; cols['s_next2']=st[i+2]                      # transitions p_n→p_{n+1} et p_{n+1}→p_{n+2}
cols['chi3_next']=np.where(m6[i+1]==1,1,-1).astype(np.int8); cols['chi3_next2']=np.where(m6[i+2]==1,1,-1).astype(np.int8)
rng=np.random.default_rng(385); Tperm=T[rng.permutation(len(T))]
for tag,Tv in (('',T[i]),('_sh2',T[i+2]),('_perm',Tperm[i])):
    u2,k2p,k2=cell(Tv,i+2); u1,k1p,k1=cell(Tv,i+1)
    cols['u'+tag]=u2.astype(np.float32); cols['v'+tag]=u1.astype(np.float32); cols['kpar2'+tag]=k2p.astype(np.int8); cols['kpar1'+tag]=k1p.astype(np.int8)
    cols['w'+tag]=(Tv*np.log(p[i+2].astype(float)/p[i+1])/np.pi).astype(np.float32)
phi=np.arctan(T[i]/0.5); k=np.ceil((T[i]*lp[i+2]-phi)/np.pi)-1; Cm=np.exp((phi+k*np.pi)/T[i]); cols['L']=(p[i+1]<=Cm).astype(np.int8)
np.savez(HERE/'series'/'e385_table.npz',**cols); meta={'rows':int(N),'columns':list(cols),'L_rate':float(cols['L'].mean()),'dwell_cap':64}
(HERE/'e385_table_meta.json').write_text(json.dumps(meta,indent=1)); print(meta['rows'],len(cols),'colonnes ; taux L',meta['L_rate'])
