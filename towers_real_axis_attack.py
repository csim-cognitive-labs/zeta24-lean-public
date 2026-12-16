#!/usr/bin/env python3
"""Tours axe reel: contacts/raccords, reste famille finie, absorption.
Chaque Tour = paire conjuguee connue, lue au point de rencontre p
(premier partage) via part imposee corde J. Pas de claim RH.
"""
import math, json
import numpy as np, mpmath as mp
mp.mp.dps=15
def primes_upto(n):
 s=bytearray(b"\x01")*(n+1); s[0:2]=b"\x00\x00"
 for i in range(2,int(n**.5)+1):
  if s[i]: s[i*i::i]=b"\x00"*len(s[i*i::i])
 return [i for i,v in enumerate(s) if v]
PR=primes_upto(100000); PS=set(PR)
def Lambda(nu):
 if nu in PS: return math.log(nu)
 n=nu
 for q in PR:
  if q*q>n: break
  if n%q==0:
   while n%q==0: n//=q
   return math.log(q) if n==1 else 0.
 return 0.
def chord(f,a,p,b): return ((b-p)*f(a)+(p-a)*f(b))/(b-a)-f(p)
def J(rho,a,p,b):
 C=((b-p)*a**rho+(p-a)*b**rho)/(b-a)-p**rho
 return C/(rho*(rho-1))
def excess(beta,T,tr):
 a,p,b=tr
 return (-2*np.real(J(beta+1j*T,a,p,b)+J((1-beta)-1j*T,a,p,b))+4*np.real(J(.5+1j*T,a,p,b)))
NMAX=200
gam=np.array([float(mp.im(mp.zetazero(n))) for n in range(1,NMAX+1)])
weights=2/(.25+gam**2)  # budget variance par Tour, normalisation plafond
total_var=.046201; identified=math.sqrt(total_var)
family=[]
for N in [5,10,25,50,100,200]:
 pv=float(weights[:N].sum()); family.append(dict(N=N,partial_var=pv,rms_family=math.sqrt(pv),gap_to_identified=identified-math.sqrt(pv),var_share=pv/total_var))
triples=[(97,101,103),(541,547,557),(1009,1013,1019),(4999,5003,5009)]
rows=[]
for tr in triples:
 a,p,b=tr; factor=(p-a)*(b-p)/(b-a)
 D=factor*sum(Lambda(nu)*(((nu-a)/(p-a)) if nu<=p else ((b-nu)/(b-p)))/nu for nu in range(a+1,b))
 main=lambda x:x*(math.log(x)-1-.5772156649015329)+math.log(2*math.pi)
 triv=lambda x:sum(x**(-2*k)/(2*k*(2*k+1)) for k in range(1,50))
 base=chord(main,a,p,b)-chord(triv,a,p,b)
 contrib=2*np.real(J(.5+1j*gam,a,p,b))
 rec=dict(triple=tr,D=D,base=base,residual_by_N={},sum_by_N={},max_tower=float(np.abs(contrib).max()),rms_others_200=float(np.sqrt((contrib**2).sum())))
 for N in [5,10,25,50,100,200]:
  S=float(contrib[:N].sum()); rec['sum_by_N'][str(N)]=S; rec['residual_by_N'][str(N)]=base-S-D
 for beta in [.49,.4,.3]:
  Ts=np.linspace(14,2000,20000); E=excess(beta,Ts,tr); rms=float(np.sqrt((E**2).mean()))
  rec[f'off_beta_{beta}']=dict(rms_excess=rms,ratio_rms_others=rms/rec['rms_others_200'],ratio_D=rms/D)
 rows.append(rec)
out=dict(identified_rms=identified,total_var=total_var,measured_prime_rms_1e7=.21079927085245392,gap_measured_identified=identified-.21079927085245392,family=family,raccords=rows,carrier_concentration=dict(first1_share=float(weights[0]/total_var),first5_share=float(weights[:5].sum()/total_var),first10_share=float(weights[:10].sum()/total_var),first50_share=float(weights[:50].sum()/total_var)))
json.dump(out,open('results.json','w'),indent=1)
print(json.dumps(out,indent=1))
