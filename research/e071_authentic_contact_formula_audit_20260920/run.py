#!/usr/bin/env python3
# E071 — authentic-contact formula audit (2026-09-20)
# Experimental controls only: OFF beta values are not asserted zeta zeros.
import math, csv, pathlib

TS=[14.134725141735,21.022039638772,25.010857580146,30.424876125860,32.935061587739,37.586178158826,40.918719012147,43.327073280915,48.005150881167,49.773832477672,52.970321477714,56.446247697063,59.347044002602,60.831778524610,65.112544048082]
KS=[4,10,14,22,26,33,37,42,50,53,60,66,70,74,81]
PIVOTS=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
OFF=[0.10,0.25,0.40,0.45,0.49]

def phase(T,b): return math.atan(T/b)
def contacts(T,b,k):
    ph=phase(T,b)
    return math.exp((ph+k*math.pi)/T),math.exp((ph+(k+1)*math.pi)/T)
def branch_from_pivot(T,b,p):
    return math.floor((T*math.log(p)-phase(T,b))/math.pi)
def zero_only_from_2(T,b):
    return math.ceil(max(0.0,(T*math.log(2)-phase(T,b))/math.pi))
def recover(cm,cp):
    T=math.pi/math.log(cp/cm)
    b=T/math.tan(T*math.log(cm))
    return T,b

rows=[]
for n,(T,k,p) in enumerate(zip(TS,KS,PIVOTS),1):
    for kind,b in [('ON',.5)]+[(f'OFF1_{x:.2f}',x) for x in OFF]+[(f'OFF2_{1-x:.2f}',1-x) for x in OFF]:
        cm,cp=contacts(T,b,k)
        Tr,br=recover(cm,cp)
        kp=branch_from_pivot(T,b,p)
        k2=zero_only_from_2(T,b)
        orient='DIRECT' if b<=.5 else 'REVERSED'
        rows.append(dict(n=n,T=T,beta=b,kind=kind,orientation=orient,k_historical=k,
            k_from_historical_pivot=kp,k_from_fixed_origin_2=k2,Cminus=cm,Cplus=cp,
            delta_log=math.log(cp/cm),pi_over_T=math.pi/T,
            recovered_T=Tr,recovered_beta=br,
            err_T=abs(Tr-T),err_beta=abs(br-b)))
out=pathlib.Path('/tmp/e071.csv')
with out.open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=rows[0]);w.writeheader();w.writerows(rows)
print('ROWS',len(rows))
print('MAX_T_ERROR',max(r['err_T'] for r in rows))
print('MAX_BETA_ERROR',max(r['err_beta'] for r in rows))
print('PIVOT_BRANCH_MATCH',sum(r['k_from_historical_pivot']==r['k_historical'] for r in rows),'/',len(rows))
print('ZERO_ONLY_2_MATCH_HISTORICAL',sum(r['k_from_fixed_origin_2']==r['k_historical'] for r in rows),'/',len(rows))
for r in rows:
    if r['kind'] in ('ON','OFF1_0.40','OFF2_0.60'):
        print(r['n'],r['kind'],f"{r['beta']:.2f}",r['orientation'],r['k_historical'],f"{r['Cminus']:.12f}",f"{r['Cplus']:.12f}",f"{r['recovered_beta']:.12f}")
