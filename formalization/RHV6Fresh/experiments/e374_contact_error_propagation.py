#!/usr/bin/env python3
"""E374: finite-difference sensitivity of authentic contact inversion."""
import json, math
from e364_fixed_spectral_windows import ROOT, TS, contact
def invert(cm,cp):
    d=math.log(cp/cm); t=math.pi/d; b=t/math.tan(t*math.log(cm)); return t,b
def run():
    rows=[]
    for t in TS[:36]:
        cm,cp=contact(.5,t,0),contact(.5,t,1); t0,b0=invert(cm,cp); eps=1e-8
        tp,bp=invert(cm*(1+eps),cp*(1-eps))
        rows.append({'T':float(t),'beta':.5,'T_recovered':t0,'beta_recovered':b0,'dT_numeric':(tp-t0)/eps,'dbeta_numeric':(bp-b0)/eps,'branch':'k=0 authentic consecutive contacts'})
    out={'experiment':'E374','rows':rows,'formula':'T=pi/log(Cplus/Cminus); beta=T/tan(T log Cminus)','status':'direct sensitivity control only; prime-only contact construction remains open'}
    (ROOT/'e374_results.json').write_text(json.dumps(out,indent=2)+'\n'); return out
if __name__=='__main__': run(); print('E374 written')
