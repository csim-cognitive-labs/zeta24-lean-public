#!/usr/bin/env python3
"""E368: align canonical mod-6 grammar statistics with fixed spectral windows."""
import json, math
import numpy as np
from e364_fixed_spectral_windows import ROOT, load_windows, q_signal, TS

def run():
    p,g=load_windows(); c=g%6; rows=[]
    for j in range(100):
        a,b=j*5000,(j+1)*5000; x=np.linspace(math.log(float(p[a])),math.log(float(p[b])),129)
        q=np.array([q_signal(u,TS[:n]) for u in x for n in (12,24,36)]).reshape(129,3)
        rows.append({'window':j+1,'family_frequencies':{str(k):float(np.mean(c[a:b]==k)) for k in (0,2,4)},'q_rms':np.sqrt(np.mean(q*q,axis=0)).tolist(),'q_mean':np.mean(q,axis=0).tolist(),'q_sign_changes':np.sum(q[:-1]*q[1:]<0,axis=0).tolist()})
    fam=np.array([[r['family_frequencies'][str(k)] for k in (0,2,4)] for r in rows]); rms=np.array([r['q_rms'] for r in rows])
    corr=np.corrcoef(np.column_stack((fam,rms)).T)[:3,3:].tolist()
    out={'experiment':'E368','rows':rows,'family_to_signal_correlation':corr,'interpretation':'descriptive alignment only; no causal or out-of-sample law is established','status':'no independent arithmetic spectral constraint found'}
    (ROOT/'e368_results.json').write_text(json.dumps(out,indent=2)+'\n'); return out
if __name__=='__main__': print(json.dumps({'rows':len(run()['rows'])}))
