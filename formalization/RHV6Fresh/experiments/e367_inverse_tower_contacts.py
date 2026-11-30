#!/usr/bin/env python3
"""E367: direct contact inversion and explicit independent-data failure audit."""
import json, math
from e364_fixed_spectral_windows import ROOT, TS, contact

def run():
    direct=[]
    for t in TS[:36]:
        beta=.5; cm,cp=contact(beta,t,0),contact(beta,t,1)
        tr=math.pi/math.log(cp/cm); br=tr/math.tan(tr*math.log(cm))
        direct.append({'T':float(t),'beta':beta,'k':0,'Cminus':cm,'Cplus':cp,'T_recovered':tr,'beta_recovered':br,'T_error':tr-t,'beta_error':br-beta})
    out={'experiment':'E367','direct_control':direct,'independent_from_primes':{'contacts_constructed':False,'reason':'the canonical Lean grammar supplies gap classes/transitions, but no theorem maps finite prime events to authentic tower contacts','identifiability':'finite arithmetic data do not determine a unique (beta,T) contact constellation without an additional spectral model','status':'open; direct inversion is algebraic self-reconstruction only'},'branch_audit':'k is an integer stage; tangent inversion requires authentic consecutive contacts and correct branch'}
    (ROOT/'e367_results.json').write_text(json.dumps(out,indent=2)+'\n'); return out
if __name__=='__main__': print(json.dumps({'direct_controls':len(run()['direct_control'])}))
