#!/usr/bin/env python3
"""Contrôle secondaire à 2500 et 10000 écarts, sans remplacer E358 à 5000."""
import json
from pathlib import Path
import numpy as np
from e358_complete_patterns import primes_for_gaps
R=Path(__file__).resolve().parent; total=500000
p=np.asarray(primes_for_gaps(total+2),dtype=np.int64)[2:]; c=np.diff(p)%6
out=[]
for size in (2500,5000,10000):
    n=total//size; rows=[]
    for i in range(n):
        x=c[i*size:(i+1)*size]
        rows.append({'window':i+1,'size':size,'families':{str(k):int((x==k).sum()) for k in (0,2,4)}})
    out.append({'size':size,'windows':n,'rows':rows,
                'mean_family_frequency':{str(k):float(np.mean([r['families'][str(k)]/size for r in rows])) for k in (0,2,4)}})
(R/'e358_scale_controls.json').write_text(json.dumps({'experiment':'secondary scale control','scales':out},separators=(',',':'))+'\n')
print(json.dumps({'scales':[2500,5000,10000]}))
