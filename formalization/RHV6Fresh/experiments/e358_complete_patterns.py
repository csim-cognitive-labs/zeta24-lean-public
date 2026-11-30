#!/usr/bin/env python3
"""E358: reconstruction complète, reproductible, de la grammaire observée.

La couche canonique est celle de Grammar/Mod6Rigidity: états des premiers modulo 6,
classes d'écart 0/2/4 et transitions. Les mots et méta-mots sont des représentations
expérimentales explicitement étiquetées, pas de nouvelles définitions Lean.
"""
from __future__ import annotations
import base64, json, math, os, struct
from collections import Counter, defaultdict
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent
WINDOW = 5000
N = min(int(os.environ.get("E358_WINDOWS", "100")), 100)
GAPS = WINDOW * N

def primes_for_gaps(n):
    limit = max(100, int(n * (math.log(n + 10) + math.log(math.log(n + 10))) + 100))
    while True:
        s = bytearray(b"\x01") * (limit + 1); s[:2] = b"\0\0"
        for p in range(2, int(limit ** .5) + 1):
            if s[p]: s[p*p:limit+1:p] = b"\0" * (((limit-p*p)//p)+1)
        ps = [i for i, x in enumerate(s) if x]
        if len(ps) >= n + 2: return ps[:n+2]
        limit *= 2

def encode_positions(xs):
    """Compact unsigned-varint delta encoding, still exactly reversible."""
    out = bytearray(); prev = 0
    for x in xs:
        v = int(x) - prev; prev = int(x)
        while v >= 128: out.append((v & 127) | 128); v >>= 7
        out.append(v)
    return base64.b64encode(out).decode()

def all_words(seq, length, blob):
    d = defaultdict(list); a = [int(x) for x in seq]
    for i in range(len(a)-length+1): d[tuple(a[i:i+length])].append(i)
    result = {}
    for w, pos in d.items():
        raw=base64.b64decode(encode_positions(pos)); off=blob.tell(); blob.write(raw)
        # [count, first, last, byte offset, byte length].  Predecessors,
        # successors and extensions are exactly derivable from the stored word,
        # its decoded positions and the canonical class sequence; omitting them
        # keeps the committed JSON below the repository's 50 MB policy.
        result[','.join(map(str,w))] = [len(pos), pos[0], pos[-1], off, len(raw)]
    return result

def meta_graph(seq):
    a = [int(x) for x in seq]; out = Counter(); edges = Counter()
    for i in range(len(a)-2): edges[(a[i],a[i+1])] += 1
    for i in range(len(a)-3): out[(a[i],a[i+1],a[i+2])] += 1
    repeated = Counter()
    for l in range(2, 7):
        for i in range(len(a)-2*l+1):
            u=tuple(a[i:i+l])
            if u == tuple(a[i+l:i+2*l]): repeated[','.join(map(str,u))+'|'+','.join(map(str,u))] += 1
    return {"compositions_2": {f"{a}>{b}": n for (a,b),n in edges.items()},
            "compositions_3": {f"{a}>{b}>{c}": n for (a,b,c),n in out.items()},
            "repeated_words": dict(repeated)}

def window(seq, states, j, blob):
    a,b=j*WINDOW,(j+1)*WINDOW; x=seq[a:b]
    patterns={str(l):all_words(x,l,blob) for l in range(2,13)}
    trans=Counter((int(states[i]),int(states[i+1])) for i in range(a,b))
    return {"window":j+1,"gap_start":a,"gap_end":b,
            "families":{str(k):int(sum(v==k for v in x)) for k in (0,2,4)},
            "patterns":patterns,"meta_patterns":meta_graph(x),
            "transitions":{f"{u}{v}":n for (u,v),n in trans.items()},
            "boundary_context":{"left12":[int(z) for z in seq[max(0,a-12):a]],
                                  "right12":[int(z) for z in seq[b:b+12]]},
            "return_state":bool(states[a]==states[b])}

def run():
    p=np.asarray(primes_for_gaps(GAPS+2),dtype=np.int64); p=p[2:]
    gaps=np.diff(p)[:GAPS]; states=(p%6==1).astype(np.int8); classes=gaps%6
    blob=open(ROOT/"e358_positions.dat","wb")
    rows=[window(classes,states,j,blob) for j in range(N)]
    blob.close()
    out={"experiment":"E358","window_length_gaps":WINDOW,"windows":rows,
         "actual_gaps":GAPS,"prime_start":int(p[0]),"prime_end":int(p[GAPS]),
         "canonical_source":"RHV6Fresh/Grammar/Mod6Rigidity.lean",
         "experimental_layers":"class words, compositions and meta-patterns; no universal claim",
         "positions_encoding":"unsigned-varint deltas in e358_positions.dat; each record gives offset and byte length",
         "derived_fields":"predecessors, successors and extensions are reproducibly derived from word plus decoded positions",
         "raw_gap_histogram":{str(k):int(v) for k,v in Counter(map(int,gaps)).items()},
         "status":"finite exhaustive reconstruction; absence is not prohibition"}
    (ROOT/"e358_results.json").write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(json.dumps({"windows":N,"gaps":GAPS,"patterns":sum(len(r['patterns'][str(l)]) for r in rows for l in range(2,13))}))
    return out
if __name__ == '__main__': run()
