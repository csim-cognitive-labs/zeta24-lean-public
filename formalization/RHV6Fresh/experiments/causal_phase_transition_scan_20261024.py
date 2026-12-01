#!/usr/bin/env python3
"""Reproducible prime-transition and phase causal scans; stdlib only.
Usage: python causal_phase_transition_scan_20261024.py --edges 5000 --out results
"""
import argparse, csv, math, os, random
from collections import defaultdict
TS = (14.134725141734693, 21.022039638771555, 25.01085758014569)
KINDS = ("1->1", "1->5", "5->1", "5->5")

def primes_needed(edges):
    limit = max(100, int((edges + 20) * (math.log(edges + 20) + math.log(math.log(edges + 20)))) * 2)
    while True:
        a = bytearray(b"\x01") * (limit + 1)
        a[0:2] = b"\x00\x00"
        for p in range(2, math.isqrt(limit) + 1):
            if a[p]:
                a[p*p:limit+1:p] = b"\x00" * ((limit-p*p)//p+1)
        ps = [i for i in range(5, limit+1) if a[i]]
        if len(ps) > edges:
            return ps[:edges+1]
        limit *= 2

def calc(ps):
    rows=[]; sums={k:0 for k in KINDS}; counts={k:0 for k in KINDS}
    phases={t:defaultdict(float) for t in TS}
    cells={k:0 for k in KINDS}
    for i,(p,q) in enumerate(zip(ps,ps[1:]),1):
        k=f"{p%6}->{q%6}"; g=q-p
        assert k in KINDS
        sums[k]+=g;counts[k]+=1
        cells[k]+=(g-({"1->5":4,"5->1":2}.get(k,0)))//6
        for t in TS: phases[t][k]+=t*math.log(q/p)
        row=dict(n=i,p=p,q=q,transition=k,gap=g,
                 cross_count=counts["1->5"]-counts["5->1"],
                 cross_gap=sums["1->5"]-sums["5->1"],
                 cross_cell=cells["1->5"]-cells["5->1"],
                 maint_gap=sums["1->1"]-sums["5->5"],
                 group_gap=sums["1->1"]+sums["5->5"]-sums["1->5"]-sums["5->1"],
                 total=q-ps[0])
        for t in TS:
            key="z"+str(TS.index(t)+1)
            row[key+"_phase_total"]=t*math.log(q/ps[0])
            row[key+"_phase_cross"]=phases[t]["1->5"]-phases[t]["5->1"]
            row[key+"_phase_cross_ratio"]=row[key+"_phase_cross"]/row[key+"_phase_total"]
        rows.append(row)
    return rows,sums,counts,cells

def scenarios(rows, horizons=(25,50,100,250,500)):
    # Causal caution: scores are descriptive, not spectral invariants.
    def score(r):
        x=max(r["total"],1)
        # cross residual modulo 6 subtracts forced +2 per 1->5 crossing
        cross=r["cross_gap"]-2*((r["n"]+r["cross_count"])//2) # not the true count: only used below if provided
        return abs(r["maint_gap"])/x+abs(r["group_gap"])/x+abs(r["cross_cell"])*6/x
    out=[]
    for h in horizons:
        for start in range(1,len(rows)-h+1):
            a,b=rows[start-1],rows[start+h-1]
            out.append(dict(start=start,end=start+h,horizon=h,p_start=a["q"],p_end=b["q"],
                            score_start=score(a),score_end=score(b),
                            improvement=score(a)-score(b),
                            absolute_cross_cell_change=b["cross_cell"]-a["cross_cell"]))
    return out

def controls(ps, repetitions=100, seed=20261024):
    # Null model: permute observed gap magnitudes within each transition class.
    # This preserves transition sequence and modulo-6 congruences, but generally
    # destroys primality/true consecutivity. It is NOT a random-prime model.
    rng=random.Random(seed)
    trans=[f"{p%6}->{q%6}" for p,q in zip(ps,ps[1:])]
    bins=defaultdict(list)
    for (p,q),k in zip(zip(ps,ps[1:]),trans): bins[k].append(q-p)
    out=[]
    for rep in range(repetitions):
        pool={k:v[:] for k,v in bins.items()}
        for v in pool.values(): rng.shuffle(v)
        loc={k:0 for k in pool}; p=ps[0]; fake=[p]
        for k in trans:
            g=pool[k][loc[k]];loc[k]+=1;p+=g;fake.append(p)
        # Residues remain consistent because each permuted gap has same mod 6.
        assert all(f"{p%6}->{q%6}"==k for (p,q),k in zip(zip(fake,fake[1:]),trans))
        rr,ss,cc,_=calc(fake)
        out.append(dict(repetition=rep,phase_cross_ratio_z1=rr[-1]["z1_phase_cross_ratio"],
                        gap_cross=rr[-1]["cross_gap"],gap_maint=rr[-1]["maint_gap"],
                        min_abs_cross_cell=min(abs(r["cross_cell"]) for r in rr[499:])))
    return out

def save(path,records):
    if not records:return
    with open(path,"w",newline="",encoding="utf-8") as f:
        w=csv.DictWriter(f,fieldnames=list(records[0]));w.writeheader();w.writerows(records)

def main():
    a=argparse.ArgumentParser();a.add_argument("--edges",type=int,default=5000)
    a.add_argument("--out",default="causal_phase_results");a.add_argument("--controls",type=int,default=100)
    opt=a.parse_args();os.makedirs(opt.out,exist_ok=True)
    ps=primes_needed(opt.edges); rows,sums,counts,cells=calc(ps)
    assert len(rows)==opt.edges and rows[-1]["total"]==ps[-1]-5
    assert counts["1->5"]-counts["5->1"] in (-1,0,1)
    if opt.edges==5000:
        assert ps[-1]==48647
        assert counts=={"1->1":994,"1->5":1490,"5->1":1490,"5->5":1026}
        assert sums=={"1->1":11046,"1->5":14522,"5->1":11800,"5->5":11274}
        assert cells["1->5"]-cells["5->1"]==-43
    save(os.path.join(opt.out,"prefixes.csv"),rows)
    save(os.path.join(opt.out,"scenarios.csv"),scenarios(rows))
    save(os.path.join(opt.out,"controls.csv"),controls(ps,opt.controls))
    print("edges",opt.edges,"first",ps[0],"last",ps[-1],"counts",counts,"sums",sums)
    print("phase Z1",rows[-1]["z1_phase_total"],"cross ratio",rows[-1]["z1_phase_cross_ratio"])
    print("All phases' cross ratios identical by algebra, not spectral evidence.")
if __name__=="__main__":main()
