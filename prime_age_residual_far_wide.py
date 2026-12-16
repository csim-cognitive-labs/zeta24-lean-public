import json, math, numpy as np
exec(open('prime_grammar_age_prediction.py').read().split('def analyze')[0])

def stratified(states,ages,gaps,logaddr):
    cur=states[1:-1]; prev=states[:-2]; nxt=states[2:]; age=ages[1:-1]
    prev_gap=gaps[:-1]/logaddr; switch=(cur!=nxt).astype(float)
    prev_type=(prev==5).astype(int)*2+(cur==5).astype(int)
    gap_bucket=np.digitize(prev_gap,[0.25,0.5,0.75,1.0,1.5])
    m=age>=2; wdiff=wtot=var=0.0; strata={}
    for pt in [0,3]:
        for gb in range(6):
            s=m&(prev_type==pt)&(gap_bucket==gb); a=s&(age==2); b=s&(age>=3)
            if a.sum()>20 and b.sum()>20:
                d=float(switch[b].mean()-switch[a].mean()); w=int(s.sum())
                strata[f'{pt}_{gb}']={'n':w,'n_age2':int(a.sum()),'n_age_ge3':int(b.sum()),'hazard_age2':float(switch[a].mean()),'hazard_age_ge3':float(switch[b].mean()),'diff':d}
                wdiff+=w*d; wtot+=w
                var+=(w**2)*(switch[a].mean()*(1-switch[a].mean())/a.sum()+switch[b].mean()*(1-switch[b].mean())/b.sum())
    diff=wdiff/wtot; se=math.sqrt(var)/wtot
    # chronological one-parameter offset on age>=2 subset
    cat=prev_type*6+gap_bucket; idx=np.where(m)[0]; tr,te=idx[:len(idx)//2],idx[len(idx)//2:]
    base={c:switch[tr[cat[tr]==c]].mean() for c in np.unique(cat[tr])}
    wd=wt=0.0
    for c in np.unique(cat[tr]):
        a=tr[(cat[tr]==c)&(age[tr]==2)]; b=tr[(cat[tr]==c)&(age[tr]>=3)]
        if len(a)>20 and len(b)>20:
            w=len(a)+len(b); wd+=w*(switch[b].mean()-switch[a].mean()); wt+=w
    delta=wd/wt; share=(age[tr]>=3).mean()
    p_base=np.clip(np.array([base.get(c,switch[tr].mean()) for c in cat[te]]),1e-9,1-1e-9)
    p_age=np.clip(p_base+delta*((age[te]>=3)-share),1e-9,1-1e-9)
    def ll(y,p): return float(-np.mean(y*np.log(p)+(1-y)*np.log(1-p)))
    return {
        'n_age2':int((age==2).sum()),'n_age_ge3':int((age>=3).sum()),
        'hazard_age2':float(switch[age==2].mean()),'hazard_age_ge3':float(switch[age>=3].mean()),
        'crude_diff':float(switch[age>=3].mean()-switch[age==2].mean()),
        'stratified_diff':float(diff),'stratified_se':float(se),
        'stratified_ci95':[float(diff-1.96*se),float(diff+1.96*se)],
        'z':float(diff/se),'strata':strata,
        'chronological_offset':{'delta_train':float(delta),'logloss_base':ll(switch[te],p_base),'logloss_age_offset':ll(switch[te],p_age),'logloss_gain':ll(switch[te],p_base)-ll(switch[te],p_age)}
    }

def analyze_window(low,width):
    primes=segmented_primes(low,low+width); states=(primes%6).astype(int); ages=run_ages(states); gaps=np.diff(primes).astype(float)
    logaddr=math.log(low+width/2)
    out={'low':low,'width':width,'prime_count':int(len(primes)),'log_address':logaddr,'residual':stratified(states,ages,gaps,logaddr),'subwindows':[]}
    # five equal subwindows by prime index, recompute ages inside each slice to avoid boundary carry
    edges=np.linspace(0,len(primes),6).astype(int)
    for i in range(5):
        p=primes[edges[i]:edges[i+1]]; st=(p%6).astype(int); ag=run_ages(st); gp=np.diff(p).astype(float)
        r=stratified(st,ag,gp,math.log(float(p[len(p)//2])))
        out['subwindows'].append({'index':i,'prime_count':int(len(p)),'stratified_diff':r['stratified_diff'],'stratified_se':r['stratified_se'],'ci95':r['stratified_ci95']})
    return out

results=[]
for low,width in [(10**12,50_000_000),(10**14,50_000_000)]:
    print('window',low,width,flush=True)
    r=analyze_window(low,width); results.append(r)
    print(json.dumps({k:r[k] for k in ['low','width','prime_count','residual','subwindows']},indent=2)[:4000],flush=True)
json.dump(results,open('prime_age_residual_far_wide_results.json','w'),indent=2)
