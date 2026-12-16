import json, math, statistics
from collections import Counter, defaultdict

# Segmented sieve, odd numbers only.

def base_primes(limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[0:2] = b'\x00\x00'
    for i in range(2, int(limit**0.5) + 1):
        if sieve[i]:
            step = i
            start = i * i
            sieve[start:limit+1:step] = b'\x00' * ((limit - start)//step + 1)
    return [i for i, v in enumerate(sieve) if v]

def segmented_primes(low, high):
    # primes p with low <= p < high, low odd/even handled
    if low < 3:
        low = 3
    if low % 2 == 0:
        low += 1
    size = (high - low + 1)//2
    is_prime = bytearray(b'\x01') * size
    for p in base_primes(int(high**0.5) + 1):
        if p == 2:
            continue
        start = max(p*p, ((low + p - 1)//p)*p)
        if start % 2 == 0:
            start += p
        idx = (start - low)//2
        if idx < size:
            is_prime[idx:size:p] = b'\x00' * ((size - 1 - idx)//p + 1)
    return [low + 2*i for i, v in enumerate(is_prime) if v]

def mean(xs): return sum(xs)/len(xs) if xs else None
def median(xs): return statistics.median(xs) if xs else None

def analyze(low, width):
    high = low + width
    primes = segmented_primes(low, high)
    states = [p % 6 for p in primes]  # 1 or 5 for p>3
    gaps = [primes[i+1]-primes[i] for i in range(len(primes)-1)]
    trans = [(states[i], states[i+1]) for i in range(len(states)-1)]
    counts = Counter(trans)
    from_counts = Counter(a for a,b in trans)
    matrix = {f"{a}->{b}": counts[(a,b)]/from_counts[a] for a in (1,5) for b in (1,5)}
    shares = {f"{a}->{b}": counts[(a,b)]/len(trans) for a in (1,5) for b in (1,5)}
    gap_by = {}
    address = (low+high)/2
    logaddr = math.log(address)
    for a in (1,5):
        for b in (1,5):
            gs=[g for g,t in zip(gaps,trans) if t==(a,b)]
            gap_by[f"{a}->{b}"]={
                "count":len(gs),"mean_gap":mean(gs),"median_gap":median(gs),
                "mean_gap_over_log_address":mean(gs)/logaddr,
                "median_gap_over_log_address":median(gs)/logaddr,
            }
    # Complete runs: exclude first and last clipped runs.
    runs=[]
    start=0
    for i in range(1,len(states)+1):
        if i==len(states) or states[i]!=states[start]:
            runs.append((states[start],start,i-1)) # inclusive prime indices
            start=i
    complete=runs[1:-1] if len(runs)>2 else []
    dwell={}
    for state in (1,5):
        rs=[r for r in complete if r[0]==state]
        lengths=[e-s+1 for _,s,e in rs]  # primes in state
        # residence time: first prime of run to first prime of next run
        times=[primes[e+1]-primes[s] for _,s,e in rs]
        dwell[str(state)]={
            "complete_runs":len(rs),
            "mean_run_primes":mean(lengths),
            "median_run_primes":median(lengths),
            "max_run_primes":max(lengths) if lengths else None,
            "prob_run_at_least_2":mean([x>=2 for x in lengths]),
            "prob_run_at_least_3":mean([x>=3 for x in lengths]),
            "prob_run_at_least_5":mean([x>=5 for x in lengths]),
            "mean_residence_time":mean(times),
            "median_residence_time":median(times),
            "mean_residence_over_log_address":mean(times)/logaddr,
        }
    # Hazard: after k consecutive primes in same state, probability next switches.
    hazard={}
    for k in range(1,9):
        denom=0; switch=0
        runlen=1
        for i in range(1,len(states)):
            if runlen==k:
                denom+=1
                if states[i]!=states[i-1]: switch+=1
            runlen = runlen+1 if states[i]==states[i-1] else 1
        hazard[str(k)]={"denominator":denom,"switch_probability":switch/denom if denom else None}
    # Gap after a switch vs after a stay, and gap leading to switch vs stay.
    def gap_stats(mask):
        gs=[g for g,m in zip(gaps,mask) if m]
        return {"count":len(gs),"mean_gap_over_log_address":mean(gs)/logaddr,"median_gap_over_log_address":median(gs)/logaddr}
    switch=[a!=b for a,b in trans]
    return {
        "low":low,"high_exclusive":high,"width":width,"address_midpoint":address,
        "log_address":logaddr,"prime_count":len(primes),
        "state_share":{"1":states.count(1)/len(states),"5":states.count(5)/len(states)},
        "transition_counts":{f"{a}->{b}":counts[(a,b)] for a in (1,5) for b in (1,5)},
        "transition_shares":shares,
        "transition_matrix_conditional":matrix,
        "switch_probability":mean(switch),
        "stay_probability":1-mean(switch),
        "gap_by_transition":gap_by,
        "gap_leading_to_switch":gap_stats(switch),
        "gap_leading_to_stay":gap_stats([not x for x in switch]),
        "dwell_by_state":dwell,
        "switch_hazard_by_run_age":hazard,
        "mean_gap":mean(gaps),"mean_gap_over_log_address":mean(gaps)/logaddr,
    }

intervals=[(10**6,2_000_000),(10**8,2_000_000),(10**10,2_000_000),(10**12,2_000_000),(10**14,2_000_000)]
results=[]
for low,width in intervals:
    print('interval',low,flush=True)
    r=analyze(low,width)
    results.append(r)
    print(json.dumps({k:r[k] for k in ['low','prime_count','switch_probability','transition_matrix_conditional','dwell_by_state']},indent=2))
with open('prime_grammar_dwell_results.json','w') as f:
    json.dump(results,f,indent=2)
