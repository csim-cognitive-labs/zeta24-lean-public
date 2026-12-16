"""TowerRoom countermodel control. Local, no push, no RH claim.
Contact model in u=log x (displacement doc): c_k(beta,T)=a(beta,T)+k*pi/T,
a(beta,T)=(pi/2+atan2(T,beta))/T. Gap pi/T is beta-independent;
da/dbeta=-1/(beta^2+T^2), so OFF displacement is Theta(delta/T^2).
"""
import json, math, os
def a(beta,T): return (math.pi/2+math.atan2(T,beta))/T
rows=[]
for T in [14.1347251417,21.0220396388,25.0108575801,50.0,100.0]:
    W=a(0.0,T)-a(1.0,T)
    row={"T":T,"gap_pi_over_T":math.pi/T,"strip_width_W":W,"W_over_gap":W*T/math.pi,"deltas":{}}
    for d in [0.01,0.05,0.1,0.2]:
        lo=a(0.5-d,T)-a(0.5,T); hi=a(0.5,T)-a(0.5+d,T)
        assert lo>0 and hi>0  # straddle / double obstruction
        assert lo<=d/T**2+1e-15 and hi<=d/T**2+1e-15  # displacement bound
        row["deltas"][str(d)]={"disp_low":lo,"disp_high":hi,"pair_split":lo+hi,
            "split_over_gap":(lo+hi)*T/math.pi,"bound_delta_over_T2":d/T**2}
    rows.append(row)
# slack s around ON slot admits delta up to ~s*(T^2+1/4); s>=W admits whole strip
slack=[]
for T in [14.1347251417,50.0]:
    for s in [1e-2,1e-3,1e-4]:
        phi=math.atan2(T,0.5)-s*T
        beta=T/math.tan(phi) if phi>0 else float("inf")
        slack.append({"T":T,"slack":s,"max_delta_high_exact":beta-0.5,
                      "approx_s_T2":s*(T*T+0.25),"whole_strip_fits":s>=a(0.0,T)-a(1.0,T)})
out={"model":"c_k=a(beta,T)+k*pi/T, a=(pi/2+atan2(T,beta))/T","rows":rows,"slack":slack}
p=os.path.join(os.path.dirname(os.path.abspath(__file__)),"results.json")
json.dump(out,open(p,"w"),indent=1)
for r in rows: print(r["T"],"gap",round(r["gap_pi_over_T"],6),"W",round(r["strip_width_W"],6),
                     "split/gap d=0.1",round(r["deltas"]["0.1"]["split_over_gap"],6))
print(slack)
