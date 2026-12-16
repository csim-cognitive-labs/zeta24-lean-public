import json, math
tot=0.21494417879998517; meas=0.21079927085245392; share1=0.2164017589975602
first=tot*math.sqrt(share1); others=tot*math.sqrt(1-share1)
out={"identified_rms":tot,"measured_rms":meas,"gap":tot-meas,"first_var_share":share1,
"first_rms":first,"others_rms":others,"others_over_first_rms":others/first,
"measured_over_identified":meas/tot,"measured_over_others":meas/others,
"sum_amplitudes_others200_over_first":3.2078230252337687,
"max_other_amplitude_over_first":0.45239991929160356,
"guaranteed_horizon_tower2_x":2.2091838920500897}
json.dump(out,open("results.json","w"),indent=1); print(out)
