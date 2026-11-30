#!/usr/bin/env python3
"""Generate the 2000 positive zeta-zero ordinates used by E037/10BJ."""
from pathlib import Path
import mpmath as mp

mp.mp.dps = 30
out = Path(__file__).with_name("heights_2000.txt")
vals = [float(mp.im(mp.zetazero(i))) for i in range(1, 2001)]
out.write_text("\n".join(f"{x:.17g}" for x in vals) + "\n", encoding="utf-8")
print(out)
print(vals[0], vals[999], vals[1999])
