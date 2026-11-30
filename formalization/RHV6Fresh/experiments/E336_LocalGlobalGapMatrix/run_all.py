"""E336 - execution complete : matrix (P1, P2), local_reconstruction (P3), rigidity (P4), validate (P6, journal)."""
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
LOG = os.path.join(HERE, "results", "run_all.log")
assert os.path.exists(os.path.join(HERE, "results", "criteres_predeclares.json")), "criteres predeclares absents"
t0 = time.time()
with open(LOG, "w") as f:
    for s in ["matrix.py", "local_reconstruction.py", "rigidity.py", "validate.py"]:
        f.write(f"===== {s} =====\n")
        f.flush()
        t = time.time()
        p = subprocess.run([sys.executable, os.path.join(HERE, s)], cwd=HERE, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
        f.write(p.stdout)
        f.write(f"----- {s} : code {p.returncode}, {time.time() - t:.1f} s\n")
        f.flush()
        print(p.stdout, end="")
        print(f"----- {s} : code {p.returncode}, {time.time() - t:.1f} s", flush=True)
        if p.returncode != 0:
            sys.exit(p.returncode)
    f.write(f"===== total {time.time() - t0:.1f} s =====\n")
print(f"===== total {time.time() - t0:.1f} s =====")
