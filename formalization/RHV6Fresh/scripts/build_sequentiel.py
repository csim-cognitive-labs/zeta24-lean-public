#!/usr/bin/env python3
"""Compile une cible Lake un module à la fois (mémoire minimale), dans l'ordre des dépendances.

Usage, depuis la racine du paquet : python3 scripts/build_sequentiel.py <Module.Cible>
Les modules déjà compilés (olean présent) sont sautés ; la dernière étape `lake build <cible>`
reste l'autorité (elle recompile tout module périmé).
"""
import json
import os
import re
import subprocess
import sys
import time


def package_dirs():
    dirs = ["."]
    with open("lake-manifest.json") as f:
        for p in json.load(f)["packages"]:
            if p.get("type") == "path":
                dirs.append(p["dir"])
    return dirs


def locate(module, dirs):
    rel = module.replace(".", "/") + ".lean"
    for d in dirs:
        if os.path.exists(os.path.join(d, rel)):
            return d
    return None


def topological(target, dirs):
    order, seen = [], set()
    stack = [(target, False)]
    while stack:
        module, done = stack.pop()
        if done:
            order.append(module)
            continue
        if module in seen:
            continue
        d = locate(module, dirs)
        if d is None:
            continue
        seen.add(module)
        stack.append((module, True))
        with open(os.path.join(d, module.replace(".", "/") + ".lean")) as f:
            imports = re.findall(r"^(?:public )?import\s+(\S+)", f.read(), re.M)
        stack.extend((i, False) for i in reversed(imports))
    return order


def is_built(module, dirs):
    d = locate(module, dirs)
    rel = module.replace(".", "/") + ".olean"
    return any(os.path.exists(os.path.join(d, ".lake/build", sub, rel)) for sub in ("lib/lean", "lib"))


def main():
    target = sys.argv[1]
    dirs = package_dirs()
    todo = [m for m in topological(target, dirs) if m != target and not is_built(m, dirs)]
    print(f"paquets {dirs}\nmodules sans olean avant la cible : {len(todo)}", flush=True)
    for i, module in enumerate(todo, 1):
        if is_built(module, dirs):
            continue
        t = time.time()
        r = subprocess.run(["lake", "build", module])
        print(f"== {i}/{len(todo)} {module} EXIT={r.returncode} {time.time() - t:.0f}s", flush=True)
        if r.returncode != 0:
            sys.exit(r.returncode)
    r = subprocess.run(["lake", "build", target])
    print(f"== cible {target} EXIT={r.returncode}", flush=True)
    sys.exit(r.returncode)


if __name__ == "__main__":
    main()
