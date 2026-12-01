#!/usr/bin/env python3
"""Prépare le paquet H4 : copie la fermeture d'imports de modules cibles et installe les dépendances.

Usage : python3 prepare.py RHV6Fresh.Terminal.X [...]
Un fichier déjà copié n'est jamais écrasé (il peut porter des corrections de portage).
"""
import json
import os
import re
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCES = [os.path.join(HERE, "../RHV6Fresh"), os.path.join(HERE, "../rhv3_lean")]
EXTERNAL = os.environ.get("GRH_COMPACT", "/home/user/external/grh-lean/grh-compact")

# Modules remplacés lors du portage (les importeurs corrigés ne les importent plus).
DROPPED = {"RHV3Lean.Objects.PerronPort.Tactic.AdditiveCombination"}


def source_of(module):
    rel = module.replace(".", "/") + ".lean"
    for root in SOURCES:
        if os.path.exists(os.path.join(root, rel)):
            return os.path.join(root, rel), rel
    return None, rel


def copy_closure(targets):
    stack, seen, new = list(targets), set(), 0
    while stack:
        module = stack.pop()
        if module in seen or module in DROPPED or not module.startswith(("RHV6Fresh", "RHV3Lean")):
            continue
        seen.add(module)
        src, rel = source_of(module)
        if src is None:
            sys.exit(f"module introuvable : {module}")
        dst = os.path.join(HERE, rel)
        if not os.path.exists(dst):
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            shutil.copy(src, dst)
            new += 1
        with open(dst) as f:
            stack += re.findall(r"^(?:public )?import\s+(\S+)", f.read(), re.M)
    print(f"fermeture : {len(seen)} modules, {new} copiés")


def install_manifest():
    with open(os.path.join(EXTERNAL, "lake-manifest.json")) as f:
        manifest = json.load(f)
    for p in manifest["packages"]:
        p["inherited"] = True
    manifest["packages"].insert(0, {"type": "path", "scope": "", "name": "GRH", "dir": EXTERNAL, "inherited": False,
                                    "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json"})
    manifest["name"] = "RHClosure"
    with open(os.path.join(HERE, "lake-manifest.json"), "w") as f:
        json.dump(manifest, f, indent=1)
    os.makedirs(os.path.join(HERE, ".lake"), exist_ok=True)
    link = os.path.join(HERE, ".lake/packages")
    if not os.path.exists(link):
        os.symlink(os.path.join(EXTERNAL, ".lake/packages"), link)


if __name__ == "__main__":
    install_manifest()
    copy_closure(sys.argv[1:])
