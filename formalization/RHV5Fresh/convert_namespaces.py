#!/usr/bin/env python3
"""Convert RHV4Lean namespaces to RHV5Fresh"""

import os
import re

rhv5_path = "RHV5Fresh"

for root, dirs, files in os.walk(rhv5_path):
    for fname in files:
        if fname.endswith(".lean"):
            fpath = os.path.join(root, fname)
            with open(fpath) as f:
                content = f.read()
            
            # Replace namespace RHV4Lean with namespace RHV5Fresh
            # But be careful not to replace RHV4Lean in imports or open statements
            
            # Replace "namespace RHV4Lean"
            content = content.replace("namespace RHV4Lean", "namespace RHV5Fresh")
            
            # Replace "end RHV4Lean" (if any)
            content = content.replace("end RHV4Lean", "end RHV5Fresh")
            
            with open(fpath, "w") as f:
                f.write(content)
            
            print(f"✓ {fpath}")

print("\n✓ Namespace conversion complete")

