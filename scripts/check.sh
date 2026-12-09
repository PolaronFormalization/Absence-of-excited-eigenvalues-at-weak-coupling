#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

python3 scripts/check_sources.py
command -v lake >/dev/null || {
  echo "Lake is required; build and axiom checks not run." >&2
  exit 1
}

# Build every source module, including a module not yet in an umbrella.
# Python propagates a failed build or audit; no parsing of human output is used.
python3 - <<'PY'
from pathlib import Path
import os
import subprocess

if not Path("verification/Main.lean").is_file():
    raise SystemExit("The explicit main-theorem verification file is missing")
modules = ["MathPhys", "Froehlich", "WeakCoupling"]
for root in (Path("MathPhys"), Path("Froehlich"), Path("WeakCoupling")):
    if not root.is_dir():
        raise SystemExit(f"Missing source directory: {root}")
    modules.extend(".".join(path.with_suffix("").parts)
                   for path in sorted(root.rglob("*.lean")))
subprocess.run(["lake", "--wfail", "build", *modules], check=True)
for path in sorted(Path("verification").rglob("*.lean")):
    if path.name != "Axioms.lean":
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", str(path)], check=True)
audit = ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", "--run", "verification/Axioms.lean"]
if output := os.environ.get("WEAK_COUPLING_AUDIT_OUTPUT"):
    audit.append(output)
subprocess.run(audit, check=True)
PY
