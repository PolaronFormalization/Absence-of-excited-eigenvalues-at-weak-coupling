#!/usr/bin/env python3
"""Regenerate the paper umbrella without changing the frozen library."""
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def update() -> None:
    paths = sorted((ROOT / "WeakCoupling").rglob("*.lean"))
    if not paths:
        raise SystemExit("No mathematical sources in WeakCoupling")
    imports = ["public import " + ".".join(p.relative_to(ROOT).with_suffix("").parts)
               for p in paths]
    source = "module\n\n" + "\n".join(imports)
    source += "\n\n/-!\n# Absence of excited states at weak coupling\n\n"
    source += "Paper-specific analysis of the Fröhlich fibers: sector reductions,\n"
    source += "compressed resolvents, pull-through identities, kernel estimates,\n"
    source += "and the spectral theorem at weak coupling.\n-/\n"
    (ROOT / "WeakCoupling.lean").write_text(source, encoding="utf-8")
    print(f"Updated WeakCoupling.lean with {len(paths)} paper modules.")


if __name__ == "__main__":
    update()
