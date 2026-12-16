#!/usr/bin/env python3
"""Write FROZEN.sha256: the SHA-256 of every frozen file (decision L5), sorted by path. Run before
opening a freeze pull request; scripts/protect.py checks the manifest against the files."""
import hashlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from protect import ROOT, frozen_files  # noqa: E402

lines = [f"{hashlib.sha256((ROOT / f).read_bytes()).hexdigest()}  {f}" for f in frozen_files()]
(ROOT / "FROZEN.sha256").write_text("\n".join(lines) + "\n")
print(f"manifest: {len(lines)} files")
