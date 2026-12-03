"""Agent B: merge the development file Gemini/B/ABdev.lean into Gemini/B/OverlapCurved.lean.

The body of ABdev (between its `open WaveCore` line and its `end GUT.OverlapCurved`) is inserted
before OverlapCurved's `end GUT.OverlapCurved`; the `#print axioms` lines for every new theorem are
appended. Plain text handling only (no shell quoting).
"""
import re
import sys
from pathlib import Path

B = Path(r"Gemini\B")
src = sys.argv[1] if len(sys.argv) > 1 else "ABdev.lean"
oc = (B / "OverlapCurved.lean").read_text(encoding="utf-8")
dev = (B / src).read_text(encoding="utf-8")

start = dev.index("open WaveCore\n") + len("open WaveCore\n")
stop = dev.rindex("end GUT.OverlapCurved")
body = dev[start:stop].rstrip() + "\n\n"

marker = "end GUT.OverlapCurved\n"
i = oc.index(marker)
new = oc[:i] + body + oc[i:]
names = re.findall(r"^theorem ([^\s(:{]+)", body, re.M)
new = new.rstrip() + "\n" + "".join(f"#print axioms GUT.OverlapCurved.{n}\n" for n in names)
(B / "OverlapCurved.lean").write_text(new, encoding="utf-8")
print("merged theorems:", len(names), names)
