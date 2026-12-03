#!/usr/bin/env python3
"""audit_axioms.py -- agent A, GEM-2A: reads reports/logs/A_<Module>.log and checks each certified
module: exit code 0, no `error`, no `sorry`, and every `#print axioms` result within the accepted
logical foundations (propext, Classical.choice, Quot.sound). Writes reports/scripts/axioms.tsv
(full name, axioms) and prints a summary."""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LOGS = os.path.join(ROOT, 'reports', 'logs')
ACCEPTED = {'propext', 'Classical.choice', 'Quot.sound'}
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from add_print_axioms import CERTIFIED  # noqa: E402  (re-running it rewrites the blocks: harmless)

rows = []
bad = []
for mod in CERTIFIED:
    path = os.path.join(LOGS, f'A_{mod}.log')
    if not os.path.exists(path):
        bad.append((mod, 'no log')); continue
    text = open(path, encoding='utf-8', errors='replace').read()
    if 'exit=0' not in text:
        bad.append((mod, 'exit code not 0'))
    if re.search(r'error', text):
        bad.append((mod, 'error in log'))
    if 'sorry' in text:
        bad.append((mod, 'sorry in log'))
    # names may end in a prime (Lean prints 'foo''), so match up to the last quote before the phrase
    for m in re.finditer(r"(?m)^'(.+)' depends on axioms: \[([^\]]*)\]", text):
        ax = [a.strip() for a in m.group(2).split(',') if a.strip()]
        rows.append((mod, m.group(1), ax))
        if not set(ax) <= ACCEPTED:
            bad.append((mod, f'{m.group(1)} uses {ax}'))
    for m in re.finditer(r"(?m)^'(.+)' does not depend on any axioms", text):
        rows.append((mod, m.group(1), []))
with open(os.path.join(ROOT, 'reports', 'scripts', 'axioms.tsv'), 'w', encoding='utf-8', newline='\n') as fh:
    for mod, name, ax in rows:
        fh.write(f'{mod}\t{name}\t{", ".join(ax) if ax else "(none)"}\n')
print('theorems audited:', len(rows))
print('problems:', bad if bad else 'none')
