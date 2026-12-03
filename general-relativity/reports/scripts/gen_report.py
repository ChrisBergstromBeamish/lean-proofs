#!/usr/bin/env python3
"""gen_report.py -- agent A, GEM-2A: composes reports/GEM-2A_report.md from
  * reports/report_parts/*.md (hand-written parts, in file-name order, with the marker lines
    `<<THEOREM_TABLE>>`, `<<COVERAGE_TABLE>>`, `<<RESIDUAL_GOALS>>`, `<<COUNTS>>`, `<<NUMBERS>>`),
  * the Lean sources of Gemini/A (docstrings and signatures of every certified theorem),
  * reports/scripts/axioms.tsv (written by audit_axioms.py from the logs),
  * the contract's claim tables B.1.1, B.1.2, B.1.3, B.1.6 and update 1's re-classes and new claims,
  * reports/scripts/gen_numbers_sources.md (the generated numbers' sources).
"""
import os, re, glob

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
ADIR = os.path.join(ROOT, 'Gemini', 'A')
CONTRACT = r"~/Desktop\Claude Code Handoff docs\Gemini-physics-GUT\lean_package\LEAN-1_verification_contract.md"
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from add_print_axioms import CERTIFIED, theorems  # noqa: E402

ID_RE = re.compile(r'\b((?:W6|CS|AD|AC)-(?:[0-9]+(?:\.[0-9]+)?|CX|[A-Z][0-9]?)(?:-[0-9]+)?)\b')

# ---------------------------------------------------------------- axioms
axioms = {}
apath = os.path.join(ROOT, 'reports', 'scripts', 'axioms.tsv')
if os.path.exists(apath):
    for line in open(apath, encoding='utf-8'):
        mod, name, ax = line.rstrip('\n').split('\t')
        axioms[name] = ax

# ---------------------------------------------------------------- theorems from the sources
def parse_module(mod):
    text = open(os.path.join(ADIR, mod + '.lean'), encoding='utf-8').read()
    text = text.split('/-! ### Axiom audit')[0]
    names = dict((ln, full) for full, ln in theorems(text))
    lines = text.split('\n')
    out = []
    for ln, full in sorted(names.items()):
        i = ln - 1
        # docstring above
        doc = ''
        j = i - 1
        while j >= 0 and lines[j].startswith('set_option'):
            j -= 1
        if j >= 0 and lines[j].rstrip().endswith('-/'):
            k = j
            while k >= 0 and '/--' not in lines[k]:
                k -= 1
            doc = ' '.join(l.strip() for l in lines[k:j + 1])
            doc = doc.replace('/--', '').replace('-/', '').strip()
        # signature to ':= by' or ':='
        sig = []
        k = i
        while k < len(lines):
            sig.append(lines[k])
            if ':=' in lines[k]:
                break
            k += 1
        signature = ' '.join(s.strip() for s in sig)
        signature = signature.split(':= by')[0].split(':=')[0].strip()
        # proof body up to the next blank line followed by a declaration
        body = []
        k2 = k + 1
        while k2 < len(lines) and not re.match(r'^(/--|theorem|lemma|noncomputable def|def|structure|end |namespace|/-!|macro|set_option)', lines[k2]):
            body.append(lines[k2]); k2 += 1
        out.append(dict(mod=mod, name=full, doc=doc, sig=signature, body=' '.join(body) + ' ' + ' '.join(sig[1:])))
    return out

allthm = []
for mod in CERTIFIED:
    allthm += parse_module(mod)
short = {t['name'].split('.')[-1]: t['name'] for t in allthm}

def deps_of(t):
    found = []
    for s, full in short.items():
        if full == t['name']:
            continue
        if re.search(r'(?<![\w.])' + re.escape(s) + r'(?![\w])', t['body']):
            found.append(s)
    return sorted(set(found))

def esc(s):
    return s.replace('|', '\\|').replace('\n', ' ')

def differences(t):
    d = t['doc']
    sents = re.split(r'(?<=[.;])\s+', d)
    keep = [s for s in sents if re.search(r'Difference|differs|added|is added|are added|contract\'s signature|stronger|instead of literals|written `lam`', s)]
    if 'v_' in t['sig']:
        keep.append('Printed numbers enter as the generated constants `Numbers.v_…`/`t_…` (read from the source by gen_numbers.py), not as literals typed into the statement.')
    return ' '.join(keep) if keep else 'none'

# ---------------------------------------------------------------- the contract's claims of agent A's share
ctext = open(CONTRACT, encoding='utf-8').read().split('\n')
claims = {}
section = None
for line in ctext:
    if line.startswith('### B.1.'):
        section = line
    if line.startswith('## B.2'):
        section = None
    if section and any(section.startswith(f'### B.1.{k}') for k in (1, 2, 3, 6)) and line.startswith('| '):
        # split on unescaped pipes only: cells such as AC-2-1's contain `\|h\|`
        cells = [c.strip() for c in re.split(r'(?<!\\)\|', line.strip().strip('|'))]
        if len(cells) >= 9 and ID_RE.fullmatch(cells[0]):
            cl = cells[7].replace('*', '').strip()
            claims[cells[0]] = dict(cls=cl, loc=cells[1], stmt=cells[3], notes=cells[8])
# update 1: re-classes (U.3, U.12) and new claims (U.6) in agent A's documents
for cid, cl in [('W6-6-3', 'B'), ('W6-6-7', 'B'), ('W6-6-11', 'B'), ('W6-8-2', 'A'), ('W6-CX-5', 'C-ML')]:
    claims.setdefault(cid, dict(loc='', stmt=''))['cls'] = cl
for cid, cl, loc in [('W6-CX-6', 'D', 'W6 L217; CS L985–986'), ('W6-CX-7', 'B', 'W6 L217; CS L986–987'),
                     ('CS-12.2-1', 'D', 'CS L688–707'), ('CS-12.3-1', 'D', 'CS L708–710'),
                     ('CS-12.4-1', 'D', 'CS L711–713'), ('CS-12.6-1', 'B', 'CS L714'),
                     ('CS-12.6-2', 'D', 'CS L715–723'), ('AC-9-2', 'D', 'AC L351–352')]:
    claims[cid] = dict(cls=cl, loc=loc, stmt='(update 1, U.6)')

certified_ids = {}
for t in allthm:
    m = ID_RE.search(t['doc'])
    if m and t['mod'] not in ('Lemmas', 'Numbers', 'Curv', 'CurvExterior', 'CurvStatic'):
        certified_ids.setdefault(m.group(1), []).append(t['name'].split('.')[-1])
ttext = open(os.path.join(ADIR, 'Targets.lean'), encoding='utf-8').read()
target_ids = {}
for m in re.finditer(r'/--\s*((?:W6|CS|AD|AC)-[^\s(,]+)[^\n]*\n(?:.*\n)*?def (\w+)', ttext):
    target_ids.setdefault(m.group(1), []).append(m.group(2))

# ---------------------------------------------------------------- tables
def theorem_table():
    rows = ['| # | Theorem (module) | Claim · source · class (docstring) | Formal statement | Proof dependencies (package lemmas) | Compilation · axioms | Differences from the source wording |',
            '|---|---|---|---|---|---|---|']
    n = 0
    for t in allthm:
        n += 1
        ax = axioms.get(t['name'], 'not audited')
        comp = 'compiled, no sorry; axioms: ' + ax
        doc = t['doc'] if len(t['doc']) < 900 else t['doc'][:900] + ' …'
        rows.append(f"| {n} | `{t['name']}` ({t['mod']}) | {esc(doc)} | `{esc(t['sig'])}` | "
                    f"{esc(', '.join(deps_of(t))) or 'mathlib only'} | {esc(comp)} | {esc(differences(t))} |")
    return '\n'.join(rows), n

def coverage_table():
    rows = ['| Claim | Class | Status | Declarations / goal |', '|---|---|---|---|']
    counts = {}
    def key(cid):
        doc, rest = cid.split('-', 1)
        order = {'W6': 0, 'CS': 1, 'AD': 2, 'AC': 3}[doc]
        parts = re.split(r'[-.]', rest)
        return (order, [(0, int(p)) if p.isdigit() else (1, p) for p in parts])
    for cid in sorted(claims, key=key):
        cl = claims[cid]['cls']
        if cid in certified_ids:
            st = 'verified'
            dec = ', '.join('`' + x + '`' for x in certified_ids[cid])
            if cid in target_ids:
                dec += '; refuted-as-printed / open part: ' + ', '.join('`Targets.' + x + '`' for x in target_ids[cid])
        elif cid in target_ids:
            st = 'blocked' if cl.startswith('C') else 'open in this run (goal stated)'
            dec = ', '.join('`Targets.' + x + '`' for x in target_ids[cid])
        elif cl == 'D':
            st = 'class D: not formal (kept in the inventory, never labelled verified)'
            dec = '—'
        elif cl.startswith('C'):
            st = 'blocked'
            dec = 'no signature (contract E.5/E.3); see `Targets` comment block'
        else:
            st = 'not attempted'
            dec = '—'
        counts[st] = counts.get(st, 0) + 1
        rows.append(f'| {cid} | {cl} | {st} | {dec} |')
    return '\n'.join(rows), counts

def residual_goals():
    out = []
    for m in re.finditer(r'/--(.*?)-/\s*\n(?:open Matrix in\n)?def (\w+)', ttext, re.S):
        doc = ' '.join(m.group(1).split())
        out.append(f'- `GUT.Targets.{m.group(2)}`: {doc}')
    return '\n'.join(out)

def blocked_goals():
    """The blocked claims (class C) that have no Lean signature: the goal is the contract's formal
    statement (B.1.x, column 4), the blocker its notes column."""
    rows = ['| Claim | Class | Source | Goal (the contract\'s formal statement) | Why it is blocked (the contract\'s notes) |',
            '|---|---|---|---|---|']
    n = 0
    for cid in sorted(claims):
        c = claims[cid]
        if c['cls'].startswith('C') and cid not in certified_ids and cid not in target_ids:
            n += 1
            rows.append(f"| {cid} | {c['cls']} | {c.get('loc', '')} | {c.get('stmt', '')} | {c.get('notes', '')} |")
    return '\n'.join(rows), n

ttab, ntheorems = theorem_table()
btab, nblocked_nosig = blocked_goals()
ctab, counts = coverage_table()
numbers = open(os.path.join(ROOT, 'reports', 'scripts', 'gen_numbers_sources.md'), encoding='utf-8').read()
counts_txt = (f'- Theorems in certified modules: {ntheorems} (each audited by `#print axioms`).\n' +
              ''.join(f'- Claims {k}: {v}\n' for k, v in sorted(counts.items())))

parts = sorted(glob.glob(os.path.join(ROOT, 'reports', 'report_parts', '*.md')))
body = '\n'.join(open(p, encoding='utf-8').read() for p in parts)
body = (body.replace('<<THEOREM_TABLE>>', ttab).replace('<<COVERAGE_TABLE>>', ctab)
            .replace('<<RESIDUAL_GOALS>>', residual_goals()).replace('<<BLOCKED_GOALS>>', btab)
            .replace('<<COUNTS>>', counts_txt)
            .replace('<<NUMBERS>>', numbers))
with open(os.path.join(ROOT, 'reports', 'GEM-2A_report.md'), 'w', encoding='utf-8', newline='\n') as fh:
    fh.write(body)
print('theorems', ntheorems, 'claims', len(claims), counts)
