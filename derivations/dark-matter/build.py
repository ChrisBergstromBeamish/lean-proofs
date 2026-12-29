"""Regenerate the reader's derivation from a reviewed Lean tree. Python 3.10+."""
import argparse
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[1] / 'proof-chains'
DATA = json.loads((HERE / 'chain.json').read_text(encoding='utf-8'))
ROWS = DATA['functions']
BY_NAME = {r['name']: r for r in ROWS}
BASE = ('https://github.com/ChrisBergstromBeamish/lean-proofs/blob/' + DATA['revision'] + '/proof-chains/'
        if DATA.get('published') else '../../proof-chains/')
FIELDS = ('premise', 'inputs', 'pseudocode', 'output')


def demand(ok, message):
    if not ok:
        raise SystemExit(message)


def source(file):
    return (SRC / file).read_text(encoding='utf-8')


def anchor(name):
    return name.lower().replace('.', '-').replace('_', '-')


def locate(r):
    text = source(r['source'])
    local = r['name'].split('.')[-1]
    pattern = r'(?m)^theorem (?:[\w.]+\.)?' + re.escape(local) + r'\b'
    hits = list(re.finditer(pattern, text))
    demand(len(hits) == 1, 'Missing or ambiguous declaration ' + r['name'])
    return text.count('\n', 0, hits[0].start()) + 1


def url(r):
    return BASE + r['source'] + '#L' + str(locate(r))


def theorem_parts(r):
    """Keep let bindings in a type. Each proof here starts with := by or a new line."""
    body = source(r['source']).splitlines()[locate(r) - 1:]
    block = re.split(r'\n(?=[^ \n])', '\n'.join(body), maxsplit=1)[0]
    parts = re.split(r' :=(?= by\b|\n)', block, maxsplit=1)
    demand(len(parts) == 2, 'Check proof delimiter for ' + r['name'])
    return parts[0].strip(), parts[1].strip()


def verify():
    demand(re.fullmatch('[a-f0-9]{40}', DATA['revision']), 'Pin a commit')
    demand(len(BY_NAME) == len(ROWS), 'Duplicate name')
    for file, digest in DATA['sources'].items():
        actual = hashlib.sha256(source(file).encode()).hexdigest()
        demand(actual == digest, 'Recheck the chain after a source change in ' + file)
    seen = set()

    def visit(name, stack):
        demand(name in BY_NAME and name not in stack, 'Unmapped or cyclic helper ' + name)
        if name in seen:
            return
        r = BY_NAME[name]
        demand(all(r[k].strip() for k in FIELDS), 'Incomplete explanation ' + name)
        demand(r['source'] in DATA['sources'], 'Untracked source ' + name)
        _, proof = theorem_parts(r)
        calls = {n for n in BY_NAME if re.search(r'(?<!\w)' + re.escape(n.split('.')[-1]) + r'\b', proof)}
        demand(calls == set(r['deps']), f'Check calls of {name} against {calls}')
        for dep in r['deps']:
            visit(dep, stack | {name})
        seen.add(name)

    visit(DATA['entry'], set())
    demand(seen == set(BY_NAME), 'Orphan entries')
    for file in {r['source'] for r in ROWS}:
        declared = re.findall(r'(?m)^theorem ([\w.]+)', source(file))
        expected = [r['name'].split('.')[-1] for r in ROWS if r['source'] == file]
        demand(sorted(n.split('.')[-1] for n in declared) == sorted(expected), 'Review theorem coverage in ' + file)


def contract(r):
    """Use verbatim Lean declarations and their local binders, before the proof term."""
    text = source(r['source'])
    pos = locate(r) - 1
    lines = text.splitlines()
    statement, _ = theorem_parts(r)
    binders = []
    if r['source'] == 'Chains/Receiver.lean':
        for line in lines[:pos]:
            if line.startswith('variable '):
                binders.append(line)
            if line in ('end', 'end Trial'):
                binders.pop()
    extra = ''
    if 'delta%' in statement:
        name = statement.split('delta% ')[-1]
        claim = 'Claims/' + name[0].upper() + name[1:] + '.lean'
        demand(claim in DATA['sources'], 'Track ' + claim)
        statement_start = source(claim).index('def ' + name + ' : Prop :=')
        extra = '\n\n' + source(claim)[statement_start:].split('\nend ')[0].strip()
    return '\n'.join(binders + [statement]) + extra


def render():
    parts = [
        '# A dark matter candidate',
        'An isolated wave can belong to **A ∖ B**. The part where it changes with time, slopes across space or is away from zero must occupy positive physical weight in the chosen region. The same wave gives no direct record in the chosen catalogue.',
        '## Two sets, four checks',
        'A · **Everything that contributes to gravity.** The model counts this wave’s positive E/C² toward gravity. Read A₁ and A₂ in order.',
        'B · **Everything that can be observed.** Here observation means a possible direct record with gravity held fixed. Read B₁ and B₂ in order.',
        '```mermaid\nflowchart TD\n Q["One isolated profile q"] --> A["A · Everything that contributes to gravity."]\n Q --> B["B · Everything that can be observed."]\n A --> L["A₁ · Positive local energy"]\n L -->|positive physical weight| R["A₂ · Positive E/C² in the region"]\n B --> S["B₁ · Necessary routes for a record"]\n S -->|neither route available| N["B₂ · No direct record"]\n R -->|in A| D["q ∈ A ∖ B"]\n N -->|outside B| D\n```',
        '## Premises and limits',
        'Use one observer K, one time and a region inside the causal boundary. Each admissible state retains the twelve internal directions. The profile is uniform in charge, spin and color. It has no other component and no incident carrier.',
        'The [free law and gravity premise](' + BASE + 'PREMISES.md#bare-wave-energy) give the interpretation of the calculation. The caller supplies the actual derivatives and joint physical measure. Lean accepts these data as inputs. It does not derive their physical accuracy, the completeness of the catalogue or the abundance of this candidate.',
        'For rate u, three physical slopes s, value q and zero internal derivatives, e = (|u|²/f + f C² Σⱼ|sⱼ|² + f v²k₀²|q|²)/2, with the rest constant k₀² = 1/(4R_S²) + 1/R_C² and v the speed in the internal directions, equal to C in D1. Integrate e over the allowed states placing the tagged slot in R. At a zero crossing with no spatial slope and |u|²/f = 4 J/m³ across 2 m³, E = 4 J. The normalized internal integral contributes a factor of one in this example. A stationary uniform profile away from zero gives e = f v²k₀²|q|²/2.',
        '## Checked declarations',
        'The [Lean revision](' + BASE + 'Chains/DarkMatter.lean) (' + DATA['revision'][:10] + ') fixes the types. Each entry pairs the declaration with the reasoning in [chain.json](chain.json). The two internal receiver route names in Lean both belong to the public B branch. “Uses” gives the direct project theorem calls.',
    ]

    for i, r in enumerate(ROWS):
        name = r['name']
        tag = ['Conclusion', 'A₁', 'A₂', 'B₁', 'B₂'][i] if i < 5 else 'B₁ helper'
        parts += ['<a id="' + anchor(name) + '"></a>', '### ' + tag + ' · [' + name + '](' + url(r) + ')']
        parts += ['**' + k.capitalize() + '** · ' + r[k] for k in FIELDS]
        links = ', '.join('[' + n + '](#' + anchor(n) + ')' for n in r['deps'])
        parts += ['**Uses** · ' + (links or 'No further project theorem in this chain.'),
                  '<details><summary>Lean type</summary>\n\n```lean\n' + contract(r) + '\n```\n\n</details>']
    parts += ['## Reproduce the derivation',
              'From the repository root, run the following with the pinned Lean toolchain and Python 3.10 or later.',
              '```sh\ncd proof-chains\nlake exe cache get\nlake build ProofChains\ncd ..\npython derivations/dark-matter/build.py --check\n```',
              'The check compares the inputs, theorem coverage, recorded calls, types and rendered Markdown. The call scan is specific to these files and names. Lean checks the proof. A reviewer must compare each explanation with its source. See the [workflow](../README.md).']
    return '\n\n'.join(parts) + '\n'


if __name__ == '__main__':
    cli = argparse.ArgumentParser()
    cli.add_argument('--check', action='store_true')
    args = cli.parse_args()
    verify()
    output = HERE / 'README.md'
    if args.check:
        demand(output.read_text(encoding='utf-8') == render(), 'Regenerate README.md')
    else:
        output.write_text(render(), encoding='utf-8', newline='\n')
    print('Verified', len(ROWS), 'entries for', DATA['entry'])
