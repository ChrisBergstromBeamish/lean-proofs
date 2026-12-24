# Derivations

Start with [A dark matter candidate](dark-matter/README.md). Its [main theorem](../proof-chains/Chains/DarkMatter.lean) joins the two branches for one profile. The [function map](dark-matter/chain.json) supplies the explanations beside the Lean declarations.

## How to add a derivation

1. Build the Lean target first. Pin its commit. Read the public statement, the definitions it unfolds and the project theorems it calls. Record model premises separately from checked deductions. Look first in Geometry and Collapse, then Granularity. Preserve any additional physical assumptions the source actually uses.
2. Copy the question, labels, symbols, order and scope from the overview. Keep the same words throughout. Explain each new quantity under the original heading. Where two questions expand into four checks, draw both branches before listing the checks. Label what each arrow proves.
3. Under `derivations/<result>/`, map every reachable project theorem exactly once by qualified name. Record its direct calls, source, premises, inputs, pseudocode and output. Extract types from Lean. Give every explanation a stable anchor. Keep examples and related results outside the call graph.
4. Generate the Markdown derivation from this map and the pinned source. Use the same records for the separate proof and derivation pages. The short and expanded expressions must work on hover, focus and tap. Link each explanation to the main theorem, its helpers and the matching derivation. Include an ordinary link list.
5. Check both directions. Every call needs a derivation entry. Every claim needs a source, an explicit premise or a stated limit. Review the prose separately. If a source changes, rebuild and review all dependent entries before updating the pin.

For this example run `python derivations/dark-matter/build.py --check` at the repository root. Run without `--check` to regenerate the Markdown after reviewing the map. The script checks source digests and matches the named theorem calls in this chain. Lean checks the proof itself.
