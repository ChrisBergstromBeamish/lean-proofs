# Make and submit a Lean proof

[Proof map](README.md) · [Repository requirements](../REQUIREMENTS.md) · [Agent instructions](AGENTS.md)

## Start from a clean branch

With Git, elan and permission to push a branch, start at the current repository revision. If you already have a clone, use a clean worktree and fetch the latest main branch first. Outside contributors can push to their own fork.

```sh
git clone https://github.com/ChrisBergstromBeamish/lean-proofs.git
cd lean-proofs
git switch -c proof/your-question
cd proof-chains
lake exe cache get
lake build ProofChains
```

## Work from the question to the proof

1. **Name the observable and scope.** Identify the comparison, frame K, finite domain, quantities held fixed, source, units and what would disprove the claim. Follow [G1–G10](../REQUIREMENTS.md). Check the author's review requirements and any existing pause before writing new Lean.
2. **Recover the shortest argument.** Inspect the [index](README.md), earlier chains and Lean types. Search by conclusion and by the inputs you have. If an existing theorem applies, use it and discharge its hypotheses. Explain what would fail without each proposed helper.
3. **Check assumptions.** Use [RULES.md](RULES.md) and [PREMISES.md](PREMISES.md). Map each applicable rule to a source and Lean hypothesis, a proof or a missing input. Trace the joint 16D operation through the physical measure to the readout. Stop at an unsupported projection. Check numbered direct consequences before adding a premise.
4. **Freeze the question.** Supply one line of pseudocode per step naming inputs, operation, measure, output and source. Get review. Put the independent proposition in [Claims](Claims/README.md), following [CombinedRequest](Claims/CombinedRequest.lean). Record its reviewed revision before implementation. Preserve every hypothesis and quantifier.
5. **Prove it.** Use [Shared](Shared/README.md) for common definitions, [Helpers](Helpers/README.md) for supporting results, and [Chains](Chains/README.md) for the final composition. A model premise belongs in the statement as an explicit assumption. Keep unresolved relations open. Avoid hidden axioms, placeholders and parameters that give away the conclusion.
6. **Register it.** Add the dotted module names to [lakefile.toml](lakefile.toml). Import the final chain in [ProofChains.lean](ProofChains.lean). Add an exact claim check like `example : CombinedRequest.request := FrameGravity.updatedOverlap` and include the exported theorem and helper names in its axiom audit. Update the index, folder READMEs, interpretation, source links, constraints and caller list.
7. **Review independently.** Compare the type with the original claim. Check the underlying definitions and each helper, including scope changes, generality, extra premises, missing physical steps and unnecessary machinery. Record the strict [Lean detector](https://github.com/ChrisBergstromBeamish/lean-obfuscation-detector) result and each warning's disposition. The axiom check alone cannot judge physical scope.

## Submit the change

Run these commands from `proof-chains`. Replace the example name and paths with the ones you actually changed.

```sh
lake build ProofChains
lake env lean ProofChains.lean
git status --short
git add Claims/YourRequest.lean Chains/YourChain.lean ProofChains.lean lakefile.toml README.md
git diff --cached --check
git diff --cached
git commit -m "Prove the reviewed claim for your question"
git push -u origin HEAD
```

Stage any helpers, indexes and review notes you changed as well before committing. Exclude credentials, private transcripts, machine paths, generated reports and the `.lake` directory. Rebuild the staged source from a clean checkout using the locked dependencies.

On GitHub choose **Pull requests → New pull request**. Select this repository's `main` as the base and the pushed branch as the comparison. Inspect every changed file before creating the pull request. Leave the merge to the maintainer. Verify the branch and PR links, and check the build for this project explicitly. The older general-relativity workflow covers a separate project.

### Pull request checklist

- Question, observable, case ID, exact theorem and original reviewed claim
- Source revisions, domain, frame, applicable rule IDs and how each is met
- Reused results and callers, added premises and direct consequences
- Remaining gaps and limitations, including the general or particular verdict
- Build commands, axiom output, independent review and warnings

## When working from the full physics workspace

The private derivation engine is a separate workspace. The public checkout supports the Lean build above by itself. In the full workspace, complete the common boot, check the catalog and run these commands there, substituting the assigned names.

```sh
python derive.py catalog check
python derive.py new CASE "Exact question"
python derive.py run CASE
python derive.py focus CASE STEP
python derive.py check CASE STEP
python derive.py check CASE
```

Use `new` only for a new case. Read `derivations/CASE/NEXT.md` and `PROOF-CHAIN.md`. Confirm anchors, review pseudocode, freeze the independent claim, audit the implementation and obtain independent review before the completion checks. Map stable IDs in `catalog/core.json` and bind the affected steps in `catalog/bindings.json` or their `result_ids`. Rebuild and review changed mappings before reuse. A refresh preserves existing pauses. Publish only the reviewed source and public documentation.
