# Dark waves: interference and the return

Lean 4 project `DarkReturn`. Two theorems behind the article
[When dark waves interfere](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/dark-matter/interference.html)
(Section 8.0b of the site), from the
[dark matter overview](https://chrisbergstrombeamish.github.io/yang-mass-gap/docs/dark-matter-overview/index.html).

## What Lean proves

Both theorems hold for any finite menu of admitted joint outcomes on the 16-dimensional geometry
(`FrameDomain.Allowed S`: every participant keeps its own coordinates, at one time, inside a bounded region).

**`DarkReturn.contrast`** ([Contrast.lean](evidence/Contrast.lean); the question is
[ContrastRequest.lean](evidence/ContrastRequest.lean)). Take two sets of non-negative weights w₀ and w₁ on the same
menu, with positive totals Z₀ and Z₁, and any real reading X. The mean reading changes by

    m₁ − m₀ = Σ (w₁ − w₀)(X − m₀) / Z₁.

**`DarkReturn.conclusion`** ([Conclusion.lean](evidence/Conclusion.lean); the question is
[ConclusionRequest.lean](evidence/ConclusionRequest.lean)). Take a physical measure ν ≥ 0 and two route amplitudes A
and B. Compare the routes added separately, w₀ = ν(|A|² + |B|²), with the routes added coherently, w₁ = ν|A + B|².
Then:

1. on every outcome, w₁ − w₀ = 2ν Re(A B̄), the interference term;
2. for any real reading X, m₁ − m₀ = Σ 2ν Re(A B̄)(X − m₀) / Z₁;
3. if every outcome splits one closed total into a part inside a region and the rest, the mean of the rest changes by
   exactly minus the change inside. A surplus in one place is an equal loss somewhere else.

[FrameDomain.lean](evidence/FrameDomain.lean) holds the geometry. It has the same definitions as
[proof-chains/Shared/FrameDomain.lean](../proof-chains/Shared/FrameDomain.lean), with narrower Mathlib imports.

## The derivation in short

This is not load bearing: the Lean carries the result.

- **contrast.** Z₁m₁ = Σ w₁X and Z₀m₀ = Σ w₀X. So
  Σ (w₁ − w₀)(X − m₀) = Σ w₁X − Σ w₀X − m₀Z₁ + m₀Z₀ = Z₁m₁ − m₀Z₁ = Z₁(m₁ − m₀).
- **conclusion.** |A + B|² = |A|² + |B|² + 2Re(A B̄) gives part 1. Contrast with that difference gives part 2. For
  part 3, inside + rest = total on every outcome, so for each weighting the mean inside plus the mean of the rest is
  the total. Subtracting the two weightings gives the result.

## Build

Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1 (commit 31ce06eaadf4a200c0e1407c5f10953cf606b8f8), pinned in
[lake-manifest.json](lake-manifest.json). From this folder:

    lake exe cache get
    lake build

Lean accepts both theorems. `#print axioms` shows they use only Lean's standard axioms: `propext`, `Classical.choice` and `Quot.sound`.
